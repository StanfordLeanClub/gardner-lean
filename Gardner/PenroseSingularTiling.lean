module
public import Gardner.PenrosePentagridLimit
public import Gardner.PenroseAgreement
import Mathlib.Topology.Algebra.Module.Cardinality

/-! Every coherent resolution towards a regular balanced phase yields
a geometric P3 tiling. On each bounded disk the resolved tiles and their
arrows eventually agree exactly with those of ordinary regular grids. -/
@[expose] public section
noncomputable section
namespace Gardner.Penrose.Inflation
open Gardner.Robinson Bridge Set Filter Topology

private def phase (γ θ : Index → ℝ) (ε : ℝ) (j : Index) := γ j + ε*(θ j-γ j)

private theorem phase_balanced {γ θ : Index → ℝ} (bγ : ∑ j, γ j = 0) (bθ : ∑ j, θ j = 0)
    (ε : ℝ) : ∑ j, phase γ θ ε j = 0 := by
  simp [phase,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,bγ,bθ]

private theorem regular_phase_sequence {γ θ : Index → ℝ} (bγ : ∑ j, γ j = 0)
    (bθ : ∑ j, θ j = 0) (rθ : Regular θ) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝[>] 0) ∧ ∀ n, ε n ≤ 1 ∧ 0 < ε n ∧ Regular (phase γ θ (ε n)) := by
  let exception (p : Index × ℤ × ℤ) : ℝ :=
    (p.2.1+ratio*p.2.2-discrepancy γ p.1)/(discrepancy θ p.1-discrepancy γ p.1)
  have dense := (countable_range exception).dense_compl ℝ
  have ex (n : ℕ) : ∃ ε ∈ Ioo 0 (1/((n:ℝ)+1)), ε ∉ range exception := by
    simpa only [inter_comm,Set.Nonempty,mem_inter_iff,mem_compl_iff] using
      dense.inter_open_nonempty (Ioo 0 (1/((n:ℝ)+1))) isOpen_Ioo (Set.nonempty_Ioo.mpr (by positivity))
  choose ε hε clean using ex
  have conv : Tendsto ε atTop (𝓝 0) := squeeze_zero (fun n => (hε n).1.le)
    (fun n => (hε n).2.le) tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨ε,tendsto_nhdsWithin_iff.mpr ⟨conv,Eventually.of_forall fun n => (hε n).1⟩,fun n =>
    ⟨(hε n).2.le.trans ((div_le_one₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])),
     (hε n).1,(regular_iff_discrepancy (phase_balanced bγ bθ _)).mpr ?_⟩⟩
  intro i a b h
  have mix : discrepancy (phase γ θ (ε n)) i =
      discrepancy γ i+ε n*(discrepancy θ i-discrepancy γ i) := by unfold discrepancy phase; ring
  rw [mix] at h
  have nz : discrepancy θ i-discrepancy γ i ≠ 0 := by
    intro e
    exact (regular_iff_discrepancy bθ).mp rθ i a b (by linarith [show ε n*(discrepancy θ i-discrepancy γ i) = 0 by rw [e,mul_zero]])
  exact clean n ⟨(i,a,b),(div_eq_iff nz).mpr (by linarith)⟩

private theorem finite_markings {s : Set ℂ} (hs : s.Finite) :
    {r : Matching.Tile | range r.point = s}.Finite := by
  let data (r : Matching.Tile) := (decide (r.shape = .thin),r.point .sw,r.point .se)
  apply (finite_univ (α := Bool)).prod (hs.prod hs) |>.of_injOn (f := data) ?_ ?_
  · intro r h
    change range r.point = s at h
    exact ⟨mem_univ _,h ▸ (mem_range_self (f := r.point) .sw),h ▸ (mem_range_self (f := r.point) .se)⟩
  · rintro ⟨k,z,u,hu⟩ _ ⟨l,w,v,hv⟩ _ h
    cases k <;> cases l <;> simp [data,Matching.Tile.point] at h ⊢ <;> grind

private theorem finite_on_disk {δ : ℕ → Index → ℝ} (reg : ∀ n, Regular (δ n))
    {C : ℝ} (bound : ∀ n, (∑ j, (|δ n j|+1)) ≤ C) (R : ℝ) :
    {r : Matching.Tile | ∃ n, r ∈ Matching.gridRhombs (reg n) ∧
      (r.region ∩ Metric.closedBall 0 R).Nonempty}.Finite := by
  let S := {s | ∃ γ : Index → ℝ, (∑ j, (|γ j|+1)) ≤ C ∧ Regular γ ∧
    RhombAt γ s ∧ (convexHull ℝ s ∩ Metric.closedBall 0 R).Nonempty}
  have fin (s : Set ℂ) (hs : s ∈ S) : s.Finite := by
    obtain ⟨γ,_,_,⟨z,_,_,_,_,_,rfl⟩,_⟩ := hs
    exact finite_corners γ z
  apply ((finite_rhombs_meeting_uniform R C).biUnion (fun s hs => finite_markings (fin s hs))).subset
  rintro r ⟨n,hr,hx⟩
  exact mem_iUnion₂.mpr ⟨range r.point,⟨δ n,bound n,reg n,(Matching.grid_regions_iff _ _).mp ⟨r,hr,rfl⟩,
    hx⟩,rfl⟩

private theorem transfer_fan {T U : Set Matching.Tile} {first last n rest}
    (f : Matching.Fan T first last n rest) {z : ℂ} (p : last.1.point last.2 = z)
    (members : ∀ r ∈ T, z ∈ r.region → r ∈ U) : Matching.Fan U first last n rest := by
  induction f with
  | close e => exact .close e
  | @add last next n tail hn adj _ ih =>
    have vertex := adj.1.symm.trans p
    exact .add (members next.1 hn (vertex ▸ subset_convexHull ℝ _ (mem_range_self next.2))) adj (ih vertex)

/-- Every resolved dual is a limit of ordinary balanced pentagrids.
For a fixed disk one index works for every marked rhomb meeting it. -/
theorem resolvedRhombs_disk_limit {γ θ : Index → ℝ} (bγ : ∑ j, γ j = 0) (bθ : ∑ j, θ j = 0)
    (rθ : Regular θ) : ∃ (δ : ℕ → Index → ℝ) (reg : ∀ n, Regular (δ n)),
      (∀ n, ∑ j, δ n j = 0) ∧ ∀ R : ℝ, ∀ᶠ n in atTop, ∀ r : Matching.Tile,
        (r.region ∩ Metric.closedBall 0 R).Nonempty →
          (r ∈ Matching.gridRhombs (reg n) ↔ r ∈ resolvedRhombs γ (θ-γ)) := by
  classical
  obtain ⟨ε,conv,hε⟩ := regular_phase_sequence bγ bθ rθ
  let δ n := phase γ θ (ε n)
  have reg n : Regular (δ n) := (hε n).2.2
  have bal n : ∑ j, δ n j = 0 := phase_balanced bγ bθ _
  let T := resolvedRhombs γ (θ-γ)
  let U n := Matching.gridRhombs (reg n)
  have settled (r : Matching.Tile) : ∀ᶠ n in atTop, r ∈ U n ↔ r ∈ T := by
    have both := eventually_all.mpr fun b => eventually_triangle_iff reg bal
      (fun i k thin upper => conv.eventually (crosses_along_ray γ (θ-γ) i k thin upper)) (Matching.asHalf r b)
    exact both.mono fun n h => exists_congr fun b => h b
  let C := ∑ j, (|γ j| + |θ j-γ j| + 1)
  have bound n : (∑ j, (|δ n j|+1)) ≤ C := by
    refine Finset.sum_le_sum fun j _ => add_le_add ?_ le_rfl
    change |γ j + ε n*(θ j-γ j)| ≤ _
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_pos (hε n).2.1]
    exact add_le_add le_rfl (by simpa using mul_le_mul_of_nonneg_right (hε n).1 (abs_nonneg (θ j-γ j)))
  refine ⟨δ,reg,bal,fun R => ?_⟩
  filter_upwards [(finite_on_disk reg bound R).eventually_all.mpr (fun r _ => settled r)] with n hn
  intro r hit
  constructor
  · intro hr; exact (hn r ⟨n,hr,hit⟩).mp hr
  · intro hr
    obtain ⟨m,hm⟩ := (settled r).exists
    exact (hn r ⟨m,hm.mpr hr,hit⟩).mpr hr

/-- The forward construction includes every singular resolution used in
the converse. Coverage, interior separation and matching are inherited
from regular approximants on bounded neighborhoods. -/
theorem resolvedRhombs_valid {γ θ : Index → ℝ} (bγ : ∑ j, γ j = 0)
    (bθ : ∑ j, θ j = 0) (rθ : Regular θ) : Matching.IsTiling (resolvedRhombs γ (θ-γ)) := by
  obtain ⟨δ,reg,bal,disk⟩ := resolvedRhombs_disk_limit bγ bθ rθ
  have tiling n := Matching.regular_grid_matched (reg n) (bal n)
  let T := resolvedRhombs γ (θ-γ)
  let U n := Matching.gridRhombs (reg n)
  have localAt (z : ℂ) : ∀ᶠ n in atTop, ∀ r ∈ U n, z ∈ r.region → r ∈ T :=
    (disk ‖z‖).mono fun n hn r hr hit => (hn r ⟨z,hit,by simp⟩).mp hr
  have settled (r : Matching.Tile) : ∀ᶠ n in atTop, r ∈ U n ↔ r ∈ T :=
    (disk ‖r.point .sw‖).mono fun n hn => hn r ⟨_,subset_convexHull ℝ _ (mem_range_self .sw),by simp⟩
  refine ⟨fun z => ?_,fun r hr s hs ne => ?_,fun s hs r u hr hu er eu => ?_,fun r hr c => ?_⟩
  · obtain ⟨n,hn⟩ := (localAt z).exists
    obtain ⟨r,hr,hz⟩ := (tiling n).cover z
    exact ⟨r,hn _ hr hz,hz⟩
  · obtain ⟨n,hn,hm⟩ := ((settled r).and (settled s)).exists
    exact (tiling n).separate r (hn.mpr hr) s (hm.mpr hs) ne
  · obtain ⟨n,hn,h₁,h₂⟩ := ((settled s.1).and ((settled r.1).and (settled u.1))).exists
    exact (tiling n).edge_unique s (hn.mpr hs) r u (h₁.mpr hr) (h₂.mpr hu) er eu
  · obtain ⟨n,hn,hm⟩ := ((settled r).and (localAt (r.point c))).exists
    obtain ⟨rest,fan⟩ := (tiling n).fans r (hn.mpr hr) c
    exact ⟨rest,transfer_fan fan rfl hm⟩

end Gardner.Penrose.Inflation
