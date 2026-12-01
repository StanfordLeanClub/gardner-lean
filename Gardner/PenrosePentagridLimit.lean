module
public import Gardner.PenroseSingular
public import Gardner.PenroseGridMatching
import Mathlib.Tactic.ComputeDegree

/-! Passing from crossing labels to geometric tiles in a limit of pentagrids. -/
@[expose] public section
noncomputable section
namespace Gardner.Penrose.Inflation
open Polynomial Gardner.Robinson Bridge Filter Topology Set

/-- The physical vertex and the height together determine its five
integer labels. The only integral relation between the five directions
is a multiple of their sum. -/
theorem label_eq_of_eval_height {k m : Labels} (i : Index)
    (he : evalLabel i k = evalLabel i m) (hs : ∑ j, k j = ∑ j, m j) : k = m := by
  let d := k-m
  have rot (j : Index) : direction (i+j) = direction i * direction j := by
    simp only [direction,Fin.val_add,← pow_add]
    exact (pow_eq_pow_mod _ primitive.pow_eq_one).symm
  have ev : evalLabel i d = 0 := by rw [evalLabel_sub,he,sub_self]
  have fac : evalLabel i d = direction i * evalLabel 0 d := by
    simp only [evalLabel,rot,zero_add,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; ring
  have unit : direction i ≠ 0 := pow_ne_zero _ (primitive.ne_zero (by decide))
  have base : evalLabel 0 d = 0 := (mul_eq_zero.mp (fac ▸ ev)).resolve_left unit
  let p : ℤ[X] := C (d 0 - d 4) + C (d 1 - d 4)*X + C (d 2 - d 4)*X^2 + C (d 3 - d 4)*X^3
  have eq : (d 0:ℂ) + d 1 * root + d 2 * root^2 + d 3 * root^3 + d 4 * root^4 = 0 := by
    simpa [evalLabel,direction,Fin.sum_univ_succ,add_assoc] using base
  have rel : 1+root+root^2+root^3+root^4 = 0 := by
    simpa [Finset.sum_range_succ] using primitive.geom_sum_eq_zero (by decide : 1 < 5)
  have hp : aeval root p = 0 := by
    simp [p]; linear_combination eq - (d 4:ℂ)*rel
  have zero : p = 0 := by
    by_contra nz
    have dvd := (minpoly.isIntegrallyClosed_dvd_iff (primitive.isIntegral (by decide)) p).mp hp
    rw [← cyclotomic_eq_minpoly primitive (by decide)] at dvd
    have le := natDegree_le_of_dvd dvd nz
    rw [natDegree_cyclotomic,show Nat.totient 5 = 4 by decide] at le
    have bound : p.natDegree ≤ 3 := by dsimp [p]; compute_degree
    omega
  have coeff (n : ℕ) := congrArg (fun q : ℤ[X] => q.coeff n) zero
  have all (j : Index) : d j = d 4 := by
    have h := coeff j.val
    simp only [p,coeff_add,coeff_C_mul,coeff_C,coeff_X_pow,coeff_X,coeff_zero] at h
    fin_cases j <;> norm_num at h ⊢ <;> omega
  have sum : ∑ j, d j = 0 := by simp [d,Finset.sum_sub_distrib,hs]
  simp only [all,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
  funext j
  have hj := all j
  change k j - m j = d 4 at hj
  omega

private theorem same_crossing_label (i : Index) (thin upper second : Bool) {k m : Labels}
    (ht : crossingTile i k thin upper second = crossingTile i m thin upper second)
    (hs : ∑ j, k j = ∑ j, m j) : k = m := by
  apply label_eq_of_eval_height i _ hs
  have e := congrArg (fun t : Tile => coord t.a) ht
  simpa only [crossingTile,realizeCorners,coord_point,evalLabel_add,add_left_inj] using e

/-- Decorated rhombs obtained by reassembling the resolved ordered triangles.
As with the regular grid, the ordering determines the single and double arrows. -/
def resolvedRhombs (γ η : Index → ℝ) : Set Matching.Tile :=
  Matching.assembled {t | ResolvedTriangle γ η t}

theorem resolvedRhombs_regular {γ : Index → ℝ} (reg : Regular γ) (bal : ∑ i, γ i = 0)
    (η : Index → ℝ) : resolvedRhombs γ η = Matching.gridRhombs reg := by
  simp only [resolvedRhombs,Matching.gridRhombs,resolvedTriangle_regular reg bal]

theorem eventually_triangle_iff {δ : ℕ → Index → ℝ} (reg : ∀ n, Regular (δ n))
    (bal : ∀ n, ∑ j, δ n j = 0) {γ η : Index → ℝ}
    (cross : ∀ i k thin upper, ∀ᶠ n in atTop,
      Crosses (δ n) i k thin upper ↔ ResolvedCrosses γ η i k thin upper) (t : Tile) :
    ∀ᶠ n in atTop, InTriangulation (reg n) t ↔ ResolvedTriangle γ η t := by
  classical
  let candidate (i : Index) (thin upper second : Bool) (k : Labels) :=
    (∑ j, k j) = height upper ∧ t = crossingTile i k thin upper second
  have one (i thin upper second) : ∀ᶠ n in atTop,
      (∃ k, Crosses (δ n) i k thin upper ∧ t = crossingTile i k thin upper second) ↔
      ∃ k, ResolvedCrosses γ η i k thin upper ∧ t = crossingTile i k thin upper second := by
    by_cases existsK : ∃ k, candidate i thin upper second k
    · obtain ⟨k,hk,eq⟩ := existsK
      have uniq {m} (hm : candidate i thin upper second m) : m = k :=
        same_crossing_label i thin upper second (hm.2.symm.trans eq) (hm.1.trans hk.symm)
      filter_upwards [cross i k thin upper] with n hn
      constructor
      · rintro ⟨m,hm,et⟩
        obtain rfl := uniq ⟨hm.1,et⟩
        exact ⟨_,hn.mp hm,et⟩
      · rintro ⟨m,hm,et⟩
        obtain rfl := uniq ⟨hm.1,et⟩
        exact ⟨_,hn.mpr hm,et⟩
    · apply Eventually.of_forall
      intro n
      constructor <;> rintro ⟨m,hm,et⟩ <;> exact (existsK ⟨m,hm.1,et⟩).elim
  have simultaneous := eventually_all.mpr fun i => eventually_all.mpr fun thin =>
    eventually_all.mpr fun upper => eventually_all.mpr (one i thin upper)
  filter_upwards [simultaneous] with n hn
  rw [mem_iff_crossing (reg n) (bal n),ResolvedTriangle]
  constructor
  · rintro ⟨i,k,b,u,s,h,e⟩
    obtain ⟨m,h',e'⟩ := (hn i b u s).mp ⟨k,h,e⟩
    exact ⟨i,m,b,u,s,h',e'⟩
  · rintro ⟨i,k,b,u,s,h,e⟩
    obtain ⟨m,h',e'⟩ := (hn i b u s).mpr ⟨k,h,e⟩
    exact ⟨i,m,b,u,s,h',e'⟩

/-- For geometric rhombs as well as labels, a limit of regular balanced
grids in a compact set of offsets comes from a single resolved pentagrid.
All tile positions and arrow markings are observed in the same frame. -/
theorem rhomb_limit_is_pentagrid {K : Set (Index → ℝ)} (compact : IsCompact K)
    {δ : ℕ → Index → ℝ} (bounded : ∀ n, δ n ∈ K) (reg : ∀ n, Regular (δ n))
    (bal : ∀ n, ∑ j, δ n j = 0) {T : Set Matching.Tile}
    (limit : ∀ r, ∀ᶠ n in atTop, r ∈ Matching.gridRhombs (reg n) ↔ r ∈ T) :
    ∃ γ ∈ K, ∃ θ ∈ K, (∑ j, γ j) = 0 ∧ (∑ j, (θ - γ) j) = 0 ∧
      Regular θ ∧ T = resolvedRhombs γ (θ - γ) := by
  obtain ⟨γ,hγ,σ,ms,hσ⟩ := compact.tendsto_subseq bounded
  obtain ⟨φ,mp,hφ⟩ := subsequence_resolves hσ
  let ψ := σ ∘ φ
  have bγ : ∑ j, γ j = 0 := by
    have h := tendsto_finsetSum Finset.univ (fun j _ => (tendsto_pi_nhds.mp hσ) j)
    exact tendsto_nhds_unique h (by simp [bal])
  refine ⟨γ,hγ,δ (ψ 0),bounded _,bγ,by simp [Finset.sum_sub_distrib,bγ,bal],reg _,?_⟩
  ext r
  have halves := eventually_all.mpr fun b => eventually_triangle_iff
    (fun n => reg (ψ n)) (fun n => bal (ψ n)) hφ (Matching.asHalf r b)
  obtain ⟨n,occ,h⟩ := (((ms.comp mp).tendsto_atTop.eventually (limit r)).and halves).exists
  apply occ.symm.trans
  exact exists_congr fun b => h b

end Gardner.Penrose.Inflation
