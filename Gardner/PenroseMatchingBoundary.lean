module
public import Gardner.PenroseRecognitionEdges
import Mathlib.Data.Finset.Union

/-! A right inverse on finitely supported boundary tests lets one descend
edge balance through a partition into exact Robinson substitution patches. -/
@[expose] public section
namespace Gardner.Robinson.Plane.Marking
noncomputable section
open scoped BigOperators

/-- Reconstruct the start of an edge from its golden cut and finish. -/
def before (p b : Point) : Point :=
  (p.1 + Real.goldenRatio*(p.1-b.1), p.2 + Real.goldenRatio*(p.2-b.2))

/-- Reconstruct the finish of an edge from its start and golden cut. -/
def beyond (a p : Point) : Point :=
  (a.1 + Real.goldenRatio*(p.1-a.1), a.2 + Real.goldenRatio*(p.2-a.2))

private theorem before_cut (a b : Point) : before (cut a b) b = a := by
  have h := ratio_mul_golden
  have r : ratio = Real.goldenRatio - 1 := rfl
  ext <;> simp only [before,cut] <;> grind only

private theorem cut_before (p b : Point) : cut (before p b) b = p := by
  have h := ratio_mul_golden
  have r : ratio = Real.goldenRatio - 1 := rfl
  ext <;> simp only [before,cut] <;> grind only

private theorem beyond_before (p b : Point) : beyond (before p b) p = b := by
  have h := Real.goldenRatio_sq
  ext <;> simp only [beyond,before] <;> grind only

/-- An edge test on the refined tiling whose integral over the boundary
of every parent edge equals the original coarse test. -/
def liftTest (w : Edge → ℤ) (e : Edge) : ℤ :=
  match e.mark with
  | .double => -w ⟨.thinBase,e.dst,e.src⟩
  | .thickBase => -w ⟨.double,e.dst,e.src⟩
  | .thinBase =>
    let a := before e.src e.dst
    w ⟨.single,a,e.dst⟩ - w ⟨.thinBase,a,e.src⟩
  | .single =>
    let a := before e.dst e.src
    w ⟨.double,a,e.dst⟩ - w ⟨.thickBase,a,e.src⟩

theorem refine_lift (w : Edge → ℤ) : refineEdge (liftTest w) = w := by
  funext e
  obtain ⟨m,a,b⟩ := e
  cases m <;> simp [refineEdge,liftTest,before_cut]

private def inputs (e : Edge) : Finset Edge :=
  {⟨.double,e.dst,e.src⟩,⟨.thickBase,e.dst,e.src⟩,
   ⟨.thinBase,cut e.src e.dst,e.dst⟩,⟨.thinBase,e.dst,beyond e.src e.dst⟩,
   ⟨.single,e.dst,cut e.src e.dst⟩,⟨.single,beyond e.src e.dst,e.dst⟩}

def FiniteTest (w : Edge → ℤ) : Prop := ∃ s : Finset Edge, ∀ e, w e ≠ 0 → e ∈ s

theorem finite_lift {w} (hw : FiniteTest w) : FiniteTest (liftTest w) := by
  classical
  obtain ⟨s,hs⟩ := hw
  refine ⟨s.biUnion inputs, ?_⟩
  rintro ⟨k,p,b⟩ h
  apply Finset.mem_biUnion.mpr
  cases k with
  | double =>
    refine ⟨⟨.thinBase,b,p⟩,hs _ (by simpa [liftTest] using h),by simp [inputs]⟩
  | thickBase =>
    refine ⟨⟨.double,b,p⟩,hs _ (by simpa [liftTest] using h),by simp [inputs]⟩
  | thinBase =>
    by_cases h₁ : w ⟨.single,before p b,b⟩ = 0
    · refine ⟨⟨.thinBase,before p b,p⟩,hs _ (by simpa [liftTest,h₁] using h),?_⟩
      simp [inputs,beyond_before]
    · exact ⟨⟨.single,before p b,b⟩,hs _ h₁,by simp [inputs,cut_before]⟩
  | single =>
    by_cases h₁ : w ⟨.thickBase,before b p,p⟩ = 0
    · exact ⟨⟨.double,before b p,b⟩,hs _ (by simpa [liftTest,h₁] using h),by simp [inputs,beyond_before]⟩
    · exact ⟨⟨.thickBase,before b p,p⟩,hs _ h₁,by simp [inputs,cut_before]⟩

/-- The finite set contains all nonzero terms from this plane tiling. -/
def Balances (T : Set Tile) (w : Edge → ℤ) : Prop :=
  ∃ s : Finset Tile, (∀ t ∈ s, t ∈ T) ∧ (∀ t ∈ T, boundary t w ≠ 0 → t ∈ s) ∧
    ∑ t ∈ s, boundary t w = 0

def Balanced (T : Set Tile) : Prop := ∀ w, FiniteTest w → Balances T w

private theorem extend_sum {T : Set Tile} {w : Edge → ℤ} {s q : Finset Tile}
    (hs : ∀ t ∈ T, boundary t w ≠ 0 → t ∈ s) (sq : s ⊆ q) (hq : ∀ t ∈ q, t ∈ T) :
    ∑ t ∈ q, boundary t w = ∑ t ∈ s, boundary t w := by
  classical
  exact (Finset.sum_subset sq (fun t ht hn => by
    by_contra nz; exact hn (hs _ (hq _ ht) nz))).symm

/-- Grouping a balanced population of fine tiles into disjoint, complete
Robinson child lists produces a balanced population of coarse tiles. -/
theorem balanced_parents {F C : Set Tile} (fine : Balanced F)
    (members : ∀ t, t ∈ F ↔ ∃ p ∈ C, t ∈ children p)
    (unique : ∀ p ∈ C, ∀ q ∈ C, ∀ t ∈ children p, t ∈ children q → p=q)
    (nodup : ∀ p ∈ C, (children p).Nodup) : Balanced C := by
  classical
  intro w hw
  let f := liftTest w
  obtain ⟨s,hs,hsupp,zero⟩ := fine f (finite_lift hw)
  have parents (t : {x // x ∈ s}) := (members t.val).mp (hs _ t.prop)
  let owner (t : {x // x ∈ s}) := (parents t).choose
  let P := s.attach.image owner
  have owner_mem (t : {x // x ∈ s}) : owner t ∈ C ∧ t.val ∈ children (owner t) :=
    (parents t).choose_spec
  have CP : ∀ p ∈ P, p ∈ C := by
    intro p hp
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hp
    exact (owner_mem t).1
  let B (p : Tile) := (children p).toFinset
  let q := P.biUnion B
  have sq : s ⊆ q := by
    intro t ht
    let x : {t // t ∈ s} := ⟨t,ht⟩
    exact Finset.mem_biUnion.mpr ⟨owner x,Finset.mem_image_of_mem _ (s.mem_attach _),
      List.mem_toFinset.mpr (owner_mem x).2⟩
  have qF : ∀ t ∈ q, t ∈ F := by
    intro t ht
    obtain ⟨p,hp,ht⟩ := Finset.mem_biUnion.mp ht
    exact (members t).mpr ⟨p,CP _ hp,List.mem_toFinset.mp ht⟩
  have eqn (p : Tile) (hp : p ∈ C) :
      ∑ t ∈ B p, boundary t f = boundary p w := by
    rw [show ∑ t ∈ B p, boundary t f = ((children p).map (boundary · f)).sum by
          exact List.sum_toFinset _ (nodup p hp),children_boundary,refine_lift]
  refine ⟨P,CP,?_,?_⟩
  · intro p hp inc
    have nz : ∃ t ∈ B p, boundary t f ≠ 0 := by
      by_contra! hh
      exact inc ((eqn p hp).symm.trans (Finset.sum_eq_zero hh))
    obtain ⟨t,ht,hn⟩ := nz
    have tc := List.mem_toFinset.mp ht
    have ts := hsupp _ ((members t).mpr ⟨p,hp,tc⟩) hn
    let x : {t // t ∈ s} := ⟨t,ts⟩
    have same := unique p hp (owner x) (owner_mem x).1 t tc (owner_mem x).2
    rw [same]
    exact Finset.mem_image_of_mem _ (s.mem_attach x)
  · calc
      _ = ∑ p ∈ P, ∑ t ∈ B p, boundary t f := Finset.sum_congr rfl fun p hp => (eqn p (CP p hp)).symm
      _ = ∑ t ∈ q, boundary t f := (Finset.sum_biUnion (by
        intro p hp r hr ne
        exact Finset.disjoint_left.mpr (fun t ht ht' =>
          ne (unique p (CP p hp) r (CP r hr) t (List.mem_toFinset.mp ht) (List.mem_toFinset.mp ht'))))).symm
      _ = 0 := (extend_sum hsupp sq qF).trans zero

private theorem boundary_add (t : Tile) (w v : Edge → ℤ) :
    boundary t (fun e => w e + v e) = boundary t w + boundary t v := by
  cases k : t.kind <;> simp [boundary,k,sides] <;> ring

private theorem boundary_mul (t : Tile) (k : ℤ) (w : Edge → ℤ) :
    boundary t (fun e => k*w e) = k * boundary t w := by
  cases h : t.kind <;> simp [boundary,h,sides] <;> ring

private theorem balances_add {T} {w v : Edge → ℤ} (hw : Balances T w) (hv : Balances T v) :
    Balances T (fun e => w e + v e) := by
  classical
  obtain ⟨s,hs,sw,sz⟩ := hw
  obtain ⟨q,hq,qv,qz⟩ := hv
  have all (t) (ht : t ∈ s ∪ q) : t ∈ T := (Finset.mem_union.mp ht).elim (hs _) (hq _)
  refine ⟨s∪q,all,?_,?_⟩
  · intro t ht hn
    by_cases h : boundary t w = 0
    · exact Finset.mem_union_right _ (qv _ ht (by simpa [boundary_add,h] using hn))
    · exact Finset.mem_union_left _ (sw _ ht h)
  · simp only [boundary_add,Finset.sum_add_distrib]
    rw [extend_sum sw Finset.subset_union_left all, extend_sum qv Finset.subset_union_right all,sz,qz,add_zero]

private theorem balances_mul {T w} (hw : Balances T w) (c : ℤ) :
    Balances T (fun e => c*w e) := by
  obtain ⟨s,hs,sw,sz⟩ := hw
  refine ⟨s,hs,?_,?_⟩
  · intro t ht hn
    exact sw _ ht (by intro zero; simp [boundary_mul,zero] at hn)
  · simp only [boundary_mul,← Finset.mul_sum,sz,mul_zero]

private theorem balances_zero (T : Set Tile) : Balances T (fun _ => 0) := by
  classical
  refine ⟨∅,by simp,?_,by simp⟩
  intro t _ hn
  cases k : t.kind <;> simp [boundary,k] at hn

/-- Checking cancellation separately at each individual directed marked
segment gives balance for every finitely supported test. -/
theorem balanced_of_probes {T} (checks : ∀ e, Balances T (probe e)) : Balanced T := by
  classical
  rintro w ⟨s,hs⟩
  have linear (q : Finset Edge) : Balances T (fun f => ∑ e ∈ q, w e * probe e f) := by
    induction q using Finset.induction_on with
    | empty => simpa using balances_zero T
    | insert e q he ih =>
      simpa [Finset.sum_insert he] using balances_add (balances_mul (checks e) (w e)) ih
  have eqn : (fun f => ∑ e ∈ s, w e * probe e f) = w := by
    funext f
    simp only [probe,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq]
    split
    · rfl
    · rename_i h
      exact (not_not.mp (fun hn => h (hs _ hn))).symm
  exact eqn ▸ linear s

/-- Two opposite nonzero incidences at each realized edge are sufficient.
An edge absent from the tiling contributes no terms. -/
theorem balanced_of_pairs {T : Set Tile}
    (pairs : ∀ e, (∀ t ∈ T, boundary t (probe e) = 0) ∨
      ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ boundary a (probe e) + boundary b (probe e) = 0 ∧
        ∀ u ∈ T, boundary u (probe e) ≠ 0 → u=a ∨ u=b) : Balanced T := by
  classical
  apply balanced_of_probes
  intro e
  rcases pairs e with h|⟨a,ha,b,hb,ne,zero,rest⟩
  · exact ⟨∅,by simp,fun t ht hn => False.elim (hn (h t ht)),by simp⟩
  · refine ⟨{a,b},?_,?_,?_⟩
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl|ht
      · exact ha
      · exact Finset.mem_singleton.mp ht ▸ hb
    · intro t ht hn
      simpa using rest t ht hn
    · simpa [ne] using zero

/-- A nonzero incidence in a balanced collection forces an incidence of
opposite sign along the same directed marked segment. -/
theorem Balanced.opposite {T : Set Tile} (bal : Balanced T) {t : Tile} (ht : t ∈ T)
    (e : Edge) (hne : boundary t (probe e) ≠ 0) :
    ∃ u ∈ T, boundary t (probe e) * boundary u (probe e) < 0 := by
  classical
  have finite : FiniteTest (probe e) := ⟨{e},by simp [probe]⟩
  obtain ⟨s,hs,supp,zero⟩ := bal _ finite
  have inc := supp t ht hne
  let f (t : Tile) := boundary t (probe e)
  change f t ≠ 0 at hne
  change ∑ t ∈ s, f t = 0 at zero
  by_contra! all
  rcases lt_or_gt_of_ne hne with h|h
  · have lt := Finset.sum_neg' (s := s) (f := f)
      (fun u hu => le_of_not_gt fun hh => (all u (hs _ hu)).not_gt (mul_neg_of_neg_of_pos h hh)) ⟨t,inc,h⟩
    omega
  · have lt := Finset.sum_pos' (s := s) (f := f)
      (fun u hu => le_of_not_gt fun hh => (all u (hs _ hu)).not_gt (mul_neg_of_pos_of_neg h hh)) ⟨t,inc,h⟩
    omega

end
end Gardner.Robinson.Plane.Marking
