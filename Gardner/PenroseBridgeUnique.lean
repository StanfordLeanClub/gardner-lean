module
public import Gardner.PenroseBridgeInterior

/-! Uniqueness of the height-ordered split at a nonsingular crossing. -/
@[expose] public section
noncomputable section
namespace Gardner.Penrose.Bridge
open Set Gardner.Robinson

theorem crossing_unique {γ : Index → ℝ} {s : Set ℂ} (f : Frame s) {z w : ℂ}
    (hz : s = corners γ z) (hw : s = corners γ w) : z = w := by
  by_contra nez
  obtain ⟨p,hp⟩ := triangle_interior_nonempty (half_shape f false)
  have sub : cornersOf (f.half false) ⊆ s := (corners_halves f).subst subset_union_left
  have interior_s := interior_mono (convexHull_mono sub) hp
  exact Set.disjoint_left.mp (cells_separate γ nez) (by simpa [cell, ← hz] using interior_s) (by simpa [cell, ← hw] using interior_s)

private theorem axes_sum_eq {γ : Index → ℝ} (regular : Regular γ) {z : ℂ}
    {i j a b : Index} (ne : i ≠ j) (ab : a ≠ b) (hi : OnLine γ z i)
    (hj : OnLine γ z j) (ha : OnLine γ z a) (hb : OnLine γ z b) :
    direction i + direction j = direction a + direction b := by
  have two (k : Index) (hk : OnLine γ z k) : k = i ∨ k = j := by
    by_contra! n
    exact regular z i j k ne n.2.symm n.1 ⟨hi,hj,hk⟩
  rcases two a ha with rfl|rfl <;> rcases two b hb with rfl|rfl <;> simp_all [add_comm]

private theorem ordered_endpoints {γ : Index → ℝ} (regular : Regular γ) {s : Set ℂ} {f g : Frame s}
    (hf : HeightOrdered (γ := γ) f) (hg : HeightOrdered (γ := γ) g) :
    f.v = g.v ∧ f.v+f.u+f.w = g.v+g.u+g.w := by
  obtain ⟨z,i,j,ne,hi,hj,hz,fo⟩ := hf
  obtain ⟨w,a,b,ab,ha,hb,hw,go⟩ := hg
  have zz := crossing_unique f hz hw
  subst w
  dsimp only at fo go
  rw [← axes_sum_eq regular ne ab hi hj ha hb] at go
  split at fo <;> simp only [*,ite_true,ite_false] at go <;>
    exact ⟨fo.1.trans go.1.symm, fo.2.trans go.2.symm⟩

private theorem kind_from_base (t u : Tile) (ht : HasShape t 1) (hu : HasShape u 1)
    (hb : t.b = u.b) (hc : t.c = u.c) : t.kind = u.kind := by
  have left := ht.2.2.2
  have right := hu.2.2.2
  rw [hb,hc] at left
  cases h : t.kind <;> cases k : u.kind <;> try rfl
  all_goals simp only [h,k,mul_one] at left right; nlinarith [ratio_pos]

theorem ordered_halves {γ : Index → ℝ} (regular : Regular γ) {s : Set ℂ} {f g : Frame s}
    (hf : HeightOrdered (γ := γ) f) (hg : HeightOrdered (γ := γ) g) (i : Bool) :
    ∃ j, f.half i = g.half j := by
  obtain ⟨hb,hc⟩ := ordered_endpoints regular hf hg
  have ne_base : (f.half i).a ≠ (f.half i).b := by
    intro eq
    have h := (half_shape f i).2.1
    simp [eq,distanceSq] at h
  have ne_tip : (f.half i).a ≠ (f.half i).c := by
    intro eq
    have h := (half_shape f i).2.2.1
    simp [eq,distanceSq] at h
  let z := coord (f.half i).a
  have hz : z ∈ s := by
    have own : z ∈ cornersOf (f.half i) := by simp [z,cornersOf]
    rw [← corners_halves f]
    cases i
    · exact Or.inl own
    · exact Or.inr own
  have hn (x : ℂ) (e : point x = (f.half i).b ∨ point x = (f.half i).c) : z ≠ x := by
    intro eq
    have same := congrArg point eq
    change (f.half i).a = point x at same
    rcases e with h|h
    · exact ne_base (same.trans h)
    · exact ne_tip (same.trans h)
  have zb : z ≠ g.v := hn _ (Or.inl (congrArg point hb.symm))
  have zc : z ≠ g.v+g.u+g.w := hn _ (Or.inr (congrArg point hc.symm))
  rw [← corners_halves g] at hz
  have pick (j : Bool) (h : z ∈ cornersOf (g.half j)) : f.half i = g.half j := by
    have ha : z = coord (g.half j).a :=
      (show z = _ ∨ z = g.v ∨ z = g.v+g.u+g.w from h).resolve_right (not_or.mpr ⟨zb,zc⟩)
    have hb' : (f.half i).b = (g.half j).b := congrArg point hb
    have hc' : (f.half i).c = (g.half j).c := congrArg point hc
    have hk := kind_from_base _ _ (half_shape f i) (half_shape g j) hb' hc'
    have hA : (f.half i).a = (g.half j).a := congrArg point ha
    cases h₁ : f.half i with | mk tri k =>
      cases h₂ : g.half j with | mk tri' k' =>
        cases tri; cases tri'; simp only [h₁,h₂] at hA hb' hc' hk; congr
  rcases hz with h|h
  · exact ⟨false,pick false h⟩
  · exact ⟨true,pick true h⟩

theorem ordered_mem {γ : Index → ℝ} (regular : Regular γ) {s : Set ℂ} {f : Frame s}
    (h : HeightOrdered (γ := γ) f) (i : Bool) : InTriangulation regular (f.half i) := by
  obtain ⟨z,a,b,ne,ha,hb,he,_⟩ := (show HeightOrdered (γ := γ) f from h)
  have hs : RhombAt γ s := ⟨z,a,b,ne,ha,hb,he⟩
  obtain ⟨j,eq⟩ := ordered_halves regular h (frameAt_ordered regular hs) i
  exact ⟨s,hs,j,eq⟩

end Gardner.Penrose.Bridge
