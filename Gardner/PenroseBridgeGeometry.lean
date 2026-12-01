module
public import Gardner.PenroseBridge
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Tactic.Module

/-! The two closed Robinson triangles fill their parent pentagrid rhomb,
with disjoint open interiors. -/
@[expose] public section
noncomputable section
namespace Gardner.Penrose.Bridge
open Set Gardner.Robinson

private theorem segment_halves (x y : ℂ) :
    segment ℝ x y ⊆ segment ℝ x ((1/2 : ℝ) • (x+y)) ∪
      segment ℝ y ((1/2 : ℝ) • (x+y)) := by
  rintro _ ⟨a,b,ha,hb,hab,rfl⟩
  rcases le_total b a with h|h
  · left
    exact ⟨a-b,2*b,sub_nonneg.mpr h,by positivity,by linarith,by module⟩
  · right
    exact ⟨b-a,2*a,sub_nonneg.mpr h,by positivity,by linarith,by module⟩

private theorem half_subset {s} (f : Frame s) (i : Bool) : cornersOf (f.half i) ⊆ s := by
  conv_rhs => rw [← corners_halves f]
  cases i
  · exact subset_union_left
  · exact subset_union_right

theorem hull_halves {s} (f : Frame s) : convexHull ℝ s =
    convexHull ℝ (cornersOf (f.half false)) ∪ convexHull ℝ (cornersOf (f.half true)) := by
  apply Subset.antisymm _ (union_subset (convexHull_mono (half_subset f false))
    (convexHull_mono (half_subset f true)))
  let v := f.v
  let a := f.v+f.u
  let b := f.v+f.w
  let c := f.v+f.u+f.w
  have reordered : s = {v,c,a,b} := by
    rw [f.corners_eq]
    ext z
    simp only [fourCorners, Frame.w, mem_insert_iff, mem_singleton_iff, v,c,a,b]
    tauto
  conv_lhs => rw [reordered, ← convexJoin_segments]
  intro x hx
  obtain ⟨p,hp,q,hq,hx⟩ := mem_convexJoin.mp hx
  let m := (1/2 : ℝ) • (a+b)
  have hm : m ∈ segment ℝ v c := ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,by
    change (1/2 : ℝ) • f.v + (1/2 : ℝ) • (f.v+f.u+f.w) = (1/2 : ℝ) • ((f.v+f.u)+(f.v+f.w)); rw [← smul_add]; congr 1; abel⟩
  have step (y : ℂ) (hq' : q ∈ segment ℝ y m) : x ∈ convexHull ℝ {y,v,c} := by
    have seg : segment ℝ v c ⊆ convexHull ℝ {y,v,c} :=
      segment_subset_convexHull (by simp) (by simp)
    have hq'' := (convex_convexHull ℝ ({y,v,c} : Set ℂ)).segment_subset
      (subset_convexHull ℝ _ (by simp : y ∈ ({y,v,c} : Set ℂ))) (seg hm) hq'
    exact (convex_convexHull ℝ _).segment_subset (seg hp) hq'' hx
  rcases segment_halves a b hq with h|h
  · exact Or.inl (step a h)
  · exact Or.inr (step b h)

variable {γ : Index → ℝ} (regular : Regular γ)

theorem triangulation_covers (z : ℂ) :
    ∃ t, InTriangulation regular t ∧ z ∈ convexHull ℝ (cornersOf t) := by
  obtain ⟨s, hs, hz⟩ := rhombsAt_cover γ z
  rw [hull_halves (frameAt regular hs)] at hz
  rcases hz with h|h
  · exact ⟨_,⟨s,hs,false,rfl⟩,h⟩
  · exact ⟨_,⟨s,hs,true,rfl⟩,h⟩

theorem halves_disjoint {s} (f : Frame s) :
    Disjoint (interior (convexHull ℝ (cornersOf (f.half false))))
      (interior (convexHull ℝ (cornersOf (f.half true)))) := by
  have dg : f.u + f.w ≠ 0 := by
    intro h
    have hh := (half_shape f false).2.2.2
    simp [Frame.half, add_assoc, h, distanceSq, point] at hh
    split at hh <;> nlinarith [ratio_pos, ratio_sq]
  let k := (f.u+f.w)⁻¹
  let F := fun z : ℂ => (z*k).im
  let c := F f.v
  have lin : IsLinearMap ℝ F :=
    ⟨fun x y => by simp [F,add_mul]; ring,fun a y => by simp [F]; ring⟩
  have fOpen : IsOpenMap F := Complex.isOpenMap_im.comp
    (Homeomorph.mulRight₀ k (inv_ne_zero dg)).isOpenMap
  have fCont : Continuous F := by dsimp [F]; fun_prop
  have sum : F (f.u+f.w) = 0 := by change ((f.u+f.w)*(f.u+f.w)⁻¹).im = 0; rw [mul_inv_cancel₀ dg]; rfl
  have plus : ∀ x y, F (x+y) = F x + F y := lin.map_add
  have tip : F (f.v+f.u+f.w) = c := by rw [add_assoc, plus, sum, add_zero]
  have opp : F f.u + F f.w = 0 := plus _ _ ▸ sum
  have separate (a b : ℂ) (ha : F a ≤ c) (hb : c ≤ F b) :
      Disjoint (interior (convexHull ℝ {a,f.v,f.v+f.u+f.w}))
        (interior (convexHull ℝ {b,f.v,f.v+f.u+f.w})) := by
    have left : convexHull ℝ {a,f.v,f.v+f.u+f.w} ⊆ F ⁻¹' Iic c :=
      convexHull_min (by simp [insert_subset_iff,ha,tip,c]) (convex_halfSpace_le lin c)
    have right : convexHull ℝ {b,f.v,f.v+f.u+f.w} ⊆ F ⁻¹' Ici c :=
      convexHull_min (by simp [insert_subset_iff,hb,tip,c]) (convex_halfSpace_ge lin c)
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have zl := interior_mono left hz
    have zr := interior_mono right hz'
    rw [← fOpen.preimage_interior_eq_interior_preimage fCont, interior_Iic] at zl
    rw [← fOpen.preimage_interior_eq_interior_preimage fCont, interior_Ici] at zr
    exact lt_asymm (show F z < c from zl) (show c < F z from zr)
  change Disjoint (interior (convexHull ℝ {f.v+f.u,f.v,f.v+f.u+f.w}))
    (interior (convexHull ℝ {f.v+f.w,f.v,f.v+f.u+f.w}))
  rcases le_total (F f.u) 0 with h|h
  · apply separate <;> rw [plus] <;> dsimp only [c] <;> linarith
  · apply Disjoint.symm (separate _ _ _ _) <;> rw [plus] <;> dsimp only [c] <;> linarith

theorem triangulation_disjoint {t u : Tile} (ht : InTriangulation regular t) (hu : InTriangulation regular u)
    (hne : t ≠ u) : Disjoint (interior (convexHull ℝ (cornersOf t)))
      (interior (convexHull ℝ (cornersOf u))) := by
  obtain ⟨s,hs,i,rfl⟩ := ht
  obtain ⟨r,hr,j,rfl⟩ := hu
  by_cases eq : s = r
  · subst r
    cases i <;> cases j
    · exact (hne rfl).elim
    · exact halves_disjoint _
    · exact (halves_disjoint _).symm
    · exact (hne rfl).elim
  · exact (rhombsAt_disjoint hs hr eq).mono
      (interior_mono (convexHull_mono (half_subset _ _)))
      (interior_mono (convexHull_mono (half_subset _ _)))

end Gardner.Penrose.Bridge
