module
public import Gardner.PenroseBridgeInterior
import Mathlib.Analysis.Complex.ReImTopology

/-! Agreement between the oriented-edge and convex-hull triangle models. -/
@[expose] public section
noncomputable section
namespace Gardner.Penrose.Bridge
open Set Gardner.Robinson
open scoped ComplexConjugate

private theorem edge_bounds (a b c : Point) (s : ℝ) (pos : 0 < side s a b c) :
    let H := convexHull ℝ {coord a,coord b,coord c}
    (∀ z ∈ H, 0 ≤ side s a b (point z)) ∧
    (∀ z ∈ interior H, 0 < side s a b (point z)) := by
  let k := (s : ℂ) * star (coord b - coord a)
  let F := fun z : ℂ => (z*k).im
  let y := F (coord a)
  have eq (z : ℂ) : side s a b (point z) = F z - y := by
    simp [side,point,F,k,y,coord,Complex.mul_re,Complex.mul_im]; ring
  have k_ne : k ≠ 0 := by
    intro e
    have z := eq (coord c)
    change side s a b c = _ at z
    simp [F,y,e] at z
    linarith
  have lin : IsLinearMap ℝ F :=
    ⟨fun x y => by simp [F,add_mul]; ring, fun x y => by simp [F]; ring⟩
  have fOpen : IsOpenMap F := Complex.isOpenMap_im.comp (Homeomorph.mulRight₀ k k_ne).isOpenMap
  have fCont : Continuous F := by dsimp [F]; fun_prop
  have sideB : side s a b b = 0 := by unfold side; ring
  have hB := eq (coord b)
  change side s a b b = _ at hB
  have hC := eq (coord c)
  change side s a b c = _ at hC
  have sub : convexHull ℝ {coord a,coord b,coord c} ⊆ F ⁻¹' Ici y := by
    apply convexHull_min _ (convex_halfSpace_ge lin _)
    rintro z (rfl|rfl|rfl)
    · exact le_rfl
    · exact (by linarith : y ≤ F (coord b))
    · exact (by linarith : y ≤ F (coord c))
  dsimp only
  constructor
  · intro z hz; rw [eq]; exact sub_nonneg.mpr (sub hz)
  · intro z hz; rw [eq]
    have h := interior_mono sub hz
    rw [← fOpen.preimage_interior_eq_interior_preimage fCont,interior_Ici] at h
    exact sub_pos.mpr h

private theorem hull_tests (t : Tile) (s : ℝ) (pos : 0 < side s t.a t.b t.c) :
    (∀ z ∈ convexHull ℝ (cornersOf t), closedOn s t.toTriangle (point z)) ∧
    (∀ z ∈ interior (convexHull ℝ (cornersOf t)), openOn s t.toTriangle (point z)) := by
  have p2 : 0 < side s t.b t.c t.a := by convert pos using 1; unfold side; ring
  have p3 : 0 < side s t.c t.a t.b := by convert pos using 1; unfold side; ring
  have ab := edge_bounds _ _ _ _ pos
  have bc := edge_bounds _ _ _ _ p2
  have ca := edge_bounds _ _ _ _ p3
  have first : ({coord t.b,coord t.c,coord t.a} : Set ℂ) = cornersOf t := by
    ext; simp [cornersOf]; tauto
  have last : ({coord t.c,coord t.a,coord t.b} : Set ℂ) = cornersOf t := by
    ext; simp [cornersOf]; tauto
  dsimp only at ab bc ca
  rw [first] at bc; rw [last] at ca
  exact ⟨fun z hz => ⟨ab.1 z hz,bc.1 z hz,ca.1 z hz⟩,
    fun z hz => ⟨ab.2 z hz,bc.2 z hz,ca.2 z hz⟩⟩

private theorem orientation (t : Tile) : side (-1) t.a t.b t.c = -(side 1 t.a t.b t.c) := by
  unfold side; ring

theorem hull_iff_contains {t : Tile} {s : ℝ} (ht : HasShape t s) (z : ℂ) :
    z ∈ convexHull ℝ (cornersOf t) ↔ Contains t.toTriangle (point z) := by
  have ne := shape_area_ne ht
  constructor
  · intro hz
    rcases lt_or_gt_of_ne ne with hn|hp
    · exact Or.inr ((hull_tests _ _ (by rw [orientation]; linarith : 0 < side (-1) t.a t.b t.c)).1 z hz)
    · exact Or.inl ((hull_tests _ _ hp).1 z hz)
  · rintro (h|h)
    · exact closed_mem_hull t 1 z h ne
    · exact closed_mem_hull t (-1) z h (by rwa [orientation,neg_ne_zero])

theorem interior_iff_inside {t : Tile} {s : ℝ} (ht : HasShape t s) (z : ℂ) :
    z ∈ interior (convexHull ℝ (cornersOf t)) ↔ Inside t.toTriangle (point z) := by
  refine ⟨?_,inside_mem_interior _⟩
  intro hz
  rcases lt_or_gt_of_ne (shape_area_ne ht) with hn|hp
  · exact Or.inr ((hull_tests _ _ (by rw [orientation]; linarith : 0 < side (-1) t.a t.b t.c)).2 z hz)
  · exact Or.inl ((hull_tests _ _ hp).2 z hz)

end Gardner.Penrose.Bridge
