module
public import Gardner.PenroseBridgeGeometry
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! Strict oriented-area tests give interior points of the convex hull. -/
@[expose] public section
noncomputable section
namespace Gardner.Penrose.Bridge
open Set Gardner.Robinson

private theorem side_cycle (a b c : Point) : side 1 a b c = side 1 b c a := by
  unfold side; ring

theorem shape_area_ne {t : Tile} {s : ℝ} (ht : HasShape t s) :
    side 1 t.a t.b t.c ≠ 0 := by
  obtain ⟨hs,hab,hac,hbc⟩ := ht
  let d := distanceSq t.b t.c
  have ratio_bounds : 0 < ratio^2 ∧ ratio^2 < 4 ∧ 0 < (1+ratio)^2 ∧ (1+ratio)^2 < 4 := by
    have := ratio_pos; have := ratio_lt_one
    exact ⟨by nlinarith [ratio_sq], by nlinarith [ratio_sq], by nlinarith [ratio_sq], by nlinarith [ratio_sq]⟩
  have hd : 0 < d ∧ d < 4*s := by
    dsimp [d]; rw [hbc]
    split <;> exact ⟨mul_pos (by tauto) hs,mul_lt_mul_of_pos_right (by tauto) hs⟩
  have gram : 4*(side 1 t.a t.b t.c)^2 =
      4*distanceSq t.a t.b*distanceSq t.a t.c -
      (distanceSq t.a t.b+distanceSq t.a t.c-d)^2 := by
    dsimp [d,distanceSq,side]; ring
  rw [hab,hac] at gram
  intro h
  rw [h] at gram
  nlinarith [mul_pos hd.1 (sub_pos.mpr hd.2)]

private theorem open_inside (t : Tile) : IsOpen {z : ℂ | Inside t.toTriangle (point z)} := by
  have side_open (s : ℝ) (a b : Point) : IsOpen {z : ℂ | 0 < side s a b (point z)} := by
    apply isOpen_lt continuous_const
    dsimp [side,point]
    fun_prop
  exact ((side_open _ _ _).inter ((side_open _ _ _).inter (side_open _ _ _))).union
    ((side_open _ _ _).inter ((side_open _ _ _).inter (side_open _ _ _)))

theorem closed_mem_hull (t : Tile) (s : ℝ) (x : ℂ)
    (h : closedOn s t.toTriangle (point x)) (nonzero : side s t.a t.b t.c ≠ 0) :
    x ∈ convexHull ℝ (cornersOf t) := by
  let A := side s t.b t.c (point x)
  let B := side s t.c t.a (point x)
  let C := side s t.a t.b (point x)
  let D := A+B+C
  have ha : 0 ≤ A := h.2.1
  have hb : 0 ≤ B := h.2.2
  have hc : 0 ≤ C := h.1
  have equiv : D = side s t.a t.b t.c := by dsimp [D,A,B,C,side]; ring
  have hd : 0 < D := lt_of_le_of_ne (by dsimp [D]; positivity) (by rw [equiv]; exact Ne.symm nonzero)
  let w : Fin 3 → ℝ := ![A/D,B/D,C/D]
  let v : Fin 3 → ℂ := ![coord t.a,coord t.b,coord t.c]
  have weights : ∀ j ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w j := by
    intro j _; fin_cases j <;> dsimp [w] <;> positivity
  have total : ∑ j, w j = 1 := by
    simp [w,Fin.sum_univ_succ]; field_simp; dsimp [D]; ring
  have members : ∀ j ∈ (Finset.univ : Finset (Fin 3)), v j ∈ convexHull ℝ (cornersOf t) := by
    intro j _; apply subset_convexHull; fin_cases j <;> simp [cornersOf,v]
  have in_hull := (convex_convexHull ℝ _).sum_mem weights total members
  convert in_hull using 1
  apply Complex.ext <;> simp [w,v,Fin.sum_univ_succ,coord] <;>
    field_simp <;> dsimp [D,A,B,C,side,point] <;> ring

theorem inside_mem_interior (t : Tile) {z : ℂ} (h : Inside t.toTriangle (point z)) :
    z ∈ interior (convexHull ℝ (cornersOf t)) := by
  apply interior_maximal (t := {x | Inside t.toTriangle (point x)}) _ (open_inside t) h
  intro x hx
  obtain ⟨s, h⟩ : ∃ s : ℝ, openOn s t.toTriangle (point x) := by
    rcases hx with h|h
    · exact ⟨1,h⟩
    · exact ⟨-1,h⟩
  apply closed_mem_hull t s x ⟨h.1.le,h.2.1.le,h.2.2.le⟩
  have sum : side s t.a t.b t.c = side s t.a t.b (point x) +
      side s t.b t.c (point x) + side s t.c t.a (point x) := by unfold side; ring
  rw [sum]
  exact (add_pos (add_pos h.1 h.2.1) h.2.2).ne'

theorem triangle_interior_nonempty {t : Tile} {s : ℝ} (ht : HasShape t s) :
    (interior (convexHull ℝ (cornersOf t))).Nonempty := by
  let x := (coord t.a + coord t.b + coord t.c) / 3
  refine ⟨x,inside_mem_interior t ?_⟩
  have angle (u : ℝ) (a b c : Point) :
      side u a b (point ((coord a+coord b+coord c)/3)) = u * side 1 a b c / 3 := by
    simp [side,point,coord]; ring
  have hb : x = (coord t.b+coord t.c+coord t.a)/3 := by unfold x; ring
  have hc : x = (coord t.c+coord t.a+coord t.b)/3 := by unfold x; ring
  have interior_sign (u : ℝ) (h : 0 < u * side 1 t.a t.b t.c) :
      openOn u t.toTriangle (point x) := by
    refine ⟨?_,?_,?_⟩
    · rw [show x = _ from rfl,angle]; positivity
    · rw [hb,angle, ← side_cycle t.a t.b t.c]; positivity
    · rw [hc,angle, side_cycle t.c t.a t.b]; positivity
  rcases lt_or_gt_of_ne (shape_area_ne ht) with hn|hp
  · exact Or.inr (interior_sign _ (by linarith))
  · exact Or.inl (interior_sign _ (by linarith))

end Gardner.Penrose.Bridge
