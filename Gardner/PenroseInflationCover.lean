module
public import Gardner.PenroseInflationGeometry
public import Gardner.PenroseBridgeArea
import Mathlib.Tactic.FieldSimp

/-! Closed convex hulls of the expanded Robinson children cover their parent at the expanded scale. -/
@[expose] public section
noncomputable section
namespace Gardner.Penrose.Inflation
open Gardner.Robinson Gardner.Penrose.Bridge Set

private theorem expand_mem {t : Tile} {z : ℂ} (h : z ∈ convexHull ℝ (cornersOf t)) :
    (Real.goldenRatio : ℂ) * z ∈ convexHull ℝ (cornersOf (expandTile t)) := by
  let a := (Real.goldenRatio : ℂ)
  have mul_point (p : Point) : coord (Real.goldenRatio • p) = a*coord p := by
    apply Complex.ext <;> simp [a,coord]
  let set := convexHull ℝ (cornersOf (expandTile t))
  have sub : cornersOf t ⊆ (fun z => a*z) ⁻¹' set := by
    rintro x (rfl|rfl|rfl) <;> apply subset_convexHull <;>
      simp [cornersOf,expandTile,mul_point]
  have lin : IsLinearMap ℝ (fun z : ℂ => a*z) :=
    ⟨fun _ _ => mul_add .., fun _ _ => mul_smul_comm ..⟩
  exact convexHull_min sub ((convex_convexHull ℝ _).is_linear_preimage lin) h

theorem expanded_children_cover {γ : Index → ℝ} (regular : Regular γ) (z : ℂ) :
    ∃ t, InTriangulation regular t ∧ ∃ u ∈ children t,
      z ∈ convexHull ℝ (cornersOf (expandTile u)) := by
  let a := (Real.goldenRatio : ℂ)
  obtain ⟨t,ht,hz⟩ := triangulation_covers regular (z/a)
  have shape := triangle_shape regular ht
  obtain ⟨u,hu,h⟩ := (children_cover t _).mp ((hull_iff_contains shape _).mp hz)
  have member := (hull_iff_contains (children_shape t _ shape u hu) (z/a)).mpr h
  refine ⟨t,ht,u,hu,?_⟩
  have ne : a ≠ 0 := by dsimp [a]; exact_mod_cast Real.goldenRatio_pos.ne'
  convert expand_mem member using 1
  change z = a*(z/a); field_simp

end Gardner.Penrose.Inflation
