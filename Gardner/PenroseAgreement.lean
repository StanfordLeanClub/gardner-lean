module
public import Gardner.PenrosePatchLanguage
public import Gardner.PenroseRepetitivityFinite
public import Gardner.PenroseGridMatching

/-! Agreement on disks and the P3 arrow decorations on pentagrid rhombs. -/
@[expose] public section
noncomputable section
namespace Gardner.Penrose.Inflation
open Set Gardner.Robinson Bridge Plane

private theorem Similarity.continuous_act (g : Similarity) : Continuous g.act := by
  change Continuous (fun z : ℂ => g.factor * reflect g.mirror z + g.origin)
  cases g.mirror <;> simp [reflect] <;> fun_prop

private theorem Similarity.injective_act (g : Similarity) : Function.Injective g.act := by
  intro x y eq
  have h := g.dist x y
  rw [eq,dist_self,eq_comm,mul_eq_zero] at h
  exact dist_eq_zero.mp (h.resolve_left (norm_ne_zero_iff.mpr g.factor_ne))

private theorem plane_disjoint {u v : Tile} (hu : InTiling u) (hv : InTiling v) (ne : u ≠ v) :
    Disjoint (interior (convexHull ℝ (cornersOf u))) (convexHull ℝ (cornersOf v)) := by
  apply interior_avoids_closed _ (convex_convexHull ..) (triangle_interior_nonempty (tile_shape hv))
  apply Set.disjoint_left.mpr
  intro z hi hj
  exact interiors_disjoint hu hv ne (point z) ⟨(interior_iff_inside (tile_shape hu) z).mp hi,
    (interior_iff_inside (tile_shape hv) z).mp hj⟩

/-- On any bounded open disk one similarity aligns the two entire tilings:
every grid tile meeting the disk comes from the substitution plane, and
every substitution tile whose image meets it belongs to the grid. -/
theorem agree_on_disk {γ : Index → ℝ} (reg : Regular γ) (bal : ∑ i, γ i = 0) (R : ℝ) :
    ∃ g : Similarity,
      (∀ t, InTriangulation reg t → (convexHull ℝ (cornersOf t) ∩ Metric.ball 0 R).Nonempty →
        ∃ u, InTiling u ∧ mapTriangle g.map u = t) ∧
      (∀ u, InTiling u → (convexHull ℝ (cornersOf (mapTriangle g.map u)) ∩ Metric.ball 0 R).Nonempty →
        InTriangulation reg (mapTriangle g.map u)) := by
  classical
  let S := {t | InTriangulation reg t ∧ (convexHull ℝ (cornersOf t) ∩ Metric.closedBall 0 R).Nonempty}
  have fin : S.Finite := finite_tiles_meeting reg R
  let P := fin.toFinset.toList
  have mem (t : Tile) : t ∈ P ↔ t ∈ S := by simp [P]
  obtain ⟨g,copy⟩ := pentagrid_patch_in_robinson reg bal P (fun t h => ((mem t).mp h).1)
  have first t (ht : InTriangulation reg t) (hit : (convexHull ℝ (cornersOf t) ∩ Metric.ball 0 R).Nonempty) :=
    copy t ((mem t).mpr ⟨ht,hit.mono (inter_subset_inter_right _ Metric.ball_subset_closedBall)⟩)
  refine ⟨g,first,?_⟩
  intro u hu hit
  obtain ⟨z,hm,openBall⟩ := hit
  rw [← g.hull] at hm
  obtain ⟨p,hp,rfl⟩ := hm
  let H := convexHull ℝ (cornersOf u)
  have near : p ∈ closure (interior H) := by
    rw [(convex_convexHull ..).closure_interior_eq_closure_of_nonempty_interior
      (triangle_interior_nonempty (tile_shape hu))]
    exact subset_closure hp
  obtain ⟨w,inBall,inside⟩ := mem_closure_iff.mp near _ (Metric.isOpen_ball.preimage g.continuous_act) openBall
  obtain ⟨t,ht,htw⟩ := triangulation_covers reg (g.act w)
  obtain ⟨v,hv,rfl⟩ := first t ht ⟨_,htw,inBall⟩
  rw [← g.hull] at htw
  obtain ⟨q,hq,eq⟩ := htw
  have eqw := g.injective_act eq
  subst q
  have same : u = v := by
    by_contra ne
    exact Set.disjoint_left.mp (plane_disjoint hu hv ne) inside hq
  rwa [same]

private theorem act_corner (g : Similarity) (u : Tile) {p : ℂ} (hp : p ∈ cornersOf u) :
    g.act p ∈ cornersOf (mapTriangle g.map u) := by
  rcases hp with h|h|h <;> change _ = _ at h <;> subst p <;>
    simp [cornersOf,mapTriangle,Similarity.act,Similarity.map]

theorem grid_stars {γ : Index → ℝ} (reg : Regular γ) (bal : ∑ i, γ i = 0)
    (t : Tile) (ht : InTriangulation reg t) : ∃ (g : Similarity) (r : Tile),
      InTiling r ∧ mapTriangle g.map r = t ∧ ∀ u, InTiling u → (cornersOf r ∩ cornersOf u).Nonempty →
      InTriangulation reg (mapTriangle g.map u) := by
  let R := max ‖coord t.a‖ (max ‖coord t.b‖ ‖coord t.c‖) + 1
  have bound {z} (h : z ∈ cornersOf t) : z ∈ Metric.ball 0 R := by
    rw [Metric.mem_ball,dist_zero_right]
    rcases h with e|e|e <;> change _ = _ at e <;> subst z <;> dsimp [R] <;> grind
  obtain ⟨g,grid,plane⟩ := agree_on_disk reg bal R
  have corner : coord t.a ∈ cornersOf t := by simp [cornersOf]
  obtain ⟨r,hr,eq⟩ := grid t ht ⟨_,subset_convexHull ℝ _ corner,bound corner⟩
  refine ⟨g,r,hr,eq,?_⟩
  rintro u hu ⟨p,pr,pu⟩
  have hpr := act_corner g r pr
  rw [eq] at hpr
  exact plane u hu ⟨_,subset_convexHull ℝ _ (act_corner g u pu),bound hpr⟩

end Gardner.Penrose.Inflation

namespace Gardner.Penrose.Matching

/-- Every balanced regular pentagrid's geometric rhomb tiling admits the
two P3 arrow markings. The unordered corner sets are exactly its dual cells. -/
theorem regular_grid_matched {γ : Index → ℝ} (reg : Regular γ) (balanced : ∑ i, γ i = 0) :
    IsTiling (gridRhombs reg) :=
  grid_matched_of_stars reg (Inflation.grid_stars reg balanced)

end Gardner.Penrose.Matching
