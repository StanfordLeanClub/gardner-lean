module
public import Gardner.PenrosePatchDisk
public import Gardner.PenroseRepetitivityDensity

/-! Mutual occurrence of finite patches in the two whole-plane constructions. -/
@[expose] public section
noncomputable section
namespace Gardner.Penrose.Inflation
open Set Gardner.Robinson Bridge Plane

/-- No point of one tile's open interior can lie on another closed tile.
Convexity and nonempty interior ensure that boundary points are approached
from the interior. -/
theorem interior_avoids_closed {A B : Set ℂ} (sep : Disjoint (interior A) (interior B))
    (conv : Convex ℝ B) (full : (interior B).Nonempty) :
    Disjoint (interior A) B := by
  refine Set.disjoint_left.mpr fun x hx hb => ?_
  have cl := conv.closure_interior_eq_closure_of_nonempty_interior full
  obtain ⟨y,hy,hi⟩ := mem_closure_iff.mp (cl.symm ▸ subset_closure hb) _ isOpen_interior hx
  exact Set.disjoint_left.mp sep hy hi

private theorem bounded_patch (P : List Tile) :
    ∃ M : ℝ, ∀ t ∈ P, ∀ z ∈ cornersOf t, ‖z‖ ≤ M := by
  induction P with
  | nil => exact ⟨0,by simp⟩
  | cons t P ih =>
    obtain ⟨M,h⟩ := ih
    let N := max ‖coord t.a‖ (max ‖coord t.b‖ ‖coord t.c‖)
    refine ⟨max M N,?_⟩
    rintro u hu z hz
    rcases List.mem_cons.mp hu with rfl|rest
    · apply le_trans _ (le_max_right ..)
      rcases hz with h|h|h <;> change _ = _ at h <;> subst z <;> dsimp [N] <;> grind
    · exact (h _ rest _ hz).trans (le_max_left ..)

private theorem shifted_corners (t : Tile) (v : ℂ) :
    cornersOf (Plane.shifted t (point v)) = (· + v) '' cornersOf t := by
  have add (p : Point) : coord (p+point v) = coord p + v := rfl
  simp [cornersOf,Plane.shifted,add]

def Similarity.move (g : Similarity) (v : ℂ) : Similarity := {g with origin := g.origin+v}

theorem Similarity.move_tile (g : Similarity) (v : ℂ) (t : Tile) :
    mapTriangle (g.move v).map t = Plane.shifted (mapTriangle g.map t) (point v) := by
  have add (a b : ℂ) : point (a+b) = point a + point b := rfl
  simp [Similarity.move,Similarity.map,mapTriangle,Plane.shifted,← add_assoc,add]

/-- Conversely, each finite pentagrid patch is the image of actual members
of the repo's explicit nested Robinson plane, by one common similarity. -/
theorem pentagrid_patch_in_robinson {γ : Index → ℝ} (regular : Regular γ) (balanced : ∑ i, γ i = 0)
    (P : List Tile) (hp : ∀ t ∈ P, InTriangulation regular t) :
    ∃ g : Similarity, ∀ t ∈ P, ∃ u, Plane.InTiling u ∧ mapTriangle g.map u = t := by
  obtain ⟨R,_,dense⟩ := patch_repetitive regular balanced P hp
  obtain ⟨M,hM⟩ := bounded_patch P
  obtain ⟨n,g,c,all,covers⟩ := embedded_disk regular balanced (M+R+1)
  obtain ⟨v,hv,copy⟩ := dense c
  refine ⟨g.move (-v),?_⟩
  intro t ht
  let s := Plane.shifted t (point v)
  have hs : InTriangulation regular s := copy _ ht
  obtain ⟨x,hx⟩ := triangle_interior_nonempty (triangle_shape regular hs)
  have inside : convexHull ℝ (cornersOf s) ⊆ Metric.closedBall c (M+R) := by
    apply convexHull_min _ (convex_closedBall ..)
    rw [show cornersOf s = _ from shifted_corners t v]
    rintro _ ⟨z,hz,rfl⟩
    rw [Metric.mem_closedBall,dist_eq_norm,add_sub_assoc]
    exact (norm_add_le ..).trans (add_le_add (hM _ ht _ hz) hv)
  have near := inside (interior_subset hx)
  obtain ⟨u,hu,hxu⟩ := covers x ((Metric.closedBall_subset_ball (by linarith)) near)
  have eq : mapTriangle g.map u = s := by
    by_contra ne
    have dis := triangulation_disjoint regular hs (all _ hu) (Ne.symm ne)
    exact Set.disjoint_left.mp (interior_avoids_closed dis (convex_convexHull ..)
      (triangle_interior_nonempty (triangle_shape regular (all _ hu)))) hx hxu
  refine ⟨u,⟨n,hu⟩,?_⟩
  rw [g.move_tile, eq]
  have cancel : point v + point (-v) = 0 := by ext <;> simp [point]
  simp only [s,Plane.shifted,add_assoc,cancel,add_zero]

end Gardner.Penrose.Inflation
