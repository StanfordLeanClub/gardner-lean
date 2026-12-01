module
public import Gardner.PenroseInflationRealization
public import Gardner.PenroseInflationCover
import Mathlib.Analysis.Convex.Topology

/-! Robinson subdivision commutes with the de Bruijn change of offsets. -/
@[expose] public section
noncomputable section
namespace Gardner.Penrose.Inflation
open Set Gardner.Robinson Gardner.Penrose.Bridge

/-- The height-ordered triangles of the fine pentagrid are exactly the
magnified Robinson children of the coarse pentagrid triangles. Both sides
describe sets of tiles in the whole Euclidean plane. -/
theorem subdivision_equivalence {γ : Index → ℝ} (regular : Regular γ)
    (balanced : ∑ j, γ j = 0) (fine : Regular (triple γ)) (v : Tile) :
    InTriangulation fine v ↔ ∃ t, InTriangulation regular t ∧ ∃ u ∈ children t, expandTile u = v := by
  constructor
  · intro hv
    obtain ⟨p,hp⟩ := triangle_interior_nonempty (triangle_shape fine hv)
    obtain ⟨t,ht,u,hu,hp'⟩ := expanded_children_cover regular p
    refine ⟨t,ht,u,hu,?_⟩
    have hi := child_mem_triple regular balanced fine ht hu
    by_contra distinct
    have separate := triangulation_disjoint fine hv hi (Ne.symm distinct)
    have cl := (convex_convexHull ℝ (cornersOf (expandTile u))).closure_interior_eq_closure_of_nonempty_interior
      (triangle_interior_nonempty (triangle_shape fine hi))
    have near := mem_closure_iff.mp (cl.symm ▸ subset_closure hp')
    obtain ⟨q,hq,hq'⟩ := near _ isOpen_interior hp
    exact Set.disjoint_left.mp separate hq hq'
  · rintro ⟨t,ht,u,hu,rfl⟩
    exact child_mem_triple regular balanced fine ht hu

end Gardner.Penrose.Inflation
