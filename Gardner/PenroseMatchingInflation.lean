module
public import Gardner.PenroseMatchingCoverage
public import Gardner.PenroseMatchingPaired

/-! The locally recognized, rescaled parents tile the plane with the same
arrow rules, so the construction can be repeated at every scale. -/

@[expose] public section
namespace Gardner.Penrose.Matching

theorem parents_valid {T} (v : IsTiling T) : IsTiling (parents v) := by
  have sep := @parent_regions_disjoint T v (parent_halves v)
  refine ⟨parent_regions_cover v,?_,?_,?_⟩
  · exact fun _ hp _ hq ne => sep hp hq ne
  · intro s _ r u hr hu a b
    exact same_edge_sector (fun _ hp _ hq ne => sep hp hq ne) hr hu
      (a.2.1.symm.trans b.2.1) (a.1.symm.trans b.1)
  · intro t ht c
    exact fan_of_edge_mates (fun _ hp _ hq ne => sep hp hq ne)
      (parent_edge_mates v) (t,c) ht

end Gardner.Penrose.Matching
