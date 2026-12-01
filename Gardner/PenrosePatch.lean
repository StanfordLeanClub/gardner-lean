module
public import Gardner.PenrosePatchSimilarity
public import Gardner.PenroseInflationRegular
public import Gardner.PenroseInflationEquivalence

/-! Finite patches of the nested Robinson construction occur in every
balanced regular pentagrid, with a single Euclidean similarity per patch. -/
@[expose] public section
noncomputable section
namespace Gardner.Penrose.Inflation
open Gardner.Robinson Bridge

private theorem both_kinds {γ : Index → ℝ} (regular : Regular γ) (bal : ∑ i, γ i = 0)
    (kind : Kind) : ∃ t, InTriangulation regular t ∧ t.kind = kind := by
  let thin := decide (kind = .thin)
  let j := step thin
  have ne : (0 : Index) ≠ j := by cases kind <;> decide
  let a := -γ 0
  let b := -γ j
  obtain ⟨z,h⟩ := Frame.realize 0 a (if thin then (1+ratio)*(a+b) else b)
  have at0 : projection z 0 = a := by simpa [Frame.coordinates] using h 0
  have atj : projection z j = b := by
    have e := h j
    cases kind <;> simp [j,thin,step,Frame.coordinates] at e ⊢ <;>
      first | exact e | linear_combination e + (a+b)*ratio_sq
  have line (i : Index) (e : projection z i = -γ i) : OnLine γ z i := by
    simp [OnLine,address,e]
  have lo := line 0 at0
  have hi := line j atj
  obtain ⟨up,hu⟩ : ∃ up : Bool, (∑ l, address γ z l) = height up := by
    rcases crossing_height regular bal ne lo hi with e|e
    · exact ⟨false,e⟩
    · exact ⟨true,e⟩
  have cr : Crosses γ 0 (rotate (address γ z) 0) thin up := (cross_iff regular ..).mpr
    ⟨(sum_rotate ..).trans hu,z,rfl,lo,by simpa [j] using hi⟩
  refine ⟨_,crossing_mem regular cr false,?_⟩
  cases kind <;> rfl

/-- An entire finite substitution patch embeds at once. The witness
preserves the hand of each ordered triangle up to a common reflection. -/
theorem supertile_occurs {t : Tile} {s : ℝ} (shape : HasShape t s) (n : ℕ)
    {γ : Index → ℝ} (regular : Regular γ) (bal : ∑ i, γ i = 0) :
    ∃ g : Similarity, ∀ u ∈ iterations [t] n, InTriangulation regular (mapTriangle g.map u) := by
  induction n generalizing γ with
  | zero =>
    obtain ⟨v,hv,kind⟩ := both_kinds regular bal t.kind
    obtain ⟨g,e⟩ := similar_prototiles shape (triangle_shape regular hv) kind.symm
    exact ⟨g,by simpa [iterations,e] using hv⟩
  | succ n ih =>
    let δ := neighbors γ
    have coarse : Regular δ := (regular_neighbors_iff bal).mpr regular
    have balanced : ∑ j, δ j = 0 := sum_neighbors bal
    obtain ⟨g,all⟩ := ih coarse balanced
    obtain ⟨h,expand⟩ := g.expand
    obtain ⟨eq,_⟩ := parameter_inverse bal
    change triple δ = γ at eq
    have fine : Regular (triple δ) := eq ▸ regular
    refine ⟨h,?_⟩
    intro u hu
    obtain ⟨p,hp,hu⟩ := List.mem_flatMap.mp hu
    have mem := List.mem_map_of_mem (f := mapTriangle g.map) hu
    rw [map_children g.map_cut] at mem
    rw [expand]
    have transport {a b : Index → ℝ} (h : a = b) {ha : Regular a} {hb : Regular b}
        {v : Tile} (mem : InTriangulation ha v) : InTriangulation hb v := by cases h; exact mem
    exact transport eq (child_mem_triple coarse balanced fine (all p hp) mem)

/-- Every finite patch of the specific whole-plane Robinson tiling occurs
in every balanced regular pentagrid after a common similarity. -/
theorem robinson_patch_in_pentagrid (tiles : List Tile) (h : ∀ t ∈ tiles, Plane.InTiling t)
    {γ : Index → ℝ} (regular : Regular γ) (bal : ∑ i, γ i = 0) :
    ∃ g : Similarity, ∀ t ∈ tiles, InTriangulation regular (mapTriangle g.map t) := by
  obtain ⟨n,sub⟩ := Plane.common_supertile tiles h
  have shape := Plane.shape_thickAt (Plane.growth^n) (pow_pos (zero_lt_one.trans Plane.growth_gt) n)
  obtain ⟨g,hg⟩ := supertile_occurs shape (4*n) regular bal
  exact ⟨g,fun t ht => hg t (sub ht)⟩

end Gardner.Penrose.Inflation
