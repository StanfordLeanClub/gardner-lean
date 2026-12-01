module
public import Gardner.PenroseStarNeighborhood
public import Gardner.PenrosePentagridAnchor
public import Gardner.PenroseMatchingInflation
public import Gardner.PenroseSingularTiling

/-! # De Bruijn's converse

Coarsen an arbitrary P3 tiling until a single vertex star contains the
disk of interest. Place that star in the regular grid, subdivide back
down, and pin the approximating grids at a common triangle. Compactness
then gives one balanced, possibly singular pentagrid for the whole plane.
The conclusion retains the single and double arrows. -/
@[expose] public section
noncomputable section
namespace Gardner.Penrose.Matching
open Gardner.Robinson Inflation Bridge Set Filter Topology

private def GridCover (T : Set Matching.Tile) (R : ℝ) : Prop :=
  ∃ (γ : Index → ℝ) (reg : Regular γ), (∑ j, γ j) = 0 ∧
    ∃ g : Similarity, g.mirror = false ∧ ‖g.factor‖ = 1 ∧ ∀ z : ℂ, ‖z‖ < R →
      ∃ x : Half T, z ∈ carrier x.triangle ∧ InTriangulation reg (mapTriangle g.map x.triangle)

private theorem small_grid_cover {T} (valid : IsTiling T) : GridCover T (1/100) := by
  obtain ⟨s,hs,rest,fan,cover⟩ := Star.disk_in_vertex_star valid 0
  obtain ⟨g,mirror,unit,copies⟩ := Star.vertex_star_in_pentagrid valid hs fan
  refine ⟨regularOffset,regularOffset_no_triple,regularOffset_sum,g,mirror,unit,fun z hz => ?_⟩
  obtain ⟨p,hp,hit⟩ := cover z (by simpa using hz)
  have inT {first last n L} (f : Fan T first last n L) : ∀ p ∈ L, p.1 ∈ T := by
    induction f with
    | close => simp
    | add hn _ _ ih => simpa using And.intro hn ih
  have belongs : p.1 ∈ T := by rcases List.mem_cons.mp hp with rfl|h; exact hs; exact inT fan _ h
  rw [region_halves] at hit
  rcases hit with h|h
  · exact ⟨⟨(p.1,false),belongs⟩,h,copies p hp false⟩
  · exact ⟨⟨(p.1,true),belongs⟩,h,copies p hp true⟩

private theorem normalize_cut (a b : Point) : normalize (cut a b) = cut (normalize a) (normalize b) := by
  have hn : shrink ≠ 0 := Complex.ofReal_ne_zero.mpr ratio_pos.ne'
  simpa [Similarity.map,reflect,normalize] using (Similarity.mk false shrink hn 0).map_cut a b

private theorem lift_grid_cover {T} (valid : IsTiling T) {R : ℝ} (coarseCover : GridCover (parents valid) R) :
    GridCover T (Real.goldenRatio*R) := by
  obtain ⟨γ,reg,bal,g,mirror,unit,cover⟩ := coarseCover
  let δ := triple γ
  have reg' : Regular δ := (regular_triple_iff bal).mpr reg
  have bal' : ∑ j, δ j = 0 := by rw [sum_triple,bal]; norm_num
  let h : Similarity := ⟨false,g.factor,g.factor_ne,stretch*g.origin⟩
  have eq (p : Point) : h.map p = Real.goldenRatio • g.map (normalize p) := by
    have scale (z : ℂ) : Real.goldenRatio • point z = point (stretch*z) := by
      ext <;> simp [point,stretch_eq_golden]
    simp only [h,Similarity.map,mirror,reflect,Bool.false_eq_true,ite_false,normalize,coord_point,scale]
    apply congrArg point
    rw [mul_add]
    have sc := shrink_mul_stretch
    linear_combination -(g.factor*coord p)*sc
  have mapped (t : Robinson.Tile) : mapTriangle h.map t = expandTile (mapTriangle g.map (normalizeTriangle t)) := by
    simp [mapTriangle,expandTile,normalizeTriangle,eq]
  refine ⟨δ,reg',bal',h,rfl,unit,fun z hz => ?_⟩
  have small : ‖shrink*z‖ < R := by
    rw [norm_mul,shrink,Complex.norm_real,Real.norm_of_nonneg ratio_pos.le]
    have sm := mul_lt_mul_of_pos_left hz ratio_pos
    simpa [← mul_assoc,ratio_mul_golden] using sm
  obtain ⟨s,hit,copy⟩ := cover _ small
  have parent : s.triangle ∈ normalizeTriangle '' coarse valid :=
    parent_halves valid ▸ (show s.triangle ∈ range (Half.triangle (T := parents valid)) from ⟨s,rfl⟩)
  obtain ⟨raw,⟨seed,thin,rfl⟩,he⟩ := parent
  rw [← he,carrier_normalize] at hit
  change stretch*(shrink*z) ∈ carrier (parentTriangle valid seed) at hit
  rw [← mul_assoc,mul_comm stretch shrink,shrink_mul_stretch,one_mul] at hit
  obtain ⟨child,mem,inside⟩ := (children_carrier _ _).mp hit
  obtain ⟨x,_,rfl⟩ := (children_members valid seed thin _).mp mem
  have hc := List.mem_map_of_mem (f := mapTriangle normalize) mem
  rw [map_children normalize_cut] at hc
  change normalizeTriangle x.triangle ∈ children (normalizeTriangle (parentTriangle valid seed)) at hc
  rw [he] at hc
  have cg := List.mem_map_of_mem (f := mapTriangle g.map) hc
  rw [map_children g.map_cut] at cg
  exact ⟨x,inside,by rw [mapped]; exact child_mem_triple reg bal reg' copy cg⟩

private theorem disk_grid_cover (n : ℕ) {T} (valid : IsTiling T) :
    GridCover T (Real.goldenRatio^n * (1/100)) := by
  induction n generalizing T with
  | zero => simpa using small_grid_cover valid
  | succ n ih =>
    simpa only [pow_succ',mul_assoc] using lift_grid_cover valid (ih (parents_valid valid))

private theorem half_unit {T} (x : Half T) : HasShape x.triangle 1 := by
  let t := x.val.1
  have h := half_shape t.frame (if t.shape = .thin then x.val.2 else !x.val.2)
  rw [frame_half] at h
  change HasShape (asHalf t x.val.2) 1
  split at h <;> simpa using h

/-- Direct rigid placement of a marked rhomb. The arrow labels move with
its shape and heading. -/
def Tile.place (u z : ℂ) (unit : ‖u‖=1) (t : Tile) : Tile :=
  ⟨t.shape,u*t.origin+z,u*t.heading,by simp [unit,t.unit]⟩

theorem Tile.place_point (u z : ℂ) (unit : ‖u‖=1) (t : Tile) (c : Corner) :
    (t.place u z unit).point c = u*t.point c+z := by
  cases c <;> simp [Tile.place,Tile.point] <;> ring

private theorem placed_half {g : Similarity} (mirror : g.mirror = false) (unit : ‖g.factor‖=1)
    (t : Tile) (b : Bool) :
    asHalf (t.place g.factor g.origin unit) b = mapTriangle g.map (asHalf t b) := by
  have shape : (t.place g.factor g.origin unit).shape = t.shape := rfl
  simp [asHalf,Half.triangle,Half.a,Half.b,Half.c,Half.kind,Tile.place_point,shape,mapTriangle,Similarity.map,mirror,reflect]
  exact ⟨⟨rfl,rfl⟩,rfl⟩

/-- Every whole-plane tiling by the two unit P3 rhombs with matching
arrows is the dual of a balanced pentagrid up to a rotation and a
translation. At a singular phase γ, θ − γ gives the common infinitesimal
perturbation, with θ itself balanced and regular. -/
theorem de_bruijn_converse {T : Set Tile} (valid : IsTiling T) :
    ∃ (u z : ℂ) (unit : ‖u‖ = 1) (γ θ : Index → ℝ),
      (∑ j, γ j) = 0 ∧ (∑ j, θ j) = 0 ∧ Regular θ ∧
      Tile.place u z unit '' T = resolvedRhombs γ (θ-γ) := by
  classical
  choose δ reg bal g mir un cover using fun n => disk_grid_cover n valid
  let S := range (Half.triangle (T := T))
  have approx (t : Robinson.Tile) (ht : t ∈ S) :
      ∀ᶠ n in atTop, InTriangulation (reg n) (mapTriangle (g n).map t) := by
    obtain ⟨x,rfl⟩ := ht
    obtain ⟨z,inside⟩ := triangle_interior_nonempty (half_unit x)
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (100*‖z‖) Real.one_lt_goldenRatio
    filter_upwards [eventually_ge_atTop n] with m hm
    have high := pow_le_pow_right₀ Real.one_lt_goldenRatio.le hm
    obtain ⟨y,hit,copy⟩ := cover m z (by linarith)
    have same : x=y := by
      by_contra ne
      exact disjoint_left.mp (interior_avoids_closed (fine_disjoint valid ne) (convex_convexHull ..)
        (triangle_interior_nonempty (half_unit y))) inside hit
    simpa only [same] using copy
  have covers (z : ℂ) : ∃ t ∈ S, z ∈ convexHull ℝ (cornersOf t) := by
    obtain ⟨r,hr,hz⟩ := valid.cover z
    rw [region_halves] at hz
    rcases hz with h|h
    · exact ⟨_,⟨⟨(r,false),hr⟩,rfl⟩,h⟩
    · exact ⟨_,⟨⟨(r,true),hr⟩,rfl⟩,h⟩
  obtain ⟨t,ht,_⟩ := covers 0
  obtain ⟨x,rfl⟩ := ht
  have edge : coord x.triangle.a ≠ coord x.triangle.b := by
    intro e
    have h := (half_unit x).2.1
    have ab := congrArg point e
    change x.triangle.a=x.triangle.b at ab
    simp [ab,distanceSq] at h
  obtain ⟨G,γ,θ,⟨n,fac,mirror⟩,bγ,bθ,rθ,plane⟩ :=
    pentagrid_of_patch_placements (T := S) ⟨x,rfl⟩ edge covers reg bal g approx
  have unit : ‖G.factor‖=1 := fac ▸ un n
  have halves := placed_half (mirror.trans (mir n)) unit
  refine ⟨G.factor,G.origin,unit,γ,θ,bγ,bθ,rθ,?_⟩
  ext t
  change (∃ r ∈ T, r.place G.factor G.origin unit = t) ↔ ∃ b, ResolvedTriangle γ (θ-γ) (asHalf t b)
  constructor
  · rintro ⟨r,hr,rfl⟩
    refine ⟨false,?_⟩
    rw [halves]
    change _ ∈ {t | ResolvedTriangle γ (θ-γ) t}
    rw [← plane]
    exact mem_image_of_mem _ (show asHalf r false ∈ S from ⟨⟨(r,false),hr⟩,rfl⟩)
  · rintro ⟨b,hb⟩
    obtain ⟨_,⟨x,rfl⟩,e⟩ := (show asHalf t b ∈ mapTriangle G.map '' S from plane.symm ▸ hb)
    change mapTriangle G.map (asHalf x.val.1 x.val.2) = _ at e
    rw [← halves] at e
    exact ⟨_,x.property,(asHalf_injective e).1⟩

private theorem place_valid {T : Set Tile} (v : IsTiling T) (u z : ℂ) (unit : ‖u‖ = 1) :
    IsTiling (Tile.place u z unit '' T) := by
  let M (p : ℂ) := u*p+z
  let P := Tile.place u z unit
  have nz : u ≠ 0 := by intro h; simp [h] at unit
  let g : Similarity := ⟨false,u,nz,z⟩
  have hull (t : Tile) : M '' t.region = (P t).region := by
    rw [region_halves,region_halves,Set.image_union]
    have half (b : Bool) : M '' carrier (asHalf t b) = carrier (asHalf (P t) b) := by
      rw [show asHalf (P t) b = _ from placed_half (g := g) rfl unit t b]
      exact g.hull _
    rw [half,half]
  have inj : Function.Injective M := fun a b h => mul_left_cancel₀ nz (add_right_cancel h)
  have pre (t : Tile) : M ⁻¹' (P t).region = t.region := by rw [← hull,preimage_image_eq _ inj]
  have surj : Function.Surjective M := g.surjective
  have cont : Continuous M := (continuous_const.mul continuous_id).add continuous_const
  have sep : ∀ a ∈ P '' T, ∀ b ∈ P '' T, a ≠ b → Disjoint (interior a.region) (interior b.region) := by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ ne
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨x,rfl⟩ := surj p
    have inside (s : Tile) (h : M x ∈ interior (P s).region) : x ∈ interior s.region := by
      rw [← pre]
      exact preimage_interior_subset_interior_preimage cont h
    exact disjoint_left.mp (v.separate _ ha _ hb (fun e => ne (congrArg P e))) (inside _ hp) (inside _ hq)
  let sector (s : Sector) : Sector := (P s.1,s.2)
  have adj {s r : Sector} (h : Follows s r) : Follows (sector s) (sector r) := by
    exact ⟨by simp only [sector,P,Tile.place_point,h.1],
      by simp only [sector,P,Tile.place_point,h.2.1],h.2.2⟩
  have fan {first last n rest} (h : Fan T first last n rest) :
      Fan (P '' T) (sector first) (sector last) n (rest.map sector) := by
    induction h with
    | close h => exact .close (adj h)
    | add hn e _ ih => exact .add (mem_image_of_mem P hn) (adj e) ih
  refine ⟨fun p => ?_,sep,fun s _ r k hr hk a b =>
    same_edge_sector sep hr hk (a.2.1.symm.trans b.2.1) (a.1.symm.trans b.1),?_⟩
  · obtain ⟨x,rfl⟩ := surj p
    obtain ⟨t,ht,hx⟩ := v.cover x
    exact ⟨_,mem_image_of_mem P ht,hull t ▸ mem_image_of_mem M hx⟩
  · rintro _ ⟨t,ht,rfl⟩ c
    obtain ⟨rest,h⟩ := v.fans t ht c
    exact ⟨_,fan h⟩

/-- A characterization of the full space of arrow-matched P3 tilings:
exactly the rigid placements of the resolved balanced pentagrid duals. -/
theorem isTiling_iff_pentagrid (T : Set Tile) :
    IsTiling T ↔ ∃ (u z : ℂ) (unit : ‖u‖ = 1) (γ θ : Index → ℝ),
      (∑ j, γ j) = 0 ∧ (∑ j, θ j) = 0 ∧ Regular θ ∧
      Tile.place u z unit '' T = resolvedRhombs γ (θ-γ) := by
  refine ⟨de_bruijn_converse,?_⟩
  rintro ⟨u,z,unit,γ,θ,bγ,bθ,rθ,e⟩
  have inv : ‖u⁻¹‖=1 := by simp [unit]
  have nz : u ≠ 0 := by intro h; simp [h] at unit
  have v := place_valid (resolvedRhombs_valid bγ bθ rθ) u⁻¹ (-(u⁻¹*z)) inv
  have undo (t : Tile) : (t.place u z unit).place u⁻¹ (-(u⁻¹*z)) inv = t := by
    cases t; simp [Tile.place,mul_add,nz]
  simpa only [← e,Set.image_image,undo,Set.image_id'] using v

end Gardner.Penrose.Matching
