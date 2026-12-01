module
public import Gardner.PenroseDihedral
public import Gardner.PenroseRhombEquivalence

/-! De Bruijn's parameter equivalence for whole-plane marked P3 tilings. -/
@[expose] public section
noncomputable section
namespace Gardner.Penrose.Inflation
open Gardner.Robinson Bridge Set

def halves (T : Set Matching.Tile) := range (Matching.Half.triangle (T := T))
def GridParameter.triangles (p : GridParameter) := {t | ResolvedTriangle p.offset p.velocity t}

def Similarity.onTiles (g : Similarity) (S : Set Tile) := mapTriangle g.map '' S
def translation (z : ℂ) : Similarity := ⟨false,1,one_ne_zero,z⟩

theorem Similarity.map_compose (g h : Similarity) (x : Point) :
    (g.compose h).map x = g.map (h.map x) := congrArg point (g.compose_act h (coord x))
theorem Similarity.onTiles_compose (g h : Similarity) (S : Set Tile) :
    (g.compose h).onTiles S = g.onTiles (h.onTiles S) := by
  simp only [onTiles,image_image]; congr 1; funext t; simp [mapTriangle,Similarity.map_compose]
theorem Similarity.map_inverse (g : Similarity) (x : Point) : g.inverse.map (g.map x) = x :=
  congrArg point (g.inverse_act (coord x))
theorem Similarity.onTiles_inverse (g : Similarity) (S : Set Tile) :
    g.inverse.onTiles (g.onTiles S) = S := by
  simp only [onTiles,image_image]
  have e (t : Tile) : mapTriangle g.inverse.map (mapTriangle g.map t) = t := by
    cases t; simp [mapTriangle,g.map_inverse]
  simp only [e,image_id']

theorem translation_tile (z : ℂ) (t : Tile) :
    mapTriangle (translation z).map t = Plane.shifted t (point z) := by
  cases t with | mk tri kind => cases tri; simp [mapTriangle,translation,Similarity.map,reflect,Plane.shifted,point,coord]; exact ⟨rfl,rfl,rfl⟩

/-- Congruence acts on the ordered Robinson halves. Their marked base endpoints
determine the arrowed rhomb, including under an orientation-reversing isometry. -/
def Congruent (T U : Set Matching.Tile) : Prop :=
  ∃ g : Similarity, ‖g.factor‖=1 ∧ g.onTiles (halves T) = halves U

theorem place_halves (T : Set Matching.Tile) (a b : ℂ) (ha : ‖a‖=1) :
    let g : Similarity := ⟨false,a,by intro e; simp [e] at ha,b⟩
    halves (Matching.Tile.place a b ha '' T) = g.onTiles (halves T) := by
  intro g; ext t
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨r,hr,er⟩ := x.property
    refine ⟨_,⟨⟨(r,x.val.2),hr⟩,rfl⟩,?_⟩
    change mapTriangle g.map (Matching.asHalf r _) = Matching.asHalf x.val.1 _
    rw [← Matching.placed_half (g := g) rfl ha,er]
  · rintro ⟨_,⟨⟨⟨r,s⟩,hr⟩,rfl⟩,rfl⟩
    exact ⟨⟨(_,s),mem_image_of_mem _ hr⟩,Matching.placed_half (g := g) rfl ha r s⟩

theorem same_triangles_iff (p q : GridParameter) : p.triangles = q.triangles ↔ p.rhombs=q.rhombs := by
  constructor
  · exact congrArg Matching.assembled
  · intro h; exact (parameter_halves p).symm.trans ((congrArg halves h).trans (parameter_halves q))

theorem shift_triangles (p : GridParameter) (m : Labels) (hm : ∑ j, m j = 0) :
    (p.shift m hm).triangles = (translation (evalLabel 0 m)).onTiles p.triangles := by
  rw [← show halves (p.shift m hm).rhombs = (p.shift m hm).triangles from parameter_halves _,shift_rhombs]
  exact (place_halves ..).trans (congrArg _ (parameter_halves p))

theorem AxisFrame.parameter_triangles (f : AxisFrame) (p : GridParameter) :
    (f.parameter p).triangles = f.iso.onTiles p.triangles := by
  have forward (f : AxisFrame) (p : GridParameter) :
      f.iso.onTiles p.triangles ⊆ (f.parameter p).triangles := by
    rintro _ ⟨_,⟨i,k,t,u,s,h,rfl⟩,rfl⟩
    exact ⟨_,_,_,_,_,f.parameter_velocity p ▸ f.transform_resolved h,f.map_tile i k t u s⟩
  apply Subset.antisymm _ (forward f p)
  intro t h
  have back := forward f.inverse (f.parameter p) (mem_image_of_mem _ h)
  rw [f.inverse_parameter] at back
  refine ⟨_,back,?_⟩
  have e (x : Point) : f.iso.map (f.inverse.iso.map x) = x := by
    have h := f.inverse.inverse_lin (coord x)
    simp only [AxisFrame.inverse_inverse] at h
    have e : point (coord x) = x := by cases x; rfl
    simpa [AxisFrame.iso,Similarity.map,AxisFrame.lin,e] using congrArg point h
  cases t; simp [mapTriangle,e]

private theorem first_edge (i : Index) (k : Labels) (t u s : Bool) :
    ∃ j, (edgePair (crossingTile i k t u s)).1 = signedDir u j := by
  unfold edgePair
  have h := congrArg Prod.fst (code_edges i k t u s)
  split at h <;> exact ⟨_,h⟩

private theorem map_edge (g : Similarity) (t : Tile) :
    (edgePair (mapTriangle g.map t)).1 = g.factor * reflect g.mirror (edgePair t).1 := by
  cases h : g.mirror <;> simp [mapTriangle,edgePair,Similarity.map,reflect,h,mul_sub]

private theorem recover_frame (p q : GridParameter) (g : Similarity) (eq : g.onTiles p.triangles = q.triangles) :
    ∃ f : AxisFrame, g.mirror = f.mirror ∧ g.factor = f.factor := by
  obtain ⟨k,u,_,_,hk⟩ := crossing_at_lines p 0 false 0 0
  let t := crossingTile 0 k false u false
  have ht : t ∈ p.triangles := ⟨_,_,_,_,_,hk,rfl⟩
  obtain ⟨j,m,v,w,s,h,et⟩ := (show mapTriangle g.map t ∈ q.triangles from eq ▸ mem_image_of_mem _ ht)
  obtain ⟨a,ea⟩ := first_edge 0 k false u false
  obtain ⟨b,eb⟩ := first_edge j m v w s
  have eg := (map_edge g t).symm.trans ((congrArg (fun r => (edgePair r).1) et).trans eb)
  change (edgePair t).1 = _ at ea
  rw [ea] at eg
  let f : AxisFrame := ⟨b-AxisFrame.sign g.mirror a,g.mirror,u.xor w⟩
  have axis : f.axis a=b := by simp [f,AxisFrame.axis]
  have act := f.lin_dir a
  have e : f.factor * reflect g.mirror (signedDir u a) = signedDir w b := by
    rw [axis] at act
    cases hu : u <;> cases hw : w <;> cases hm : g.mirror <;>
      simp [AxisFrame.lin,f,hu,hw,hm,AxisFrame.sign,signedDir,reflect] at act ⊢ <;>
      first | linear_combination act | linear_combination -act
  have nz : reflect g.mirror (signedDir u a) ≠ 0 := by
    have n := AxisFrame.dir_unit a
    cases g.mirror <;> cases u <;> simp [reflect,signedDir] <;> intro e <;> simp [e] at n
  exact ⟨f,rfl,mul_right_cancel₀ nz (eg.trans e.symm)⟩

private theorem recover_shift (p q : GridParameter) (z : ℂ) (eq : (translation z).onTiles p.triangles = q.triangles) :
    ∃ m : Labels, (∑ j, m j) = 0 ∧ z = evalLabel 0 m := by
  -- An anchor using families 0 and 1 makes its labels already global.
  obtain ⟨k,u,_,_,hk⟩ := crossing_at_lines p 0 false 0 0
  let t := crossingTile 0 k false u false
  have ht : t ∈ p.triangles := ⟨_,_,_,_,_,hk,rfl⟩
  obtain ⟨j,m,v,w,s,h,et⟩ := (show mapTriangle (translation z).map t ∈ q.triangles from eq ▸ mem_image_of_mem _ ht)
  have e := congrArg edgePair et
  have edge (r : Tile) : edgePair (mapTriangle (translation z).map r) = edgePair r := by
    simp [edgePair,mapTriangle,translation,Similarity.map,reflect]
  rw [edge] at e
  obtain ⟨rfl,rfl,rfl,rfl⟩ := crossing_axes_inj e
  refine ⟨m-k,by simp [Finset.sum_sub_distrib,h.1,hk.1],?_⟩
  have a := congrArg (fun r : Tile => coord r.a) et
  simp [t,mapTriangle,translation,Similarity.map,reflect,canonical_tile] at a
  rw [evalLabel_sub]; linear_combination a

/-- The equivalence relation on the raw balanced parameters, expressed
entirely in grid coordinates and signs at integral triple intersections. -/
def EquivalentParameters (p q : GridParameter) : Prop :=
  ∃ (f : AxisFrame) (m : Labels) (hm : ∑ j, m j = 0),
    let r := (f.parameter p).shift m hm
    (∃ w : ℂ, ∀ j, q.offset j = r.offset j + projection w j) ∧ SameWallSides r q

theorem congruent_iff_parameters (p q : GridParameter) :
    Congruent p.rhombs q.rhombs ↔ EquivalentParameters p q := by
  constructor
  · rintro ⟨g,_,eq⟩
    rw [show halves p.rhombs = p.triangles from parameter_halves p,
      show halves q.rhombs = q.triangles from parameter_halves q] at eq
    obtain ⟨f,hm,hf⟩ := recover_frame p q g eq
    have fac : g = (translation g.origin).compose f.iso := by
      cases g; simp_all [translation,Similarity.compose,Similarity.act,AxisFrame.iso,reflect]
    have split : (translation g.origin).onTiles (f.parameter p).triangles = q.triangles := by
      rw [f.parameter_triangles,← Similarity.onTiles_compose,← fac,eq]
    obtain ⟨m,sm,ez⟩ := recover_shift _ _ _ split
    refine ⟨f,m,sm,(rhombs_eq_iff ..).mp ((same_triangles_iff ..).mp ?_)⟩
    rwa [shift_triangles,← ez]
  · rintro ⟨f,m,hm,h⟩
    have e := (same_triangles_iff ..).mpr ((rhombs_eq_iff ..).mpr h)
    refine ⟨(translation (evalLabel 0 m)).compose f.iso,?_,?_⟩
    · simpa [Similarity.compose,translation,AxisFrame.iso,reflect] using f.factor_unit
    · rw [show halves p.rhombs = p.triangles from parameter_halves p,
        show halves q.rhombs = q.triangles from parameter_halves q,Similarity.onTiles_compose,
        ← f.parameter_triangles,← shift_triangles]; exact e

/-- For a regular target the numerical offsets suffice. The arbitrary
regular endpoint selecting its resolution drops out of the criterion. -/
theorem regular_congruent_iff (p q : GridParameter) (reg : Regular q.offset) :
    Congruent p.rhombs q.rhombs ↔ ∃ (f : AxisFrame) (m : Labels) (z : ℂ),
      (∑ j, m j) = 0 ∧ ∀ j, q.offset j = f.offsets p.offset j + m j + projection z j := by
  rw [congruent_iff_parameters]
  constructor
  · rintro ⟨f,m,hm,⟨z,hz⟩,_⟩
    exact ⟨f,m,z,hm,hz⟩
  · rintro ⟨f,m,z,hm,h⟩
    let r := (f.parameter p).shift m hm
    have hz : ∀ j, q.offset j = r.offset j + projection z j := h
    refine ⟨f,m,hm,⟨z,hz⟩,?_⟩
    intro i t a b l h₀ hs n wall
    let target : GridParameter := ⟨q.offset,q.offset,q.balanced,q.balanced,reg⟩
    exact (endpoint_nonintegral target i t a b h₀ hs n ((lineValue_gauge hz ..).trans wall)).elim

end Gardner.Penrose.Inflation
