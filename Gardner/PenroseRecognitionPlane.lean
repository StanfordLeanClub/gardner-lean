module
public import Gardner.PenroseRecognitionPrototype
public import Gardner.PenroseMatchingCoverage
public import Gardner.PenroseMatchingPaired
public import Gardner.PenroseBridgeArea

/-! Assemble the Robinson substitution plane into globally arrow-matched
unit P3 rhombs. The normalization divides coordinates by the original
equal-side length. -/
@[expose] public section
noncomputable section
namespace Gardner.Penrose.Matching
open Gardner.Robinson Gardner.Robinson.Plane Gardner.Robinson.Plane.Marking Set
open scoped Pointwise

theorem asHalf_partner (r : Tile) (h : Bool) :
    partner (asHalf r h) = asHalf r (!h) := by
  obtain ⟨k,z,u,hu⟩ := r
  cases k <;> cases h <;>
    simp [partner,asHalf,Half.triangle,Half.kind,Half.a,Half.b,Half.c,apex,
      Tile.point,Bridge.point,Prod.ext_iff] <;> constructor <;> ring

/-- A marked rhomb belongs when at least one of its ordered halves belongs. -/
def assembled (U : Set Robinson.Tile) : Set Tile := {r | ∃ h, asHalf r h ∈ U}

theorem assembled_halves {U} (shape : ∀ t ∈ U, HasShape t 1)
    (pairs : ∀ t ∈ U, partner t ∈ U) : Set.range (Half.triangle (T := assembled U)) = U := by
  ext t
  constructor
  · rintro ⟨⟨⟨r,i⟩,⟨j,h⟩⟩,rfl⟩
    change asHalf r i ∈ U
    by_cases e : i=j
    · exact e ▸ h
    · have hh := pairs _ h
      rw [asHalf_partner] at hh
      have e' : i = !j := by cases i <;> cases j <;> simp_all
      exact e' ▸ hh
  · intro h
    obtain ⟨r,i,eq⟩ := exists_half_of_shape (shape t h)
    exact ⟨⟨(r,i),i,eq ▸ h⟩,eq⟩

/-- Plane coverage, nonoverlap and the signed arrow and diagonal matches
of a unit Robinson triangle population imply the full P3 rhomb fan rules. -/
theorem assembled_valid {U} (shape : ∀ t ∈ U, HasShape t 1)
    (pairs : ∀ t ∈ U, partner t ∈ U) (edges : OpposingEdges U)
    (cover : ∀ z, ∃ t ∈ U, z ∈ carrier t)
    (sep : ∀ t ∈ U, ∀ u ∈ U, t ≠ u → Disjoint (interior (carrier t)) (interior (carrier u))) :
    IsTiling (assembled U) := by
  have halves := assembled_halves shape pairs
  have disjoint (s : Tile) (hs : s ∈ assembled U) (r : Tile) (hr : r ∈ assembled U) (ne : s≠r) :
      Disjoint (interior s.region) (interior r.region) := by
    let parts (s : Tile) := [asHalf s false,asHalf s true]
    have cover s z (h : z ∈ Tile.region s) : ∃ u ∈ parts s, z ∈ carrier u := by
      rw [region_halves] at h
      exact h.elim (fun h => ⟨_,by simp [parts],h⟩) (fun h => ⟨_,by simp [parts],h⟩)
    apply disjoint_covers (parts s) (parts r) (cover _) (cover _)
    have pick t u (h : u ∈ parts t) : ∃ i, u = asHalf t i := by
      simp [parts] at h; exact h.elim (fun e => ⟨false,e⟩) (fun e => ⟨true,e⟩)
    intro t ht u hu
    obtain ⟨i,rfl⟩ := pick _ _ ht
    obtain ⟨j,rfl⟩ := pick _ _ hu
    apply sep
    · rw [← halves]; exact ⟨⟨(s,i),hs⟩,rfl⟩
    · rw [← halves]; exact ⟨⟨(r,j),hr⟩,rfl⟩
    · exact fun e => ne (asHalf_injective e).1
  refine ⟨?_,disjoint,?_,?_⟩
  · intro z
    obtain ⟨t,ht,hz⟩ := cover z
    obtain ⟨r,i,eq⟩ := exists_half_of_shape (shape t ht)
    exact ⟨r,⟨i,eq ▸ ht⟩,half_subset_region r i (eq ▸ hz)⟩
  · intro s _ r u hr hu a b
    exact same_edge_sector disjoint hr hu (a.2.1.symm.trans b.2.1) (a.1.symm.trans b.1)
  · intro t ht c
    exact fan_of_edge_mates disjoint (edge_mates_of_opposition (show OpposingEdges (Set.range (Half.triangle (T := assembled U))) by rwa [halves])) (t,c) ht

/-- Scale the explicit substitution plane to unit equal-side length. -/
def unitScale : ℝ := (Real.sqrt unitSq)⁻¹

private theorem us_pos : 0 < unitScale := by
  have H := tile_shape (t := supertile 0) (show InTiling _ from ⟨0,by simp [patch,iterations]⟩)
  exact inv_pos.mpr (Real.sqrt_pos.mpr H.1)

private theorem us_sq : unitScale^2*unitSq=1 := by
  have H := tile_shape (t := supertile 0) (show InTiling _ from ⟨0,by simp [patch,iterations]⟩)
  rw [unitScale,inv_pow,Real.sq_sqrt H.1.le,inv_mul_cancel₀ H.1.ne']

def scaledPoint (p : Point) : Point := (unitScale*p.1,unitScale*p.2)
def scaled (t : Robinson.Tile) : Robinson.Tile :=
  ⟨⟨scaledPoint t.a,scaledPoint t.b,scaledPoint t.c⟩,t.kind⟩

private def scaledEdge (e : Edge) : Edge := ⟨e.mark,scaledPoint e.src,scaledPoint e.dst⟩

private theorem sp_inj : Function.Injective scaledPoint := by
  intro p q h
  exact Prod.ext (mul_left_cancel₀ us_pos.ne' (congrArg Prod.fst h))
    (mul_left_cancel₀ us_pos.ne' (congrArg Prod.snd h))

private theorem se_inj : Function.Injective scaledEdge := by
  rintro ⟨m,p,q⟩ ⟨n,a,b⟩ h; simpa [scaledEdge,sp_inj.eq_iff] using h

private theorem scaled_len (p q : Point) :
    distanceSq (scaledPoint p) (scaledPoint q) = unitScale^2*distanceSq p q := by
  unfold distanceSq scaledPoint; ring

private theorem scaled_shape {t : Robinson.Tile} (h : InTiling t) : HasShape (scaled t) 1 := by
  obtain ⟨_,ab,ac,bc⟩ := tile_shape h
  refine ⟨zero_lt_one,?_,?_,?_⟩
  · exact (scaled_len _ _).trans (ab ▸ us_sq)
  · exact (scaled_len _ _).trans (ac ▸ us_sq)
  · change distanceSq (scaledPoint t.b) (scaledPoint t.c) = _
    rw [scaled_len,bc]
    cases k : t.kind <;> simp [k,scaled] <;> nlinarith only [us_sq, congrArg (· * (1+ratio)^2) us_sq,
      congrArg (· * ratio^2) us_sq]

private theorem scaled_partner (t : Robinson.Tile) : scaled (partner t) = partner (scaled t) := by
  unfold scaled partner
  simp [scaledPoint,mul_sub,mul_add]

private theorem scaled_boundary (t : Robinson.Tile) (w : Edge → ℤ) :
    boundary (scaled t) w = boundary t (w ∘ scaledEdge) := by
  have det : determinant (scaled t) = unitScale^2 * determinant t := by
    simp [determinant,scaled,side,scaledPoint]; ring
  have pos := sq_pos_of_pos us_pos
  have sg : sign (determinant (scaled t)) = sign (determinant t) := by
    rw [det]
    rcases lt_trichotomy 0 (determinant t) with h|h|h
    · simp [sign,h,mul_pos pos h]
    · simp [← h,sign]
    · simp [sign,h,h.not_gt,mul_neg_of_pos_of_neg pos h,(mul_neg_of_pos_of_neg pos h).not_gt]
  unfold boundary
  rw [sg]
  cases k : t.kind <;> simp [sides,scaled,k,scaledEdge]

def unitTriangles := scaled '' {t | InTiling t}

/-- The arrowed unit rhombs obtained by gluing the Robinson plane. -/
def substitutionRhombs := assembled unitTriangles

private theorem plane_opposing : OpposingEdges unitTriangles := by
  rintro _ ⟨t,ht,rfl⟩ e inc
  let w := probe e ∘ scaledEdge
  rw [scaled_boundary] at inc
  change boundary t w ≠ 0 at inc
  have member : ∃ f, (f=(sides t).1 ∨ f=(sides t).2.1 ∨ f=(sides t).2.2) ∧ scaledEdge f=e := by
    by_contra! none
    have h₁ := none _ (Or.inl rfl)
    have h₂ := none _ (Or.inr (Or.inl rfl))
    have h₃ := none _ (Or.inr (Or.inr rfl))
    cases hk : t.kind <;> simp [w,boundary,probe,sides,hk] at h₁ h₂ h₃ inc <;> simp [h₁,h₂,h₃] at inc
  obtain ⟨f,mem,rfl⟩ := member
  obtain ⟨u,hu,_,opp⟩ := edge_mate ht f mem
  refine ⟨scaled u,⟨u,hu,rfl⟩,?_⟩
  have eqn : probe (scaledEdge f) ∘ scaledEdge = probe f := by
    funext g; simp [probe,se_inj.eq_iff]
  rwa [scaled_boundary,scaled_boundary,eqn]

private theorem coord_scale (p : Point) : Bridge.coord (scaledPoint p) = unitScale • Bridge.coord p := by
  apply Complex.ext <;> simp [scaledPoint,Bridge.coord]

private theorem complex_scale (t : Robinson.Tile) :
    carrier (scaled t) = (fun z : ℂ => ((unitScale⁻¹ : ℝ) : ℂ)*z) ⁻¹' (carrier t) := by
  have corners : Bridge.cornersOf (scaled t) = unitScale • Bridge.cornersOf t := by
    simp [Bridge.cornersOf,scaled,coord_scale,Set.smul_set_insert,Set.smul_set_singleton]
  rw [carrier,corners,convexHull_smul]
  ext z
  change (∃ w ∈ carrier t, (unitScale : ℂ)*w=z) ↔ ((unitScale⁻¹ : ℝ) : ℂ)*z ∈ carrier t
  have nz : (unitScale : ℂ) ≠ 0 := by exact_mod_cast us_pos.ne'
  push_cast
  constructor
  · rintro ⟨w,hw,rfl⟩; simpa [← mul_assoc,nz] using hw
  · exact fun h => ⟨_,h,by simp [nz]⟩

/-- The explicit nested Robinson subdivision really gives a plane of
P3 rhombs satisfying the single- and double-arrow matching rules. -/
theorem substitution_rhombs_valid : IsTiling substitutionRhombs := by
  apply assembled_valid
  · rintro _ ⟨t,ht,rfl⟩; exact scaled_shape ht
  · rintro _ ⟨t,ht,rfl⟩; exact ⟨_,(rhomb_partner ht).1,scaled_partner _⟩
  · exact plane_opposing
  · intro z
    let p := ((unitScale⁻¹ : ℝ) : ℂ)*z
    obtain ⟨t,ht,hx⟩ := plane_covered (Bridge.point p)
    exact ⟨_,⟨t,ht,rfl⟩,(complex_scale t).symm ▸ (Bridge.hull_iff_contains (tile_shape ht) p).mpr hx⟩
  · rintro _ ⟨t,ht,rfl⟩ _ ⟨u,hu,rfl⟩ ne
    have sep : Disjoint (interior (carrier t)) (interior (carrier u)) := by
      apply Set.disjoint_left.mpr
      exact fun z hz h => interiors_disjoint ht hu (fun eqn => ne (congrArg scaled eqn)) (Bridge.point z)
        ⟨(Bridge.interior_iff_inside (tile_shape ht) z).mp hz,(Bridge.interior_iff_inside (tile_shape hu) z).mp h⟩
    let k := ((unitScale⁻¹ : ℝ) : ℂ)
    have hn : k ≠ 0 := by dsimp [k]; exact_mod_cast (inv_ne_zero us_pos.ne')
    have op : IsOpenMap (fun z : ℂ => k*z) := isOpenMap_smul₀ hn
    have co : Continuous (fun z : ℂ => k*z) := continuous_const.mul continuous_id
    rw [complex_scale,complex_scale]
    change Disjoint (interior ((fun z : ℂ => k*z) ⁻¹' carrier t)) (interior ((fun z : ℂ => k*z) ⁻¹' carrier u))
    rw [← op.preimage_interior_eq_interior_preimage co, ← op.preimage_interior_eq_interior_preimage co]
    exact sep.preimage _

end Gardner.Penrose.Matching
