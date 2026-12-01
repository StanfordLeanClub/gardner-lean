module
public import Gardner.PenroseMatchingParents
public import Gardner.PenroseMatchingFans
public import Gardner.PenroseMatchingBoundary

/-! Placing the parent rhombs at unit scale. A full rhomb is specified by
either ordered half: the base endpoints determine both its marked orientation
and its position. -/

@[expose] public section
noncomputable section
namespace Gardner.Penrose.Matching
open Gardner.Robinson

def asHalf (t : Tile) (h : Bool) : Robinson.Tile :=
  let s : Half Set.univ := ⟨(t,h), Set.mem_univ _⟩
  s.triangle

/-- Express the parent heading relative to the thin child's heading.
The exponent counts counterclockwise turns through 36 degrees. -/
def headingTurn (hand thin : Bool) : ℕ :=
  if hand then 3 else if thin then 7 else 1

def parentAt {T} (s : Half T) (thin : Bool) : Tile :=
  let h := s.val.1.heading * turn^(headingTurn s.val.2 thin)
  let z := if thin then shrink*s.a-h else shrink*(s.far+stretch*(s.a-s.far))
  ⟨if thin then .thin else .thick, z, h, by
    simp [h,turn,norm_pow,s.val.1.unit,primitive.norm'_eq_one (by decide)]⟩

def parentTile {T} (v : IsTiling T) (s : Half T) := parentAt s (decide ((mate v .double s).kind = .thin))

def parents {T} (v : IsTiling T) : Set Tile :=
  {t | ∃ s : Half T, s.kind = .thin ∧ parentTile v s = t}

theorem asHalf_parent {T} (v : IsTiling T) (s : Half T) (hs : s.kind = .thin) :
    asHalf (parentTile v s) s.val.2 = normalizeTriangle (parentTriangle v s) := by
  obtain ⟨⟨⟨k,z,u,unit⟩,h⟩,ht⟩ := s
  change k = .thin at hs; subst k
  have rel : 1+root+root^2+root^3+root^4 = 0 := by
    simpa [Finset.sum_range_succ] using primitive.geom_sum_eq_zero (by decide : 1 < 5)
  have fifth : root^5 = 1 := primitive.pow_eq_one
  have sc := shrink_mul_stretch
  unfold stretch at sc
  unfold asHalf parentTile parentTriangle
  generalize (mate v .double _).kind = n
  cases n <;> cases h <;>
    simp [parentAt,Half.triangle,Half.a,Half.b,Half.c,Half.far,apex,Half.kind,Tile.point,Shape.slope,
      headingTurn,turn,stretch,normalizeTriangle,normalize] <;>
    repeat' first | apply And.intro | apply congrArg Bridge.point
  all_goals grind only

theorem asHalf_of (T : Set Tile) (s : Half T) : asHalf s.val.1 s.val.2 = s.triangle := rfl

private theorem bridge_point_inj : Function.Injective Bridge.point :=
  fun _ _ h => congrArg Bridge.coord h

theorem tile_eq_of_half_base (t u : Tile) (i j : Bool)
    (k : (asHalf t i).kind = (asHalf u j).kind)
    (b : (asHalf t i).b = (asHalf u j).b) (c : (asHalf t i).c = (asHalf u j).c) : t = u := by
  obtain ⟨k₁,z,u,hu⟩ := t
  rename_i tile
  obtain ⟨k₂,w,v,hv⟩ := tile
  have rel : 1+root+root^2+root^3+root^4 = 0 := by
    simpa [Finset.sum_range_succ] using primitive.geom_sum_eq_zero (by decide : 1 < 5)
  have fifth : root^5 = 1 := primitive.pow_eq_one
  cases k₁ <;> cases k₂ <;>
    simp [asHalf,Half.triangle,Half.b,Half.c,Half.kind,Tile.point,Shape.slope] at k b c ⊢
  all_goals have b := bridge_point_inj b; have c := bridge_point_inj c; grind only

theorem asHalf_injective {t u : Tile} {i j : Bool} (e : asHalf t i = asHalf u j) :
    t = u ∧ i = j := by
  have eqn := tile_eq_of_half_base t u i j (congrArg Robinson.Tile.kind e)
    (congrArg (fun x : Robinson.Tile => x.b) e) (congrArg (fun x : Robinson.Tile => x.c) e)
  subst u
  refine ⟨rfl,?_⟩
  have ha := t.point_injective (bridge_point_inj (congrArg (fun x : Robinson.Tile => x.a) e))
  change apex t.shape i = apex t.shape j at ha
  cases ht : t.shape <;> cases i <;> cases j <;> first | rfl | simp [ht,apex] at ha

theorem Half.triangle_injective {T} : Function.Injective (Half.triangle (T := T)) := by
  intro s r h
  have eqn := asHalf_injective ((asHalf_of T s).trans (h.trans (asHalf_of T r).symm))
  exact Subtype.ext (Prod.ext eqn.1 eqn.2)

def coarse {T} (v : IsTiling T) : Set Robinson.Tile :=
  {p | ∃ s : Half T, s.kind = .thin ∧ parentTriangle v s = p}

theorem children_members {T} (v : IsTiling T) (s : Half T) (hs : s.kind = .thin)
    (t : Robinson.Tile) :
    t ∈ children (parentTriangle v s) ↔ ∃ x : Half T, InParent v s x ∧ x.triangle = t := by
  rw [children_parentTriangle v s hs]
  cases e : (mate v .double s).kind <;> simp [e,InParent,hs,or_and_right,exists_or,eq_comm]; tauto

theorem coarse_balanced {T} (v : IsTiling T)
    (bal : Robinson.Plane.Marking.Balanced (Set.range (Half.triangle (T:=T)))) :
    Robinson.Plane.Marking.Balanced (coarse v) := by
  apply Robinson.Plane.Marking.balanced_parents bal
  · intro t
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨s,h,_⟩ := unique_parent v x
      exact ⟨_,⟨s,h.1,rfl⟩,(children_members _ _ h.1 _).mpr ⟨x,h,rfl⟩⟩
    · rintro ⟨_,⟨s,hs,rfl⟩,h⟩
      obtain ⟨x,_,hx⟩ := (children_members _ _ hs _).mp h
      exact ⟨_,hx⟩
  · rintro _ ⟨s,hs,rfl⟩ _ ⟨r,hr,rfl⟩ _ ht₁ ht₂
    obtain ⟨x,gx,rfl⟩ := (children_members _ _ hs _).mp ht₁
    obtain ⟨y,gy,eq⟩ := (children_members _ _ hr _).mp ht₂
    obtain rfl := Half.triangle_injective eq
    exact congrArg _ ((unique_parent _ _).unique gx gy)
  · rintro _ ⟨s,hs,rfl⟩
    rw [children_parentTriangle _ _ hs]
    have single := thin_single_thick v s hs
    have diff : s.triangle ≠ (mate v .single s).triangle := by
      intro h; rw [← Half.triangle_injective h,hs] at single; contradiction
    cases dbl : (mate v .double s).kind
    · simpa using diff
    · have diff₂ : (mate v .double s).triangle ≠ s.triangle := by
        intro h; rw [Half.triangle_injective h,hs] at dbl; contradiction
      have diff₃ : (mate v .double s).triangle ≠ (mate v .single s).triangle := by
        intro h
        have ha := congrArg Half.a (Half.triangle_injective h)
        rw [(double_geometry hs dbl (mate_pasted v .double s)).1,
          (single_geometry hs single (mate_pasted v .single s)).1] at ha
        have := s.val.1.point_injective ha
        change apex s.kind s.val.2 = (if s.kind = .thin then .nw else .ne) at this
        rw [hs] at this
        cases h : s.val.2 <;> simp [h,apex] at this
      simp [diff₃,diff₂,Ne.symm diff]

end Gardner.Penrose.Matching
