module
public import Gardner.PenroseMatchingInflation
public import Gardner.PenroseMatchingPeriod

/-! The arrowing of a plane tiling is forced by the unlabelled geometry.
Every tile has a neighbor of the other shape. On that mixed edge a half
turn swaps arrow multiplicity on either tile, and reverses direction
on just the thick tile. -/

@[expose] public section
noncomputable section
namespace Gardner.Penrose.Matching
open Set

def Corner.opposite (c : Corner) := c.next.next

def Tile.halfTurn (t : Tile) : Tile :=
  ⟨t.shape,t.point .ne,-t.heading,by simp [t.unit]⟩

@[simp] theorem halfTurn_point (t : Tile) (c : Corner) :
    t.halfTurn.point c = t.point c.opposite := by
  cases c <;> simp [Tile.halfTurn,Corner.opposite,Corner.next,Tile.point] <;> ring

def prototypePoint (k : Shape) : Corner → ℂ
  | .sw => 0 | .se => 1 | .ne => 1+k.slope | .nw => k.slope

private theorem point_eq (t : Tile) (c : Corner) :
    t.point c = t.origin + t.heading * prototypePoint t.shape c := by
  cases c <;> simp [Tile.point,prototypePoint]; ring

set_option maxHeartbeats 4000000 in
private theorem ordered_corner_test (k l : Shape) (i j b : Corner) (h : i ≠ j)
    (e : prototypePoint k b - prototypePoint k i =
        (prototypePoint k j - prototypePoint k i) * l.slope) :
    k=l ∧ ((i=.sw ∧ j=.se) ∨ (i=.ne ∧ j=.nw)) := by
  have fifth : root^5 = 1 := primitive.pow_eq_one
  have rel : 1+root+root^2+root^3+root^4=0 := by
    simpa [Finset.sum_range_succ] using primitive.geom_sum_eq_zero (by decide : 1 < 5)
  cases k <;> cases l <;> cases i <;> cases j <;> cases b <;>
    first | contradiction | (solve | decide) | (simp only [prototypePoint,Shape.slope] at e; grind only)

/-- A placement of an unlabelled rhomb admits just the two arrow frames
related by a half-turn about the center. -/
theorem same_corners {t r : Tile} (eqn : range t.point = range r.point) :
    r = t ∨ r = t.halfTurn := by
  have atCorner (c : Corner) : ∃ i, t.point i = r.point c := by
    change r.point c ∈ range t.point
    rw [eqn]; exact mem_range_self c
  obtain ⟨i,hi⟩ := atCorner .sw
  obtain ⟨j,hj⟩ := atCorner .se
  obtain ⟨b,hb⟩ := atCorner .nw
  have diff : i ≠ j := by
    rintro rfl
    have := r.point_injective (hi.symm.trans hj)
    contradiction
  have tu : t.heading ≠ 0 := by intro z; have := t.unit; simp [z] at this
  have vec : t.point b - t.point i = (t.point j - t.point i)*r.shape.slope := by
    rw [hb,hi,hj]; simp [Tile.point]
  simp only [point_eq] at vec
  have normalized : prototypePoint t.shape b - prototypePoint t.shape i =
      (prototypePoint t.shape j - prototypePoint t.shape i) * r.shape.slope := by
    apply mul_left_cancel₀ tu
    linear_combination vec
  obtain ⟨k,pos⟩ := ordered_corner_test _ _ _ _ _ diff normalized
  obtain ⟨kt,ot,ut,ht⟩ := t; obtain ⟨kr,or',ur,hr⟩ := r
  rcases pos with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · left
    simp [Tile.point] at hi hj
    change kt = kr at k
    cases k; cases hi
    have ee : ut = ur := add_left_cancel hj
    subst ur; rfl
  · right
    simp [Tile.point] at hi hj
    change kt = kr at k
    cases k
    have ee : ur = -ut := by linear_combination hi - hj
    subst ur; subst or'; rfl

private theorem edge_provided {T} (v : IsTiling T) (s : Sector) (hs : s.1 ∈ T) :
    ∃ r : Sector, r.1 ∈ T ∧ Pasted s r := by
  obtain ⟨rest,h⟩ := v.fans s.1 hs s.2.next
  have positive (k : Shape) (c : Corner) : 10 - k.angle c ≠ 0 := by cases k <;> cases c <;> decide
  generalize hw : 10 - s.1.shape.angle s.2.next = w at h
  cases h with
  | close => exact False.elim (positive _ _ hw)
  | add hr adj _ => exact ⟨_,hr,by simpa using adj.pasted⟩

/-- The fan form of the matching rules is equivalent to a geometric
covering with disjoint interiors and a correctly arrowed mate across
every full edge. In particular, vertex-star and supertile data need
not be supplied to apply the aperiodicity theorem. -/
theorem isTiling_iff_pasted_edges (T : Set Tile) : IsTiling T ↔
    (∀ z : ℂ, ∃ t ∈ T, z ∈ t.region) ∧
    (∀ s ∈ T, ∀ t ∈ T, s ≠ t → Disjoint (interior s.region) (interior t.region)) ∧
    (∀ s : Sector, s.1 ∈ T → ∃ r : Sector, r.1 ∈ T ∧ Pasted s r) := by
  constructor
  · intro v; exact ⟨v.cover,v.separate,edge_provided v⟩
  · rintro ⟨cover,sep,mates⟩
    refine ⟨cover,sep,?_,fun t ht c => fan_of_edge_mates sep mates (t,c) ht⟩
    intro s _ r u hr hu a b
    exact same_edge_sector sep hr hu (a.2.1.symm.trans b.2.1) (a.1.symm.trans b.1)

private theorem geometric_pasting {T} (v : IsTiling T) {s r : Sector} (hs : s.1 ∈ T) (hr : r.1 ∈ T)
    (a : s.1.point s.2 = r.1.point r.2.next) (b : s.1.point s.2.next = r.1.point r.2) :
    Pasted s r := by
  obtain ⟨u,hu,h⟩ := edge_provided v s hs
  have e := same_edge_sector v.separate hu hr (h.2.1.symm.trans b) (h.1.symm.trans a)
  exact e ▸ h

private theorem mixed_neighbor {T} (v : IsTiling T) {t : Tile} (ht : t ∈ T) :
     ∃ i, ∃ r : Sector, r.1 ∈ T ∧ r.1.shape ≠ t.shape ∧ Pasted (t,i) r := by
  let x : Half T := ⟨(t,false),ht⟩
  have useSide (a : Arrow) (different : (mate v a x).kind ≠ x.kind) :
      ∃ i, ∃ r : Sector, r.1 ∈ T ∧ r.1.shape ≠ t.shape ∧ Pasted (t,i) r :=
    ⟨_, _, (mate v a x).property, different, mate_pasted v a x⟩
  cases h : x.kind with
  | thin => exact useSide .single (by rw [thin_single_thick v x h,h]; decide)
  | thick =>
    cases ha : (mate v .single x).kind with
    | thin => exact useSide .single (by rw [ha,h]; decide)
    | thick =>
      apply useSide .double
      intro eq
      have e := (thick_one_thin v x h).mpr (eq.trans h)
      simp [ha] at e

private def orientedTile (t : Tile) (flip : Bool) := if flip then t.halfTurn else t
private def orientedCorner (i : Corner) (flip : Bool) := if flip then i.opposite else i

private theorem oriented_point (t : Tile) (i : Corner) (flip : Bool) :
    (orientedTile t flip).point (orientedCorner i flip) = t.point i := by
  cases flip <;> cases i <;> simp [orientedTile,orientedCorner,Corner.opposite,Corner.next]

private theorem oriented_end (t : Tile) (i : Corner) (flip : Bool) :
    (orientedTile t flip).point (orientedCorner i flip).next = t.point i.next := by
  cases flip <;> cases i <;> simp [orientedTile,orientedCorner,Corner.opposite,Corner.next]

private theorem rigid_marks : ∀ (k l : Shape) (i j : Corner) (f g : Bool),
    k ≠ l → k.mark i = -l.mark j →
    k.mark (orientedCorner i f) = -l.mark (orientedCorner j g) → f = false := by
  intro k l i j; cases k <;> cases l <;> cases i <;> cases j <;> decide

private theorem rigid_pair {T} (v : IsTiling T) {s r : Sector} (different : s.1.shape ≠ r.1.shape)
    (h : Pasted s r) {f g : Bool} (hf : orientedTile s.1 f ∈ T) (hg : orientedTile r.1 g ∈ T) :
    s.1 ∈ T := by
  let s' : Sector := (orientedTile s.1 f, orientedCorner s.2 f)
  let r' : Sector := (orientedTile r.1 g, orientedCorner r.2 g)
  have h' : Pasted s' r' := geometric_pasting v hf hg
    (by simpa [s',r',oriented_point,oriented_end] using h.1)
    (by simpa [s',r',oriented_point,oriented_end] using h.2.1)
  have shape (t : Tile) (u : Bool) : (orientedTile t u).shape = t.shape := by cases u <;> rfl
  have m := h'.2.2
  simp only [s',r',shape] at m
  obtain rfl := rigid_marks _ _ _ _ _ _ different h.2.2 m
  exact hf

/-- Two valid arrowings of the same unlabelled tiling must coincide. Even
one-sided inclusion of their sets of unlabelled rhombs forces inclusion
of the corresponding decorated tiles. -/
theorem arrows_forced {T U} (v : IsTiling T) (w : IsTiling U)
    (same : ∀ t ∈ T, ∃ r ∈ U, range t.point = range r.point) : T ⊆ U := by
  have placed (t : Tile) (ht : t ∈ T) : ∃ f, orientedTile t f ∈ U := by
    obtain ⟨r,hr,eq⟩ := same t ht
    rcases same_corners eq with rfl|rfl
    · exact ⟨false,hr⟩
    · exact ⟨true,hr⟩
  intro t ht
  obtain ⟨i,r,hr,mixed,h⟩ := mixed_neighbor v ht
  obtain ⟨f,hf⟩ := placed t ht
  obtain ⟨g,hg⟩ := placed _ hr
  exact rigid_pair w (s:=(t,i)) (r:=r) mixed.symm h hf hg

/-- Even after erasing every arrow, the underlying geometric tiling has
no translation period. A tile is observed solely by its unordered set
of four points. -/
theorem unlabelled_aperiodic {T} (v : IsTiling T) (x : ℂ)
    (period : ∀ t ∈ T, ∃ r ∈ T, (· + x) '' range t.point = range r.point) : x = 0 := by
  apply arrows_aperiodic v
  have placed (t : Tile) (ht : t ∈ T) : ∃ f, orientedTile (t.translated x) f ∈ T := by
    obtain ⟨r,hr,eq⟩ := period t ht
    have e : range (t.translated x).point = range r.point := by
      rw [← eq,← Set.range_comp]
      congr 1; funext c; exact translated_point ..
    rcases same_corners e with h|h
    · exact ⟨false,h ▸ hr⟩
    · exact ⟨true,by change (t.translated x).halfTurn ∈ T; rwa [← h]⟩
  intro t ht
  obtain ⟨i,⟨r,j⟩,hr,mixed,h⟩ := mixed_neighbor v ht
  obtain ⟨f,hf⟩ := placed t ht
  obtain ⟨g,hg⟩ := placed r hr
  apply rigid_pair v (s := (t.translated x,i)) (r := (r.translated x,j)) mixed.symm _ hf hg
  exact ⟨by simpa using congrArg (· + x) h.1,by simpa using congrArg (· + x) h.2.1,h.2.2⟩

end Gardner.Penrose.Matching
