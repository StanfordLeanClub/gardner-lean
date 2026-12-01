module
public import Gardner.PenroseMatching

/-! # Composing the half-rhombs

Cut a thin tile along its short diagonal and a thick tile along its long
diagonal. The two outer sides of each half carry one single and one double
arrow. Following these edges and cutting the thick-to-thick double contacts
gives the parent groups in de Bruijn, *Updown generation of Penrose tilings*,
figure 4. -/

@[expose] public section
namespace Gardner.Penrose.Matching
noncomputable section

inductive Arrow | single | double deriving DecidableEq

/-- Each half has its apex at one of the two corners off the cutting diagonal. -/
def apex : Shape → Bool → Corner
  | .thin, false => .sw  | .thin, true => .ne
  | .thick, false => .se | .thick, true => .nw

def edge : Shape → Bool → Arrow → Corner
  | .thin, false, .single => .nw | .thin, false, .double => .sw
  | .thin, true, .single => .ne  | .thin, true, .double => .se
  | .thick, false, .single => .se | .thick, false, .double => .sw
  | .thick, true, .single => .ne | .thick, true, .double => .nw

def handAt : Shape → Corner → Bool
  | .thin, .sw | .thin, .nw | .thick, .sw | .thick, .se => false
  | _, _ => true

private theorem side_eq {k l : Shape} {i j : Corner} {h : Bool} {a : Arrow}
    (hi : edge k h a = i) (e : k.mark i = - l.mark j) :
    edge l (handAt l j) a = j := by
  subst i
  cases k <;> cases l <;> cases j <;> cases h <;> cases a <;>
    first | rfl | contradiction

abbrev Half (T : Set Tile) := {s : Tile × Bool // s.1 ∈ T}

def Half.kind {T} (s : Half T) := s.val.1.shape

def Half.side {T} (s : Half T) (a : Arrow) : Sector :=
  (s.val.1, edge s.kind s.val.2 a)

theorem mate_exists {T} (v : IsTiling T) (s : Half T) (a : Arrow) :
    ∃ r : Half T, Pasted (s.side a) (r.side a) := by
  let side := s.side a
  obtain ⟨rest,h⟩ := v.fans side.1 s.property side.2.next
  have pos (k : Shape) (c : Corner) : 0 < 10 - k.angle c := by cases k <;> cases c <;> decide
  generalize hw : 10 - side.1.shape.angle side.2.next = w at h
  cases h with
  | close => exact False.elim ((Nat.ne_of_gt (pos _ _)) hw)
  | @add _ r _ _ hr adj _ =>
    have hP := adj.pasted
    simp only [Corner.prev_next] at hP
    change Pasted (s.side a) r at hP
    refine ⟨⟨(r.1, handAt r.1.shape r.2), hr⟩, ?_⟩
    have eq := side_eq (k := s.kind) rfl hP.2.2
    simpa [Half.side,Half.kind,eq] using hP

def mate {T} (v : IsTiling T) (a : Arrow) (s : Half T) : Half T :=
  (mate_exists v s a).choose

theorem mate_pasted {T} (v : IsTiling T) (a : Arrow) (s : Half T) :
    Pasted (s.side a) ((mate v a s).side a) := (mate_exists v s a).choose_spec

private theorem hand_edge (k : Shape) (h : Bool) (a : Arrow) :
    handAt k (edge k h a) = h := by cases k <;> cases h <;> cases a <;> rfl

theorem mate_unique {T} (v : IsTiling T) {a : Arrow} {s r : Half T}
    (h : Pasted (s.side a) (r.side a)) : mate v a s = r := by
  let q := mate v a s
  have eq := v.edge_unique _ s.property _ _ q.property r.property (mate_pasted v a s) h
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg (fun p : Sector => p.1) eq
  · simpa [Half.side,Half.kind, hand_edge] using congrArg (fun e : Sector => handAt e.1.shape e.2) eq

theorem mate_involutive {T} (v : IsTiling T) (a : Arrow) (s : Half T) :
    mate v a (mate v a s) = s := mate_unique v (mate_pasted v a s).symm

private theorem neighbor_kind {T} (v : IsTiling T) {s : Half T} {a : Arrow}
    {u : Tile} {j : Corner} (hu : u ∈ T) (h : Pasted (s.side a) (u,j)) :
    (mate v a s).kind = u.shape := by
  exact congrArg (fun r : Sector => r.1.shape)
    (v.edge_unique _ s.property _ _ (mate v a s).property hu (mate_pasted v a s) h)

theorem thin_single_thick {T} (v : IsTiling T) (s : Half T) (hs : s.kind = .thin) :
    (mate v .single s).kind = .thick := by
  obtain ⟨u,hu,r,hr,uk,rk,adj₁,_,adj₃⟩ := thin_single_arrow_fan _ hs _ v s.property
  cases h : s.val.2
  · apply Eq.trans (neighbor_kind v (j := .ne) hr ?_) rk
    simpa [Half.side,hs,h,edge,Corner.prev] using adj₃.pasted.symm
  · apply Eq.trans (neighbor_kind v (j := .se) hu ?_) uk
    simpa [Half.side,hs,h,edge,Corner.prev] using adj₁.pasted

theorem thick_one_thin {T} (v : IsTiling T) (s : Half T) (hs : s.kind = .thick) :
    ((mate v .single s).kind = .thin ↔ (mate v .double s).kind = .thick) := by
  cases h : s.val.2
  · obtain ⟨u,hu,r,hr,i,j,au,ar,eq⟩ :=
      thick_apex_neighbors v s.property hs .se (Or.inl rfl)
    have eu : (mate v .double s).kind = u.shape := neighbor_kind v hu (by
      simpa [Half.side,hs,h,edge,Corner.prev] using au.pasted)
    have er : (mate v .single s).kind = r.shape := neighbor_kind v hr (by
      simpa [Half.side,hs,h,edge] using ar.pasted.symm)
    rw [eu, er]
    revert eq; generalize u.shape = k; generalize r.shape = l; cases k <;> cases l <;> decide
  · obtain ⟨u,hu,r,hr,i,j,au,ar,eq⟩ :=
      thick_apex_neighbors v s.property hs .nw (Or.inr rfl)
    have eu : (mate v .single s).kind = u.shape := neighbor_kind v hu (by
      simpa [Half.side,hs,h,edge,Corner.prev] using au.pasted)
    have er : (mate v .double s).kind = r.shape := neighbor_kind v hr (by
      simpa [Half.side,hs,h,edge] using ar.pasted.symm)
    rwa [eu,er]

/-- A parent half contains its thin child, its single-arrow neighbor,
and its double-arrow neighbor precisely when the latter is thick. -/
def InParent {T} (v : IsTiling T) (seed x : Half T) : Prop :=
  seed.kind = .thin ∧ (x = seed ∨ x = mate v .single seed ∨
    (x = mate v .double seed ∧ x.kind = .thick))

/-- The partition into groups of two or three is forced by the arrows.
Each group's unique thin child indexes the group. -/
theorem unique_parent {T} (v : IsTiling T) (x : Half T) : ∃! seed, InParent v seed x := by
  have flip {a : Arrow} {y : Half T} (e : x = mate v a y) : y = mate v a x := by
    rw [e,mate_involutive]
  cases hx : x.kind with
  | thin =>
    refine ⟨x, ⟨hx,Or.inl rfl⟩, ?_⟩
    rintro y ⟨hy,e|e|⟨_,h⟩⟩
    · exact e.symm
    · have := thin_single_thick v y hy
      rw [← e,hx] at this
      contradiction
    · simp [hx] at h
  | thick =>
    have alt := thick_one_thin v x hx
    cases h : (mate v .single x).kind with
    | thin =>
      refine ⟨mate v .single x, ⟨h, Or.inr (Or.inl (mate_involutive v _ _).symm)⟩, ?_⟩
      rintro y ⟨hy,e|e|⟨e,_⟩⟩
      · simp [← e,hx] at hy
      · exact flip e
      · rw [flip e, alt.mp h] at hy
        contradiction
    | thick =>
      have d : (mate v .double x).kind = .thin := by
        cases hd : (mate v .double x).kind
        · rfl
        · have := alt.mpr hd
          simp [h] at this
      refine ⟨mate v .double x, ⟨d, Or.inr (Or.inr ⟨(mate_involutive v _ _).symm,hx⟩)⟩, ?_⟩
      rintro y ⟨hy,e|e|⟨e,_⟩⟩
      · simp [← e,hx] at hy
      · simp [flip e,h] at hy
      · exact flip e

end
end Gardner.Penrose.Matching
