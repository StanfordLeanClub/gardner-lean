module

public import Std

/-!
# The Tuckerman traverse

A triangular paper leaf has two distinguishable sides. A pat is a hinged
stack of leaves; its binary tree records the two stacks at its first opening.
The six pats are listed clockwise from a marked hinge. The pinch move below
is Scott Sherman's pat substitution in *Flex Theory* (G4G10), pp. 7–8.

The classic straight strip of eighteen leaves is first rolled into nine
doublets, then folded like the nine-leaf trihexaflexagon (Berkove and Dumont,
*It's Okay to Be Square If You're a Flexagon*, Fig. 4). We number leaves in
pat order and choose as positive the side uppermost in the initial stack.
The flex dynamics use only hinges, stack order and orientation. Gardner's
December 1956 *Scientific American* article describes the twelve-flex traverse.
-/

@[expose] public section

namespace Gardner.Hexaflexagon

inductive Pat where
  | leaf (side : Int)
  | fold (top bottom : Pat)
  deriving DecidableEq, Repr

def Pat.flip : Pat → Pat
  | .leaf i => .leaf (-i)
  | .fold a b => .fold b.flip a.flip

@[simp] theorem Pat.flip_flip (p : Pat) : p.flip.flip = p := by
  induction p <;> simp [Pat.flip, *]

def Pat.top : Pat → Int
  | .leaf i => i
  | .fold a _ => a.top

/-- Number of occurrences of the indicated physical leaf in a stack. -/
def Pat.count (id : Nat) : Pat → Nat
  | .leaf side => if side.natAbs = id then 1 else 0
  | .fold a b => a.count id + b.count id

@[simp] theorem Pat.count_flip (p : Pat) (id : Nat) : p.flip.count id = p.count id := by
  induction p <;> simp [Pat.flip, Pat.count, Nat.add_comm, *]

structure Hex where
  a : Pat
  b : Pat
  c : Pat
  d : Pat
  e : Pat
  f : Pat
  deriving DecidableEq, Repr

def Hex.rotate (h : Hex) : Hex := ⟨h.b, h.c, h.d, h.e, h.f, h.a⟩

def Hex.over (h : Hex) : Hex := ⟨h.f.flip, h.e.flip, h.d.flip, h.c.flip, h.b.flip, h.a.flip⟩

/-- Open three alternating hinges and close the three new stacks. -/
def Hex.pinch : Hex → Option Hex
  | ⟨.fold a b, c, .fold d e, f, .fold g h, i⟩ =>
    some ⟨a.flip, .fold e c.flip, d.flip, .fold h f.flip, g.flip, .fold b i.flip⟩
  | _ => none

def Hex.count (s : Hex) (id : Nat) : Nat :=
  s.a.count id + s.b.count id + s.c.count id + s.d.count id + s.e.count id + s.f.count id

theorem pinch_preserves_leaves {s t : Hex} (ok : s.pinch = some t) (id : Nat) :
    t.count id = s.count id := by
  obtain ⟨a, b, c, d, e, f⟩ := s
  cases a <;> cases c <;> cases e <;> simp [Hex.pinch] at ok
  subst t
  simp [Hex.count, Pat.count]
  omega

/-- Turning the result over, pinching and turning back undoes the first pinch. -/
theorem undo_pinch {s t : Hex} (ok : s.pinch = some t) :
    t.over.pinch.map Hex.over = some s := by
  obtain ⟨a, b, c, d, e, f⟩ := s
  cases a <;> cases c <;> cases e <;> simp [Hex.pinch] at ok
  subst t
  simp [Hex.over, Hex.pinch, Pat.flip]

def leaf (i : Nat) : Pat := .leaf i
def doublet (i : Nat) : Pat := .fold (leaf i) (leaf (i+1))

def trihexa : Hex :=
  ⟨doublet 1, leaf 3, doublet 4, leaf 6, doublet 7, leaf 9⟩

def hexahexa : Hex :=
  ⟨.fold (doublet 1) (doublet 3), doublet 5,
   .fold (doublet 7) (doublet 9), doublet 11,
   .fold (doublet 13) (doublet 15), doublet 17⟩

/-- Pinch at the same hinge while it opens, otherwise move one hinge clockwise. -/
def tuckerman (s : Hex) : Option Hex := s.pinch <|> s.rotate.pinch

def after (s : Hex) : Nat → Option Hex
  | 0 => some s
  | n + 1 => (after s n).bind tuckerman

/-- A physical face consists of six exposed, oriented leaf sides. The two
bits for each physical leaf record its positive and negative sides. Union
forgets the order around the center. -/
def Hex.face (h : Hex) : Nat :=
  [h.a.top, h.b.top, h.c.top, h.d.top, h.e.top, h.f.top].foldl (fun (bits : Nat) (i : Int) =>
    bits ||| (1 <<< (2 * i.natAbs + (decide (i < 0)).toNat))) 0

def trace (s : Hex) (n : Nat) : List Hex := (List.range n).filterMap (after s)

def Hex.rotations (s : Hex) : List Hex :=
  let a := s.rotate
  let b := a.rotate
  let c := b.rotate
  let d := c.rotate
  [s, a, b, c, d, d.rotate]

def Hex.orientations (s : Hex) : List Hex := s.rotations ++ s.over.rotations

inductive Reachable (s : Hex) : Hex → Prop where
  | start : Reachable s s
  | rotate {h} : Reachable s h → Reachable s h.rotate
  | over {h} : Reachable s h → Reachable s h.over
  | pinch {h t} : Reachable s h → h.pinch = some t → Reachable s t

private theorem tuckerman_reachable {initial s t : Hex} (h : Reachable initial s)
    (ok : tuckerman s = some t) : Reachable initial t := by
  unfold tuckerman at ok
  cases step : s.pinch with
  | none => exact .pinch (.rotate h) (by simpa [step] using ok)
  | some next => have := (by simpa [step] using ok : next = t)
                 exact .pinch h (this ▸ step)

private theorem after_reachable {s t : Hex} {k : Nat} (hk : after s k = some t) : Reachable s t := by
  induction k generalizing t with
  | zero => simp [after] at hk; exact hk ▸ .start
  | succ k ih =>
    rw [after] at hk
    obtain ⟨u, hu, hx⟩ := Option.bind_eq_some_iff.mp hk
    exact tuckerman_reachable (ih hu) hx

private theorem orientation_reachable {s h t : Hex} (hh : Reachable s h)
    (ht : t ∈ h.orientations) : Reachable s t := by
  have rotations (x : Hex) (hx : Reachable s x) (mem : t ∈ x.rotations) : Reachable s t := by
    simp [Hex.rotations] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals repeat first | assumption | apply Reachable.rotate
  rcases List.mem_append.mp ht with ha | hb
  · exact rotations h hh ha
  · exact rotations _ (.over hh) hb

def catalogue (s : Hex) (n : Nat) : List Hex :=
  ((trace s n).flatMap Hex.orientations).eraseDups

def Closed (xs : List Hex) : Bool := xs.all fun h =>
  xs.contains h.rotate && xs.contains h.over &&
    (h.pinch.all fun t => xs.contains t)

theorem catalogue_exact {s : Hex} {n : Nat} (start : s ∈ catalogue s n)
    (closed : Closed (catalogue s n) = true) (t : Hex) :
    Reachable s t ↔ t ∈ catalogue s n := by
  constructor
  · intro h
    induction h with
    | start => exact start
    | rotate h ih | over h ih | pinch h ok ih =>
      have steps := List.all_eq_true.mp closed _ ih
      simp only [Bool.and_eq_true, List.contains_iff_mem] at steps
      first | exact steps.1.1 | exact steps.1.2 | simpa [ok] using steps.2
  · intro ht
    simp only [catalogue, List.mem_eraseDups, List.mem_flatMap] at ht
    obtain ⟨u, hu, ht⟩ := ht
    obtain ⟨_, _, hk⟩ := List.mem_filterMap.mp hu
    exact orientation_reachable (after_reachable hk) ht

def faces (xs : List Hex) := (xs.map Hex.face).eraseDups

/-- The period twelve identifies a folded configuration up to a change of
marked hinge. All twelve flexes succeed. -/
theorem twelve_flexes :
    after hexahexa 12 = some hexahexa.rotate.rotate.rotate.rotate ∧
    (trace hexahexa 12).length = 12 := by decide

/-- Three physical faces appear three times apiece, the other three once. -/
theorem tuckerman_frequencies :
    let cycle := (trace hexahexa 12).map Hex.face
    cycle.eraseDups.map (fun face => cycle.count face) = [3, 3, 1, 3, 1, 1] := by
  decide +kernel

private theorem tri_closed : Closed (catalogue trihexa 3) = true := by decide +kernel

private theorem hexa_closed : Closed (catalogue hexahexa 12) = true := by decide +kernel

theorem trihexa_classification (t : Hex) :
    Reachable trihexa t ↔ t ∈ catalogue trihexa 3 :=
  catalogue_exact (by decide +kernel) tri_closed t

theorem hexahexa_classification (t : Hex) :
    Reachable hexahexa t ↔ t ∈ catalogue hexahexa 12 :=
  catalogue_exact (by decide +kernel) hexa_closed t

theorem trihexa_counts :
    (catalogue trihexa 3).length = 36 ∧ (faces (catalogue trihexa 3)).length = 3 := by
  decide +kernel

theorem hexahexa_counts :
    (catalogue hexahexa 12).length = 108 ∧ (faces (catalogue hexahexa 12)).length = 6 := by
  decide +kernel

/-- The first visit to each folded configuration, up to choice of upper side
and marked hinge, in one Tuckerman traverse. -/
def ninePositions : List Hex :=
  [0, 1, 2, 3, 5, 6, 7, 10, 11].filterMap (after hexahexa)

theorem nine_position_partition :
    ninePositions.length = 9 ∧ (ninePositions.flatMap Hex.orientations).Nodup ∧
      ninePositions.flatMap Hex.orientations = catalogue hexahexa 12 := by
  decide +kernel

end Gardner.Hexaflexagon
