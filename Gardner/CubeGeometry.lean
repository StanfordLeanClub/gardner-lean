module

public import Gardner.Cube

/-!
# Straight saw planes

In the local coordinates of each current piece, the saw may be any affine
plane over a linearly ordered commutative ring. For a whole unit cube to lie
in a closed half-space it suffices to test its eight vertices. Distinct pieces
can be positioned independently for each pass.
-/

@[expose] public section

namespace Gardner.Cube
open Plane Std Lean.Grind

variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
  [LawfulOrderLT K] [OrderedRing K]

/-- The plane with equation `a*x + b*y + c*z + d = 0`. -/
structure SawPlane (K : Type) [Zero K] where
  a : K
  b : K
  c : K
  d : K
  normal_ne_zero : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0

abbrev Corner := Bool × Bool × Bool
abbrev GridVertex := Fin 4 × Fin 4 × Fin 4

def endpoint (i : Fin 3) (high : Bool) : Fin 4 :=
  if high then i.succ else i.castSucc

def vertex (cell : Cell) (off : Corner) : GridVertex :=
  (endpoint cell.1 off.1, endpoint cell.2.1 off.2.1, endpoint cell.2.2 off.2.2)

/-- The four vertex coordinates are −1, 0, 1, 2, so the center is [0,1]³. -/
def term (i : Fin 4) (a : K) : K :=
  if i == 0 then -a else if i == 1 then 0 else if i == 2 then a else a + a

def SawPlane.eval (saw : SawPlane K) (v : GridVertex) : K :=
  term v.1 saw.a + term v.2.1 saw.b + term v.2.2 saw.c + saw.d

def faceCorner (p : Plane) (neighborSide u v : Bool) : Corner :=
  match p with
  | xLow => (neighborSide, u, v)
  | xHigh => (!neighborSide, u, v)
  | yLow => (u, neighborSide, v)
  | yHigh => (u, !neighborSide, v)
  | zLow => (u, v, neighborSide)
  | zHigh => (u, v, !neighborSide)

private theorem shared_vertex (p : Plane) (u v : Bool) :
    vertex center (faceCorner p false u v) = vertex (neighbor p) (faceCorner p true u v) := by
  cases p <;> rfl

/-- All vertices of a cell are assigned to the designated closed half-space. -/
def Respects (saw : SawPlane K) (cell : Cell) (label : Bool) : Prop :=
  ∀ off, let score := saw.eval (vertex cell off)
    if label then 0 ≤ score else score ≤ 0

def ContainsCenterFace (saw : SawPlane K) (p : Plane) : Prop :=
  ∀ u v, saw.eval (vertex center (faceCorner p false u v)) = 0

omit [LT K] [LawfulOrderLT K] [OrderedRing K] in
theorem contains_face_of_separation (saw : SawPlane K) (p : Plane) (tag : Bool)
    (h : Respects saw center tag) (k : Respects saw (neighbor p) (!tag)) :
    ContainsCenterFace saw p := by
  intro u v
  have hl := h (faceCorner p false u v)
  have hr := k (faceCorner p true u v)
  rw [← shared_vertex] at hr
  cases tag <;> dsimp at hl hr <;> exact Std.le_antisymm (by assumption) (by assumption)

/-- A flat plane cannot contain two different faces of the central unit cube. -/
theorem contained_face_unique (saw : SawPlane K) (p q : Plane)
    (hp : ContainsCenterFace saw p) (hq : ContainsCenterFace saw q) : p = q := by
  have p₀ := hp false false
  have p₁ := hp false true
  have p₂ := hp true false
  have q₀ := hq false false
  have q₁ := hq false true
  have q₂ := hq true false
  have normal := saw.normal_ne_zero
  cases p <;> cases q <;> first | rfl | (
    simp only [faceCorner, center, vertex, endpoint, SawPlane.eval, term,
      Bool.not_false, Bool.false_eq_true, ↓reduceIte, BEq.beq] at p₀ p₁ p₂ q₀ q₁ q₂
    grind)

abbrev CellLabels := Cell → Bool

/-- A straight pass has one affine plane in each piece's local coordinates. -/
def StraightPass (K : Type) [CommRing K] [LE K] (s : State) (tags : CellLabels) : Prop :=
  ∃ saw : PieceId → SawPlane K, ∀ c, Respects (saw (s c)) c (tags c)

def relabel (s : State) (tags : CellLabels) : State := fun c => tags c :: s c

inductive StraightRun (K : Type) [CommRing K] [LE K] : Nat → State → State → Prop where
  | done (s) : StraightRun K 0 s s
  | step {s tags n last} : StraightPass K s tags → StraightRun K n (relabel s tags) last →
      StraightRun K (n + 1) s last

private def Detached (s : State) (tags : CellLabels) (p : Plane) : Prop :=
  s center = s (neighbor p) ∧ tags center ≠ tags (neighbor p)

private theorem detaches_unique {s : State} {tags : CellLabels} (valid : StraightPass K s tags)
    {p q : Plane} (hp : Detached s tags p) (hq : Detached s tags q) : p = q := by
  obtain ⟨saw, legal⟩ := valid
  have supported : ∀ f, Detached s tags f → ContainsCenterFace (saw (s center)) f := by
    intro f ⟨together, split⟩
    apply contains_face_of_separation _ _ (tags center) (legal center)
    have opposite : tags (neighbor f) = !(tags center) := by
      cases a : tags center <;> cases b : tags (neighbor f) <;> simp_all
    rw [together, ← opposite]
    exact legal (neighbor f)
  exact contained_face_unique _ _ _ (supported p hp) (supported q hq)

private theorem straight_trace {s t : State} {n : Nat} (run : StraightRun K n s t) :
    ∃ trace : List Plane, trace.length ≤ n ∧ ∀ p, s center = s (neighbor p) →
      p ∉ trace → t center = t (neighbor p) := by
  classical
  induction run with
  | done => exact ⟨[], by simp, fun _ h _ => h⟩
  | @step s tags n last valid _ ih =>
    obtain ⟨rest, bound, stay⟩ := ih
    by_cases split : ∃ p, Detached s tags p
    · obtain ⟨f, hf⟩ := split
      refine ⟨f :: rest, by simpa using bound, ?_⟩
      intro p together missing
      simp only [List.mem_cons, _root_.not_or] at missing
      apply stay p _ missing.2
      refine (List.cons.injEq ..).mpr ⟨?_, together⟩
      apply Classical.byContradiction
      intro opposite
      exact missing.1 (detaches_unique valid ⟨together, opposite⟩ hf)
    · refine ⟨rest, by omega, ?_⟩
      intro p together missing
      apply stay p _ missing
      refine (List.cons.injEq ..).mpr ⟨?_, together⟩
      apply Classical.byContradiction
      intro opposite
      exact split ⟨p, together, opposite⟩

theorem six_le_straight_passes {n : Nat} {last : State}
    (run : StraightRun K n initial last) (h : Finished last) : 6 ≤ n := by
  classical
  obtain ⟨trace, bound, stay⟩ := straight_trace run
  let allFaces := [xLow, xHigh, yLow, yHigh, zLow, zHigh]
  have sub : allFaces ⊆ trace := by
    intro p _
    apply Classical.byContradiction
    intro missing
    exact center_ne_neighbor p (h _ _ (stay p rfl missing))
  have nd : allFaces.Nodup := by decide
  exact Nat.le_trans (nd.length_le_of_subset sub) bound

private def gridSaw : Plane → SawPlane K
  | xLow  => ⟨-1, 0, 0, 0, by grind⟩
  | xHigh => ⟨1, 0, 0, -1, by grind⟩
  | yLow  => ⟨0, -1, 0, 0, by grind⟩
  | yHigh => ⟨0, 1, 0, -1, by grind⟩
  | zLow  => ⟨0, 0, -1, 0, by grind⟩
  | zHigh => ⟨0, 0, 1, -1, by grind⟩

private theorem grid_respects (p : Plane) (cell : Cell) :
    Respects (gridSaw p : SawPlane K) cell (side p cell) := by
  have three : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  have low (i : Fin 3) (b : Bool) :
      if i == 0 then (0 : K) ≤ term (endpoint i b) (-1) else term (endpoint i b) (-1 : K) ≤ 0 := by
    rcases three i with h | h | h <;> subst h <;> cases b <;>
      dsimp [endpoint, term, BEq.beq] <;> grind
  have high (i : Fin 3) (b : Bool) :
      if i == 2 then (0 : K) ≤ term (endpoint i b) 1 + -1 else term (endpoint i b) (1 : K) + -1 ≤ 0 := by
    rcases three i with h | h | h <;> subst h <;> cases b <;>
      dsimp [endpoint, term, BEq.beq] <;> grind
  have term_zero (i : Fin 4) : term i (0 : K) = 0 := by
    unfold term
    grind
  obtain ⟨x, y, z⟩ := cell
  rintro ⟨u, v, w⟩
  cases p <;> simp only [gridSaw, SawPlane.eval, side, vertex, term_zero] <;>
    grind [low x u, high x u, low y v, high y v, low z w, high z w]

private theorem uniform_run (planes : List Plane) (s : State) :
    StraightRun K planes.length s (run (planes.map fun p _ => some p) s) := by
  induction planes generalizing s with
  | nil => exact .done s
  | cons p ps ih =>
    exact .step ⟨fun _ => gridSaw p, grid_respects p⟩ (ih (relabel s (side p)))

theorem minimum_straight_passes :
    (∃ last, StraightRun K 6 initial last ∧ Finished last) ∧
    (∀ n last, StraightRun K n initial last → Finished last → 6 ≤ n) :=
  ⟨⟨_, uniform_run [xLow, xHigh, yLow, yHigh, zLow, zHigh] initial, six_passes_finish⟩,
   fun _ _ => six_le_straight_passes⟩

end Gardner.Cube
