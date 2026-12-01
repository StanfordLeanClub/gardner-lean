module

public import Std

/-!
# Cut the Cube

A solid 3 × 3 × 3 cube must be separated into its 27 unit cells without cutting
through any of them. A piece is identified by the sequence of sides on which
it fell during earlier passes. In the local coordinates of each piece, one pass
can miss or use any one of the six internal grid planes. This models stacking
and turning pieces: the choice of plane is independent for every current piece.
Starting from a rectangular block, a plane that splits the block without
entering any cell must coincide with an internal cell face. Tangencies and
misses have the same effect on the partition.
-/

@[expose] public section

namespace Gardner.Cube

abbrev Cell := Fin 3 × Fin 3 × Fin 3

/-- The two internal grid planes perpendicular to each coordinate axis. -/
inductive Plane where
  | xLow | xHigh | yLow | yHigh | zLow | zHigh
  deriving DecidableEq, Repr

open Plane

def side : Plane → Cell → Bool
  | xLow,  (x, _, _) => x == 0
  | xHigh, (x, _, _) => x == 2
  | yLow,  (_, y, _) => y == 0
  | yHigh, (_, y, _) => y == 2
  | zLow,  (_, _, z) => z == 0
  | zHigh, (_, _, z) => z == 2

abbrev PieceId := List Bool
abbrev State := Cell → PieceId
abbrev Pass := PieceId → Option Plane

def initial : State := fun _ => []

def cutSide : Option Plane → Cell → Bool
  | none, _ => false
  | some p, c => side p c

def applyPass (pass : Pass) (s : State) : State := fun c =>
  cutSide (pass (s c)) c :: s c

def run : List Pass → State → State
  | [], s => s
  | pass :: rest, s => run rest (applyPass pass s)

/-- Every final piece contains at most one cell. -/
def Finished (s : State) : Prop := ∀ a b, s a = s b → a = b

def center : Cell := (1, 1, 1)

def neighbor : Plane → Cell
  | xLow  => (0, 1, 1)
  | xHigh => (2, 1, 1)
  | yLow  => (1, 0, 1)
  | yHigh => (1, 2, 1)
  | zLow  => (1, 1, 0)
  | zHigh => (1, 1, 2)

theorem center_ne_neighbor (p : Plane) : center ≠ neighbor p := by
  cases p <;> decide

private theorem same_side (p : Plane) (q : Option Plane) (h : some p ≠ q) :
    cutSide q center = cutSide q (neighbor p) := by
  cases q with
  | none => rfl
  | some t => cases p <;> cases t <;> first | rfl | exact False.elim (h rfl)

/-- Record the plane (if any) selected on the piece containing the center cell. -/
private def centerTrace : List Pass → State → List (Option Plane)
  | [], _ => []
  | pass :: rest, s => pass (s center) :: centerTrace rest (applyPass pass s)

private theorem trace_length (passes : List Pass) (s : State) :
    (centerTrace passes s).length = passes.length := by
  induction passes generalizing s with
  | nil => rfl
  | cons pass rest ih => simp [centerTrace, ih]

/-- Until a particular face of the center is cut, its neighbor on that face
remains part of the same piece. -/
private theorem together_of_missing (p : Plane) (passes : List Pass) (s : State)
    (together : s center = s (neighbor p)) (missing : some p ∉ centerTrace passes s) :
    run passes s center = run passes s (neighbor p) := by
  induction passes generalizing s with
  | nil => exact together
  | cons pass rest ih =>
    simp only [centerTrace, List.mem_cons, not_or] at missing
    apply ih _ _ missing.2
    simp only [applyPass, ← together, same_side p _ missing.1]

def faces : List (Option Plane) :=
  [some xLow, some xHigh, some yLow, some yHigh, some zLow, some zHigh]

theorem six_le_number_of_passes (passes : List Pass) (h : Finished (run passes initial)) :
    6 ≤ passes.length := by
  have allFaces : faces ⊆ centerTrace passes initial := by
    intro face hface
    cases face with
    | none => simp [faces] at hface
    | some p =>
      apply Classical.byContradiction
      intro missing
      exact center_ne_neighbor p (h _ _ (together_of_missing p passes initial rfl missing))
  have distinct : faces.Nodup := by decide
  simpa [faces, trace_length] using distinct.length_le_of_subset allFaces

/-- Two parallel passes in each of the three directions. -/
def sixPasses : List Pass := faces.map fun plane _ => plane

theorem six_passes_finish : Finished (run sixPasses initial) := by
  have coord : ∀ a b : Fin 3, (a == 2) = (b == 2) → (a == 0) = (b == 0) → a = b := by
    decide
  rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ h
  change [z == 2, z == 0, y == 2, y == 0, x == 2, x == 0] =
    [z' == 2, z' == 0, y' == 2, y' == 0, x' == 2, x' == 0] at h
  simp only [List.cons.injEq, and_true] at h
  obtain ⟨hz₂, hz₀, hy₂, hy₀, hx₂, hx₀⟩ := h
  rw [coord _ _ hx₂ hx₀, coord _ _ hy₂ hy₀, coord _ _ hz₂ hz₀]

/-- The minimum counts saw passes, each of which may split multiple pieces. -/
theorem minimum_passes :
    (∃ passes : List Pass, passes.length = 6 ∧ Finished (run passes initial)) ∧
    (∀ passes : List Pass, Finished (run passes initial) → 6 ≤ passes.length) :=
  ⟨⟨sixPasses, rfl, six_passes_finish⟩, six_le_number_of_passes⟩

end Gardner.Cube
