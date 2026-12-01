module

public import Std

/-! Exact conditional probabilities for Gardner's two reporting puzzles.
The list contains equally probable elementary outcomes. Repetition gives
integer weights. An impossible observation has no posterior. -/

@[expose] public section

namespace Gardner

def conditional {α : Type} (worlds : List α) (event observed : α → Bool) : Option Rat :=
  let possible := worlds.filter observed
  if possible.isEmpty then none
  else some ((possible.countP event : Rat) / (possible.length : Rat))

namespace TwoChildren

inductive Child where | boy | girl deriving DecidableEq, Repr
open Child

abbrev Family := Child × Child
def families : List Family :=
  [boy, girl].flatMap fun older => [boy, girl].map fun younger => (older, younger)
def bothBoys (f : Family) : Bool := f.1 == boy && f.2 == boy
def bothGirls (f : Family) : Bool := f.1 == girl && f.2 == girl

theorem given_older_girl :
    conditional families bothGirls (fun f => f.1 == girl) = some (1 / 2) := by decide +kernel

theorem given_at_least_one_boy :
    conditional families bothBoys (fun f => f.1 == boy || f.2 == boy) = some (1 / 3) := by decide +kernel

/-- The reporter chooses one of the two children uniformly and reveals that child's sex. -/
def interviews : List (Family × Child) :=
  families.flatMap fun f => [(f, f.1), (f, f.2)]

theorem given_selected_child_boy :
    conditional interviews (fun w => bothBoys w.1) (fun w => w.2 == boy) =
      some (1 / 2) := by decide +kernel

end TwoChildren

namespace ThreePrisoners

inductive Prisoner where | a | b | c deriving DecidableEq, Repr
open Prisoner

/-- The first coordinate is the pardon. The coin decides whom the warden
names when both B and C will be executed. -/
def names : Prisoner × Bool → Prisoner
  | (a, coin) => if coin then b else c
  | (b, _) => c
  | (c, _) => b

theorem truthful (w : Prisoner × Bool) : names w ≠ w.1 ∧ names w ≠ a := by
  obtain ⟨p, coin⟩ := w
  cases p <;> cases coin <;> decide

def outcomes : List (Prisoner × Bool) :=
  [a, b, c].flatMap fun pardoned => [true, false].map fun coin => (pardoned, coin)

def chance (p : Prisoner) (observed : Prisoner × Bool → Bool) :=
  conditional outcomes (fun w => w.1 == p) observed

theorem prior : chance a (fun _ => true) = some (1 / 3) := by decide +kernel

theorem given_warden_names_b :
    chance a (fun w => names w == b) = some (1 / 3) ∧
    chance c (fun w => names w == b) = some (2 / 3) := by decide +kernel

theorem given_warden_names_c :
    chance a (fun w => names w == c) = some (1 / 3) ∧
    chance b (fun w => names w == c) = some (2 / 3) := by decide +kernel

/-- With a deterministic tie-break favoring B, exactly two of the three
equally likely pardons produce the observation that B will be executed. -/
theorem given_warden_prefers_b :
    conditional [a, b, c] (· == a) (fun p => names (p, true) == b) = some (1 / 2) := by decide +kernel

end ThreePrisoners
end Gardner
