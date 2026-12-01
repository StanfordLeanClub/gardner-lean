module

public import Std

/-!
# The unexpected hanging

In Gardner's March 1963 column the judge names a seven-day interval beginning on
Sunday. The prisoner learns the day on the morning of the execution, a Thursday.
This model takes "surprise" to mean inability to deduce the date just before that
morning's notice. The prisoner knows the deadline and observes each day of survival.

Cf. Martin Gardner, *Mathematical Games*, doi:10.1038/scientificamerican0363-144;
Timothy Y. Chow, *The Surprise Examination or Unexpected Hanging Paradox*,
doi:10.1080/00029890.1998.12004847. The results below give two readings of the epistemic promise.
-/

@[expose] public section

namespace Gardner.UnexpectedHanging

/-- A possible world is determined by the date on which the event occurs. -/
abbrev Calendar := Nat → Prop

/-- Surviving to the morning of `day` rules out each strictly earlier world. -/
def KnowsToday (possible : Calendar) (day : Nat) : Prop :=
  ∀ actual, possible actual → day ≤ actual → actual = day

/-- Announcing that the event is surprising removes every world in which
the date would have been deducible, evaluated using the pre-announcement calendar. -/
def announceSurprise (possible : Calendar) : Calendar :=
  fun day => possible day ∧ ¬ KnowsToday possible day

theorem surprise_iff_later (possible : Calendar) (day : Nat) :
    announceSurprise possible day ↔ possible day ∧ ∃ later, day < later ∧ possible later := by
  constructor
  · rintro ⟨actual, unknown⟩
    refine ⟨actual, Classical.byContradiction fun noneLater => unknown ?_⟩
    intro d hd hs
    apply Classical.byContradiction
    intro ne
    exact noneLater ⟨d, by omega, hd⟩
  · rintro ⟨actual, d, later, hd⟩
    exact ⟨actual, fun known => by have := known d hd (by omega); omega⟩

def updates (initial : Calendar) : Nat → Calendar
  | 0 => initial
  | rounds + 1 => announceSurprise (updates initial rounds)

/-- Initially exactly the first `n` days are possible, starting at day zero. -/
def week (n : Nat) : Calendar := fun d => d < n

/-- Each public reassertion of surprise rules out one more day at the end.
Survival observations alone do not perform any of these announcements. -/
theorem backward_induction (n rounds day : Nat) :
    updates (week n) rounds day ↔ day + rounds < n := by
  induction rounds generalizing day with
  | zero => simp [updates, week]
  | succ k ih =>
    rw [updates, surprise_iff_later, ih]
    constructor
    · rintro ⟨_, later, lt, hp⟩
      have := (ih later).mp hp
      omega
    · intro h
      exact ⟨by omega, day + 1, by omega, (ih _).mpr (by omega)⟩

/-- No nonempty bounded calendar can support a guarantee of surprise at
*every* world, evaluated using that very calendar as the prisoner's information. -/
theorem no_stable_guarantee (possible : Calendar) (deadline : Nat)
    (bounded : ∀ d, possible d → d < deadline)
    (guarantee : ∀ d, possible d → ¬ KnowsToday possible d) :
    ∀ d, ¬ possible d := by
  have farther : ∀ k d, possible d → d + k < deadline := by
    intro k
    induction k with
    | zero => simpa using bounded
    | succ k ih =>
      intro d hd
      obtain ⟨_, later, lt, hl⟩ :=
        (surprise_iff_later possible d).mp ⟨hd, guarantee d hd⟩
      have := ih later hl
      omega
  intro d hd
  have := farther deadline d hd
  omega

/-- Thursday is genuinely surprising in Gardner's seven-day setting even
after one truthful public announcement: Friday still fits everything observed. -/
theorem thursday_after_one_announcement :
    updates (week 7) 1 4 ∧ ¬ KnowsToday (updates (week 7) 1) 4 := by
  exact (backward_induction 7 2 4).mpr (by decide)

/-- Friday supplies a concrete explanation of why the announcement cannot be
reused for free. Before it, Saturday remains possible on Friday morning; after
it, the prisoner who survives to Friday can deduce that the event is today. -/
theorem friday_changes_status :
    announceSurprise (week 7) 5 ∧ KnowsToday (updates (week 7) 1) 5 := by
  refine ⟨(backward_induction 7 1 5).mpr (by decide), ?_⟩
  intro actual live survived
  have := (backward_induction 7 1 actual).mp live
  omega

end Gardner.UnexpectedHanging
