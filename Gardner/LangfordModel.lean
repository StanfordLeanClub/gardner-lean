module

public import Std

@[expose] public section

namespace Gardner.Langford

/-- Positions are numbered from zero. Index `i` denotes the pair of
labels `i + 1`, whose positions must differ by `i + 2`. -/
def endpoints (n : Nat) (first : Nat → Nat) : List Nat :=
  (List.range n).flatMap (fun i => [first i, first i + i + 2])

/-- The endpoints fill the sequence of length `2 * n` exactly once. -/
def IsPairing (n : Nat) (first : Nat → Nat) : Prop :=
  (endpoints n first).Perm (List.range (2 * n))

end Gardner.Langford
