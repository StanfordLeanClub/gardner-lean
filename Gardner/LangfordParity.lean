module

public import Gardner.LangfordModel

@[expose] public section

namespace Gardner.Langford

private theorem perm_sum {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h <;> simp_all <;> omega

private theorem range_identity (n : Nat) :
    2 * (List.range n).sum + n = n * n := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp [List.range_succ]
    grind

private theorem endpoint_sum (n : Nat) (first : Nat → Nat) :
    (endpoints n first).sum =
      2 * ((List.range n).map first).sum + (List.range n).sum + 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [endpoints, List.range_succ] at ih ⊢
    omega

/-- Sum both occurrences of each label. Modulo four, the resulting
identity rules out orders one and two modulo four. -/
theorem pairing_mod_four {n first} (h : IsPairing n first) :
    n % 4 = 0 ∨ n % 4 = 3 := by
  have total := perm_sum h
  rw [endpoint_sum] at total
  have balance : 4 * ((List.range n).map first).sum + 5*n = 3*n*n := by
    have := range_identity n
    have := range_identity (2*n)
    grind
  have residue := congrArg (· % 4) balance
  change (_ + 5*n) % 4 = (3*n*n) % 4 at residue
  rw [Nat.add_mod, Nat.mul_mod 4, Nat.mul_mod 5, Nat.mul_mod (3*n),
    Nat.mul_mod 3] at residue
  have bound := Nat.mod_lt n (by decide : 0 < 4)
  rcases (by omega : n%4 = 0 ∨ n%4 = 1 ∨ n%4 = 2 ∨ n%4 = 3) with hv | hv | hv | hv <;>
    simp [hv] at residue ⊢

end Gardner.Langford
