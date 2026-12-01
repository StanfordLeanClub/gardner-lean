module

public import Gardner.LangfordParity

/-!
# Langford pairings

Roy O. Davies' construction uses four progressions of alternating labels,
placed in descending and ascending runs. Here we give the zero-based
position of the *first* occurrence of each label directly.

Reference: R. O. Davies, "On Langford's Problem (II)", The Mathematical
Gazette 43 (1959), 253–255. John Miller gives the block pattern at
https://dialectrix.com/langford/ROD-perl.html.
-/

@[expose] public section

namespace Gardner.Langford

private theorem length_endpoints (n : Nat) (first : Nat → Nat) :
    (endpoints n first).length = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [endpoints, List.range_succ, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.length_append, List.length_cons, List.length_nil]
    unfold endpoints at ih
    omega

/-- Bounded, disjoint pairs of positions necessarily occupy every slot. -/
private theorem pairing_of_disjoint {n : Nat} {first : Nat → Nat}
    (bound : ∀ i < n, first i + i + 2 < 2*n)
    (disjoint : ∀ i j, i < j → j < n →
      ∀ x ∈ [first i, first i + i + 2], ∀ y ∈ [first j, first j + j + 2], x ≠ y) :
    IsPairing n first := by
  have nd : (endpoints n first).Nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · simp [List.pairwise_cons]
      omega
    · apply List.pairwise_lt_range.imp_of_mem
      intro i j _ hj hij
      exact disjoint i j hij (List.mem_range.mp hj)
  have sub : endpoints n first ⊆ List.range (2*n) := by
    intro x hx
    obtain ⟨i, hi, hx⟩ := List.mem_flatMap.mp hx
    have hb := bound i (List.mem_range.mp hi)
    simp at hx
    apply List.mem_range.mpr
    omega
  apply (List.perm_ext_iff_of_nodup nd List.nodup_range).mpr
  intro x
  refine ⟨fun h => sub h, fun hx => ?_⟩
  apply Classical.byContradiction
  intro missing
  have enlarged : (x :: endpoints n first).Nodup := List.nodup_cons.mpr ⟨missing, nd⟩
  have hlen := enlarged.length_le_of_subset (List.cons_subset.mpr ⟨hx, sub⟩)
  simp [length_endpoints] at hlen
  omega

/-- The order is `4*t + 3 + extra`, with `extra = 0` or `1`. The first
two cases place the low odd and even labels. The middle range places the
high alternating labels. The remaining labels separate those runs. -/
def daviesFirst (t extra i : Nat) : Nat :=
  if i < 2*t then
    if i % 2 = 0 then 2*t - i/2 else 6*t+3 - i/2
  else if i = 2*t then
    if extra = 0 then 4*t+2 else 6*t+4
  else if i ≤ 4*t then
    if i % 2 = 1 then 2*t-1 - i/2 else 6*t+3 - i/2
  else if i = 4*t+1 then t
  else if i = 4*t+2 then 2*t+1
  else 4*t+2

set_option maxHeartbeats 0 in
theorem davies_isPairing (t extra : Nat) (he : extra ≤ 1) :
    IsPairing (4*t + 3 + extra) (daviesFirst t extra) := by
  apply pairing_of_disjoint
  · intro i hi
    unfold daviesFirst
    split <;> repeat' split
    all_goals omega
  · intro i j hij hj x hx y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    unfold daviesFirst at hx hy
    repeat' split at hx
    all_goals repeat' split at hy
    all_goals omega

/-- Langford's existence classification, including the empty sequence. -/
theorem exists_pairing_iff (n : Nat) :
    (∃ first, IsPairing n first) ↔ n % 4 = 0 ∨ n % 4 = 3 := by
  constructor
  · rintro ⟨first, h⟩
    exact pairing_mod_four h
  · intro hn
    by_cases empty : n = 0
    · subst n
      exact ⟨fun _ => 0, List.Perm.nil⟩
    rcases hn with h | h
    · obtain ⟨t, rfl⟩ : ∃ t, n = 4*t + 3 + 1 := ⟨n/4-1, by omega⟩
      exact ⟨_, davies_isPairing t 1 (by decide)⟩
    · obtain ⟨t, rfl⟩ : ∃ t, n = 4*t + 3 + 0 := ⟨n/4, by omega⟩
      exact ⟨_, davies_isPairing t 0 (by decide)⟩

/-- Reading positions from left to right, the only order-three sequences
are `2 3 1 2 1 3` and its reversal `3 1 2 1 3 2`. -/
theorem order_three (first : Nat → Nat) :
    IsPairing 3 first ↔
      (first 0 = 2 ∧ first 1 = 0 ∧ first 2 = 1) ∨
      (first 0 = 1 ∧ first 1 = 2 ∧ first 2 = 0) := by
  change [first 0, first 0 + 2, first 1, first 1 + 3, first 2, first 2 + 4].Perm
    (List.range 6) ↔ _
  constructor
  · intro h
    have hb : ∀ x ∈ [first 0, first 0 + 2, first 1, first 1 + 3, first 2, first 2 + 4],
        x < 6 := fun x hx => List.mem_range.mp (h.subset hx)
    have nd := h.nodup_iff.mpr List.nodup_range
    simp at nd hb
    omega
  · rintro (⟨a, b, c⟩ | ⟨a, b, c⟩) <;> rw [a, b, c] <;> decide

end Gardner.Langford
