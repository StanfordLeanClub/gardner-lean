import Std

/-! # Mrs. Perkins's quilt

The board consists of 13 by 13 unit cells. Pieces have integral coordinates
and side lengths and are parallel to the sides of the board. A tiling is an
arbitrary list of pieces covering each cell exactly once. -/

namespace Gardner.Quilt

set_option maxRecDepth 10000

structure Square where
  x : Nat
  y : Nat
  side : Nat
deriving Repr, DecidableEq

/-- A positive, strictly smaller square entirely inside the quilt. -/
def Square.Legal (s : Square) : Prop :=
  0 < s.side ∧ s.side < 13 ∧ s.x + s.side ≤ 13 ∧ s.y + s.side ≤ 13

instance (s : Square) : Decidable s.Legal := by unfold Square.Legal; infer_instance

/-- Cells are numbered left to right, then bottom to top. -/
def Square.covers (s : Square) (i : Nat) : Bool :=
  decide (s.x ≤ i % 13 ∧ i % 13 < s.x + s.side ∧
          s.y ≤ i / 13 ∧ i / 13 < s.y + s.side)

/-- Every piece is legal and every cell is covered exactly once. -/
def IsQuilt (pieces : List Square) : Prop :=
  (∀ s ∈ pieces, s.Legal) ∧
  ∀ i : Fin 169, pieces.countP (fun s => s.covers i) = 1

def exampleQuilt : List Square :=
  [⟨0,0,7⟩, ⟨7,0,6⟩, ⟨7,6,2⟩, ⟨9,6,4⟩, ⟨0,7,6⟩, ⟨6,7,1⟩,
   ⟨6,8,3⟩, ⟨9,10,1⟩, ⟨10,10,3⟩, ⟨6,11,2⟩, ⟨8,11,2⟩]

set_option maxRecDepth 10000 in
theorem eleven_squares_suffice : IsQuilt exampleQuilt ∧ exampleQuilt.length = 11 := by
  unfold IsQuilt
  decide

private abbrev Board := BitVec 169

private def mask (s : Square) : Board :=
  (BitVec.ofBoolListLE (List.ofFn (fun i : Fin 169 => s.covers i))).cast (by simp)

private theorem mask_bit (s : Square) {i : Nat} (h : i < 169) :
    (mask s).getLsbD i = s.covers i := by
  simp only [mask, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, h, ↓reduceDIte, Option.getD_some]

/-- Table of masks indexed by the bottom-left cell of the square. -/
private def choices (i : Nat) : List Board :=
  ((List.range 13).map (fun k => Square.mk (i % 13) (i / 13) k)).filterMap
    (fun s => if s.Legal then some (mask s) else none)

private def table : Array (List Board) := Array.ofFn (fun i : Fin 169 => choices i)

private theorem mask_mem_table {s : Square} {i : Nat} (hi : i < 169)
    (hs : s.Legal) (hx : i % 13 = s.x) (hy : i / 13 = s.y) :
    mask s ∈ table[i]! := by
  rw [getElem!_pos _ _ (by simpa [table] using hi)]
  simp only [table, Array.getElem_ofFn, choices, List.mem_filterMap, List.mem_map]
  refine ⟨s, ⟨s.side, List.mem_range.mpr hs.2.1, ?_⟩, by simp [hs]⟩
  simp [hx, hy]

/-- Remove one square covering the first remaining cell. The fuel is the
maximum number of additional squares permitted. -/
private def search : Nat → Board → Bool
  | 0, b => b == 0
  | n + 1, b => b == 0 || table[b.ctz.toNat]!.any (fun m =>
      (m &&& b) == m && search n (b &&& ~~~m))

private def CoversBoard (pieces : List Square) (b : Board) : Prop :=
  ∀ i : Fin 169, pieces.countP (fun s => s.covers i) = (b.getLsbD i).toNat

/-- Removing the chosen tile leaves an exact cover of the remaining cells. -/
private theorem remove_square {l r : List Square} {s : Square} {b : Board}
    (hc : CoversBoard (l ++ s :: r) b) :
    mask s &&& b = mask s ∧ CoversBoard (l ++ r) (b &&& ~~~(mask s)) := by
  constructor
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have h := hc ⟨i, hi⟩
    simp only [List.countP_append, List.countP_cons] at h
    rw [BitVec.getLsbD_and, mask_bit s hi]
    cases hs : s.covers i <;> cases hb : b.getLsbD i <;>
      simp only [hs, hb, Bool.and_false, Bool.and_true, Bool.toNat_false, Bool.toNat_true, ↓reduceIte, Bool.false_eq_true] at h ⊢ <;> omega
  · intro i
    have h := hc i
    simp only [List.countP_append, List.countP_cons] at h ⊢
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not, mask_bit s i.isLt]
    simp only [i.isLt, decide_true, Bool.true_and]
    cases hs : s.covers i <;> cases hb : b.getLsbD i <;>
      simp only [hs, hb, Bool.and_false, Bool.and_true, Bool.toNat_false, Bool.toNat_true, ↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false] at h ⊢ <;> omega

private theorem search_complete (fuel : Nat) (pieces : List Square) (b : Board)
    (hl : ∀ s ∈ pieces, s.Legal) (hc : CoversBoard pieces b)
    (hn : pieces.length ≤ fuel) : search fuel b = true := by
  induction fuel generalizing pieces b with
  | zero =>
    have he : pieces = [] := List.length_eq_zero_iff.mp (by omega)
    subst pieces
    have hb : b = 0 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have h := hc ⟨i, hi⟩
      change 0 = (b.getLsbD i).toNat at h
      change b.getLsbD i = (0#169).getLsbD i
      rw [BitVec.getLsbD_zero]
      cases hv : b.getLsbD i <;> simp [hv] at h ⊢
    simp [search, hb]
  | succ n ih =>
    by_cases hb : b = 0
    · simp [search, hb]
    let p := b.ctz.toNat
    have hp : p < 169 := BitVec.lt_def.mp (BitVec.ctz_lt_iff_ne_zero.mpr hb)
    have hpbit := BitVec.getLsbD_true_ctz_of_ne_zero hb
    have hcount := hc ⟨p, hp⟩
    change pieces.countP (fun s => s.covers p) = (b.getLsbD p).toNat at hcount
    change b.getLsbD p = true at hpbit
    rw [hpbit] at hcount
    change _ = 1 at hcount
    obtain ⟨s, hs, hsp⟩ := List.countP_pos_iff.mp (by omega :
      0 < pieces.countP (fun s => s.covers p))
    have hlegal := hl s hs
    obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp hs
    obtain ⟨hsub, hrest⟩ := remove_square hc
    have hxy := of_decide_eq_true (show decide _ = true from hsp)
    change s.x ≤ p % 13 ∧ p % 13 < s.x + s.side ∧
      s.y ≤ p / 13 ∧ p / 13 < s.y + s.side at hxy
    let a := 13 * s.y + s.x
    have sx : s.x < 13 := by have := hlegal.1; have := hlegal.2.2.1; omega
    have ha : a ≤ p := by dsimp [a]; omega
    have ha' : a < 169 := by omega
    have ax : a % 13 = s.x := by dsimp [a]; omega
    have ay : a / 13 = s.y := by dsimp [a]; omega
    have abit : (mask s).getLsbD a = true := by
      rw [mask_bit s ha']
      simp [Square.covers, ax, ay, hlegal.1]
    have ap : a = p := by
      apply Classical.byContradiction
      intro h
      have hlt : a < p := by omega
      have hz := BitVec.getLsbD_false_of_lt_ctz (x := b) hlt
      have he := congrArg (fun z : Board => z.getLsbD a) hsub
      simp [abit, hz] at he
    rw [ap] at ax ay
    have next := ih (l ++ r) (b &&& ~~~(mask s))
      (by intro t ht; apply hl; simpa only [List.mem_append, List.mem_cons] using
            (by rcases List.mem_append.mp ht with h | h
                · exact Or.inl h
                · exact Or.inr (Or.inr h) : t ∈ l ∨ t = s ∨ t ∈ r))
      hrest (by simp at hn ⊢; omega)
    simp only [search, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true]
    exact Or.inr ⟨mask s, mask_mem_table hp hlegal ax ay, by simp [hsub], next⟩

private theorem search_ten : search 10 (BitVec.allOnes 169) = false := by
  native_decide

theorem eleven_squares_necessary {pieces : List Square} (h : IsQuilt pieces) :
    11 ≤ pieces.length := by
  apply Classical.byContradiction
  intro hn
  have hc : CoversBoard pieces (BitVec.allOnes 169) := by
    intro i
    rw [h.2 i, BitVec.getLsbD_allOnes]
    simp [i.isLt]
  have ht := search_complete 10 pieces _ h.1 hc (by omega)
  rw [search_ten] at ht
  contradiction

/-- The least number of proper integer-sided squares tiling the board is eleven. -/
theorem optimum :
    (∃ pieces : List Square, IsQuilt pieces ∧ pieces.length = 11) ∧
    (∀ pieces : List Square, IsQuilt pieces → 11 ≤ pieces.length) :=
  ⟨⟨exampleQuilt, eleven_squares_suffice⟩, fun _ h => eleven_squares_necessary h⟩

end Gardner.Quilt
