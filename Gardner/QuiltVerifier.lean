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

theorem eleven_squares_suffice : IsQuilt exampleQuilt ∧ exampleQuilt.length = 11 := by
  unfold IsQuilt
  decide


/-- In row-major order, an origin square is a run of ones in each of its
rows. The final shift translates it to the specified coordinates. -/
private def stamp (k : Nat) : Nat :=
  (2 ^ k - 1) * ((2 ^ (13 * k) - 1) / 8191)

private def mask (s : Square) : Nat := stamp s.side <<< (13 * s.y + s.x)

private def placements : List (Nat × Square) :=
  (List.range 13).flatMap (fun x => (List.range 13).flatMap (fun y =>
    (List.range 13).filterMap (fun k =>
      let s := Square.mk x y k
      if s.Legal then some (mask s, s) else none)))

/-- Share literal masks across the certificate checks. The resulting list is
itself checked against the definition of legal placements. -/
local macro "placement_numerals%" : term => do
  let mut xs := #[]
  for x in [:13] do
    for y in [:13] do
      for k in [1:13] do
        if x+k ≤ 13 && y+k ≤ 13 then
          let line := ((2^k-1 : Nat) <<< x)
          let bits := (List.range k).foldl (fun b j => b ||| (line <<< (13*(y+j)))) 0
          let lit := fun n : Nat => Lean.Syntax.mkNumLit (toString n)
          xs := xs.push (← `(($(lit bits), Square.mk $(lit x) $(lit y) $(lit k))))
  `([$xs,*])

private def masks : List (Nat × Square) := placement_numerals%

private theorem masks_eq : masks = placements := by decide +kernel

private theorem mem_masks {s : Square} (h : s.Legal) : (mask s, s) ∈ masks := by
  rw [masks_eq]
  obtain ⟨hp, hk, hx, hy⟩ := h
  simp only [placements, List.mem_flatMap, List.mem_range, List.mem_filterMap]
  exact ⟨s.x, by omega, s.y, by omega, s.side, hk, by simp [show s.Legal from ⟨hp,hk,hx,hy⟩]⟩

/-- Check the twelve square shapes at the origin. The translation to all
legal positions is proved algebraically. -/
private theorem stamps : ∀ k : Fin 13, stamp k < 2^169 ∧
    ∀ i : Fin 169, (stamp k).testBit i = decide (i.val % 13 < k ∧ i.val / 13 < k) := by
  decide +kernel

private theorem stamp_bit {k : Nat} (hk : k < 13) (i : Nat) :
    (stamp k).testBit i = decide (i % 13 < k ∧ i / 13 < k) := by
  by_cases hi : i < 169
  · exact (stamps ⟨k, hk⟩).2 ⟨i, hi⟩
  · have hpow : 2^169 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    have hs : stamp k < 2^169 := (stamps ⟨k,hk⟩).1
    rw [Nat.testBit_lt_two_pow (by omega)]
    symm
    apply decide_eq_false
    omega

private theorem mask_bit {s : Square} (h : s.Legal) (i : Nat) :
    (mask s).testBit i = s.covers i := by
  obtain ⟨hp, hk, hx, hy⟩ := h
  apply Bool.eq_iff_iff.mpr
  simp only [mask, Nat.testBit_shiftLeft, stamp_bit hk, Square.covers, Bool.and_eq_true, decide_eq_true_eq]
  omega

private def Covers (ps : List Square) (b : Nat) : Prop :=
  ∀ i, ps.countP (fun s => (mask s).testBit i) = (b.testBit i).toNat

/-- Prefix weights at the 14 by 14 lattice vertices, stored as 16-bit
unsigned digits. A common offset cancels in every rectangle difference. -/
private def vertex (packed x y : Nat) : Int :=
  ((packed >>> (16 * (14*y+x))) % 65536 : Nat)

private def rect (p x y w h : Nat) : Int :=
  vertex p (x+w) (y+h) - vertex p x (y+h) - vertex p (x+w) y + vertex p x y

private def scan (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => scan f n + f n

private theorem scan_congr {f g : Nat → Int} {n : Nat} (h : ∀ i < n, f i = g i) :
    scan f n = scan g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [scan, scan, h n (by omega), ih (by intro i hi; apply h; omega)]

private theorem scan_add (f g : Nat → Int) (n : Nat) :
    scan (fun i => f i + g i) n = scan f n + scan g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [scan, ih]; omega

private theorem scan_zero (n : Nat) : scan (fun _ => 0) n = 0 := by
  induction n <;> simp_all [scan]

private theorem telescope (f : Nat → Int) {lo hi n : Nat} (hl : lo ≤ hi) (hh : hi ≤ n) :
    scan (fun i => if lo ≤ i ∧ i < hi then f (i+1) - f i else 0) n = f hi - f lo := by
  suffices step : ∀ m, scan (fun i => if lo ≤ i ∧ i < hi then f (i+1) - f i else 0) m =
      f (max lo (min m hi)) - f lo by
    simpa only [Nat.min_eq_right hh, Nat.max_eq_right hl] using step n
  intro m
  induction m with
  | zero => simp [scan]
  | succ m ih =>
    rw [scan, ih]
    by_cases h : lo ≤ m ∧ m < hi
    · have h₁ : max lo (min m hi) = m := by omega
      have h₂ : max lo (min (m+1) hi) = m+1 := by omega
      rw [ite_eq_left h, h₁, h₂]
      omega
    · have he : max lo (min (m+1) hi) = max lo (min m hi) := by omega
      simp [h, he]

private def weight (p b : Nat) : Int := scan (fun y => scan (fun x =>
  if b.testBit (13*y+x) then rect p x y 1 1 else 0) 13) 13

private def totalWeight (p : Nat) (ps : List Square) : Int :=
  (ps.map fun s => weight p (mask s)).sum

private theorem weight_tile (p : Nat) {s : Square} (h : s.Legal) :
    weight p (mask s) = rect p s.x s.y s.side s.side := by
  unfold weight
  let edge := fun y => vertex p (s.x+s.side) y - vertex p s.x y
  have row (y : Nat) (hy : y < 13) : scan (fun x =>
      if (mask s).testBit (13*y+x) then rect p x y 1 1 else 0) 13 =
      if s.y ≤ y ∧ y < s.y+s.side then edge (y+1) - edge y else 0 := by
    by_cases vy : s.y ≤ y ∧ y < s.y+s.side
    · rw [ite_eq_left vy]
      let f := fun x => vertex p x (y+1) - vertex p x y
      have he : edge (y+1) - edge y = f (s.x+s.side) - f s.x := by dsimp [edge, f]; omega
      rw [he, ← telescope f (Nat.le_add_right s.x s.side) h.2.2.1]
      apply scan_congr
      intro x hx
      have hm : (13*y+x)%13 = x := by omega
      have hd : (13*y+x)/13 = y := by omega
      rw [mask_bit h]
      simp only [Square.covers, hm, hd, vy.1, vy.2, and_true, decide_eq_true_eq]
      split <;> simp_all [rect, f] <;> omega
    · rw [ite_eq_right vy, ← scan_zero 13]
      apply scan_congr
      intro x hx
      rw [mask_bit h]
      have hd : (13*y+x)/13 = y := by omega
      simp [Square.covers, hd, vy, scan_zero]
  rw [scan_congr row, telescope edge (Nat.le_add_right s.y s.side) h.2.2.2]
  dsimp [edge, rect]
  omega

private theorem tile_subset {ps : List Square} {b : Nat} (h : Covers ps b)
    {s : Square} (hs : s ∈ ps) : mask s &&& b = mask s := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases hm : (mask s).testBit i <;> simp
  have hc := (List.countP_pos_iff (p := fun t => (mask t).testBit i)).mpr ⟨s, hs, hm⟩
  rw [h] at hc
  cases hb : b.testBit i <;> simp_all

private theorem remove_tile {l r : List Square} {s : Square} {b : Nat}
    (h : Covers (l ++ s :: r) b) : Covers (l ++ r) (b ^^^ mask s) := by
  intro i
  have hc := h i
  simp only [List.countP_append, List.countP_cons] at hc ⊢
  rw [Nat.testBit_xor]
  cases hm : (mask s).testBit i <;> cases hb : b.testBit i <;>
    simp only [hm, hb, Bool.toNat_false, Bool.toNat_true, ↓reduceIte,
      Bool.false_eq_true, Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false] at hc ⊢ <;> omega

private theorem weight_remove (ws : Nat) {b m : Nat} (h : m &&& b = m) :
    weight ws b = weight ws m + weight ws (b ^^^ m) := by
  unfold weight
  rw [← scan_add]
  apply scan_congr
  intro y hy
  rw [← scan_add]
  apply scan_congr
  intro x hx
  let i := 13*y+x
  have hi := congrArg (fun t : Nat => t.testBit i) h
  simp only [Nat.testBit_and] at hi
  change (if b.testBit i then _ else _) = (if m.testBit i then _ else _) + (if (b ^^^ m).testBit i then _ else _)
  rw [Nat.testBit_xor]
  cases hb : b.testBit i <;> cases hm : m.testBit i <;> simp_all

private theorem weight_eq_sum (ws : Nat) {ps : List Square} {b : Nat}
    (h : Covers ps b) : weight ws b = totalWeight ws ps := by
  induction ps generalizing b with
  | nil =>
    have hz : b = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      have hc := h i
      change 0 = (b.testBit i).toNat at hc
      cases hb : b.testBit i <;> simp_all
    subst b
    simp [weight, totalWeight, scan_zero]
  | cons s r ih =>
    have hsub := tile_subset h (List.mem_cons_self ..)
    have hr := remove_tile (l := []) (r := r) (s := s) h
    rw [weight_remove ws hsub, ih hr]
    rfl

private theorem sum_bound {ws : Nat} {ps : List Square} {c : Nat}
    (h : ∀ s ∈ ps, weight ws (mask s) ≤ c) : totalWeight ws ps ≤ ps.length * (c : Int) := by
  induction ps with
  | nil => simp [totalWeight]
  | cons s r ih =>
    have h₁ := h s (by simp)
    have h₂ := ih (by intro t ht; exact h t (by simp [ht]))
    simp only [totalWeight, List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add,
      Int.cast_ofNat_Int, Int.add_mul, Int.one_mul] at h₂ ⊢
    omega


/-- No collection of at most n legal squares covers this board exactly. -/
def Obstruction (b n : Nat) : Prop :=
  ∀ ps, Covers ps b → (∀ s ∈ ps, s.Legal) → ps.length ≤ n → False

/-- A dual bound: each feasible square carries weight at most c and the
board carries more weight than n such squares can cover. -/
theorem weight_bound {b n : Nat} (c : Nat) (ws : Nat)
    (heavy : weight ws b > (n : Int) * c)
    (light : masks.all (fun (m,s) => (m &&& b) != m || decide (rect ws s.x s.y s.side s.side ≤ c))) :
    Obstruction b n := by
  intro ps h hl hn
  have hsum := sum_bound (ws := ws) (c := c) (ps := ps) (by
    intro s hs
    rw [weight_tile ws (hl s hs)]
    have hm := List.all_eq_true.mp light _ (mem_masks (hl s hs))
    simpa [tile_subset h hs] using hm)
  rw [weight_eq_sum ws h] at heavy
  have hlen : (ps.length : Int) ≤ n := by omega
  have hh := Int.mul_le_mul_of_nonneg_right hlen (Int.natCast_nonneg c)
  omega

/-- Branch on the tile covering an occupied cell. Each candidate must be
contained in the remaining board. The hypotheses certify all the children. -/
theorem split_cell {b n : Nat} (i : Nat) (options : List Nat) (hb : b.testBit i)
    (enumerated : masks.all (fun (m,_) =>
      (m &&& b) != m || !(m.testBit i) || options.contains m))
    (children : ∀ m ∈ options, Obstruction (b ^^^ m) n) : Obstruction b (n+1) := by
  intro ps h hl hn
  have hh := h i
  rw [hb] at hh
  change _ = 1 at hh
  obtain ⟨s, hs, hsi⟩ := List.countP_pos_iff.mp (by omega :
    0 < ps.countP (fun s => (mask s).testBit i))
  have hm := List.all_eq_true.mp enumerated _ (mem_masks (hl s hs))
  simp [tile_subset h hs, hsi] at hm
  have child := children _ hm
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp hs
  exact child _ (remove_tile h) (by
    intro t ht
    apply hl
    simp only [List.mem_append, List.mem_cons] at ht ⊢
    grind) (by simp at hn ⊢; omega)

private def fullBoard := 2 ^ 169 - 1

private theorem full_bit (i : Nat) : fullBoard.testBit i = decide (i < 169) := by
  exact Nat.testBit_two_pow_sub_one 169 i

private theorem full_cover {ps : List Square} (h : IsQuilt ps) : Covers ps fullBoard := by
  intro i
  rw [full_bit]
  rw [List.countP_congr (q := fun s => s.covers i) (by
    intro s hs
    rw [mask_bit (h.1 s hs)])]
  by_cases hi : i < 169
  · simpa [hi] using h.2 ⟨i,hi⟩
  · simp only [hi, decide_false, Bool.toNat_false, List.countP_eq_zero]
    intro s hs
    obtain ⟨_, _, _, hy⟩ := h.1 s hs
    simp only [Square.covers, decide_eq_true_eq]
    omega


theorem lower_of_obstruction (ob : Obstruction (2^169 - 1) 10)
    {pieces : List Square} (h : IsQuilt pieces) : 11 ≤ pieces.length := by
  apply Classical.byContradiction
  intro hn
  exact ob pieces (full_cover h) h.1 (by omega)

end Gardner.Quilt
