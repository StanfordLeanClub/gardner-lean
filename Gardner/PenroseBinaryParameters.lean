module
public import Gardner.PenroseCongruence
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
import Mathlib.Data.Nat.Pairing

/-! Explicit regular pentagrids indexed by infinite binary sequences. The scalar
in the offsets has binary digits at factorial positions. A pairing function repeats
each input bit arbitrarily far out and reserves one row for a fixed digit. -/
@[expose] public section
noncomputable section
namespace Gardner.Penrose.Inflation
open Gardner.Robinson Finset
open scoped Nat

namespace BinaryPhase

/-- Row zero always contributes a one. Row `i+1` repeats input bit `i`. -/
def digit (s : ℕ → Bool) (n : ℕ) : ℤ :=
  match (Nat.unpair n).1 with
  | 0 => 1
  | i+1 => if s i then 1 else 0

def term (s : ℕ → Bool) (n : ℕ) : ℝ := (digit s n : ℝ) / 2 ^ (n+1)!

/-- The convergent series with coefficient `digit s n` at binary place `(n+1)!`. -/
def value (s : ℕ → Bool) : ℝ := ∑' n, term s n

private def partialValue (s : ℕ → Bool) (n : ℕ) : ℝ := ∑ k ∈ range (n+1), term s k
private def denom (n : ℕ) : ℤ := 2 ^ (n+1)!

private theorem term_bounds (s : ℕ → Bool) (n : ℕ) :
    0 ≤ term s n ∧ term s n ≤ 1 / (2 : ℝ)^(n+1)! := by
  unfold term digit
  split <;> simp_all only [Int.cast_one,Int.cast_ite,Int.cast_zero]
  all_goals first | exact ⟨by positivity,le_rfl⟩ | (split <;> simp)

private theorem summable_term (s : ℕ → Bool) : Summable (term s) :=
  Summable.of_nonneg_of_le (fun n => (term_bounds s n).1) (fun n => (term_bounds s n).2)
    ((summable_nat_add_iff 1).mpr (LiouvilleNumber.summable (by norm_num : (1:ℝ)<2)))

private theorem approximation (s : ℕ → Bool) (n : ℕ) :
    0 ≤ partialValue s n ∧ 0 ≤ value s - partialValue s n ∧
    value s - partialValue s n < 1 / (denom n : ℝ)^(n+1) := by
  have split := (summable_term s).sum_add_tsum_nat_add (n+1)
  change partialValue s n + _ = value s at split
  rw [← split,add_sub_cancel_left]
  refine ⟨sum_nonneg (fun k _ => (term_bounds s k).1),tsum_nonneg (fun k => (term_bounds s _).1),?_⟩
  have tail := LiouvilleNumber.remainder_summable (by norm_num : (1:ℝ)<2) (n+1)
  apply lt_of_le_of_lt ((summable_nat_add_iff (n+1)).mpr (summable_term s) |>.tsum_le_tsum
    (fun k => (term_bounds s (k+(n+1))).2) (by simpa only [Nat.add_assoc] using tail))
  simpa only [LiouvilleNumber.remainder,denom,Int.cast_pow,Int.cast_ofNat,Nat.add_assoc] using
    LiouvilleNumber.remainder_lt (n+1) (by norm_num : (2:ℝ) ≤ 2)

private theorem numerator (s : ℕ → Bool) (n : ℕ) :
    ∃ p : ℤ, (p : ℝ) = denom n * partialValue s n := by
  refine ⟨∑ k ∈ range (n+1), digit s k * 2^((n+1)! - (k+1)!),?_⟩
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,partialValue,Finset.mul_sum]
  apply sum_congr rfl
  intro k hk
  have h := Nat.factorial_le (Nat.succ_le_succ (Nat.le_of_lt_succ (mem_range.mp hk)))
  simp [term,denom,pow_sub₀ _ (by norm_num : (2:ℝ) ≠ 0) h]; ring

/-- A quadratic integer `a + r b`, where `r = 1/φ`. -/
private def realValue (p : ℤ × ℤ) : ℝ := p.1 + ratio*p.2
private def conjugate (p : ℤ × ℤ) : ℝ := p.1 - (1+ratio)*p.2

private theorem ratio_irrational : Irrational ratio := by
  simpa [ratio] using Real.goldenRatio_irrational.sub_ratCast 1

private theorem realValue_ne_zero (p : ℤ × ℤ) (hb : p.2 ≠ 0) : realValue p ≠ 0 := by
  intro e
  apply ratio_irrational.ne_rational (-p.1) p.2
  apply (eq_div_iff (by exact_mod_cast hb)).mpr
  unfold realValue at e; push_cast; linarith

/-- A quadratic integer with norm strictly smaller than one is zero. -/
private theorem norm_gap (p : ℤ × ℤ) (h : |realValue p * conjugate p| < 1) : realValue p = 0 := by
  let N : ℤ := p.1^2-p.1*p.2-p.2^2
  have norm : realValue p * conjugate p = (N : ℝ) := by
    simp only [realValue,conjugate,N,Int.cast_sub,Int.cast_pow,Int.cast_mul]
    linear_combination -(p.2 : ℝ)^2 * ratio_sq
  rw [norm,abs_lt] at h
  have lo : (-1 : ℤ) < N := by exact_mod_cast h.1
  have hi : N < 1 := by exact_mod_cast h.2
  have zero : N = 0 := by omega
  rw [zero,Int.cast_zero] at norm
  rcases mul_eq_zero.mp norm with done|c
  · exact done
  · by_cases hb : p.2=0
    · simpa [realValue,conjugate,hb] using c
    · exfalso
      apply ratio_irrational.ne_rational (p.1-p.2) p.2
      apply (eq_div_iff (by exact_mod_cast hb)).mpr
      unfold conjugate at c; push_cast; linarith

private def linearForm (v : ℤ × ℤ → ℝ) (P Q R : ℤ × ℤ) (y x : ℝ) :=
  v P*y-v Q*x-v R

/-- Clearing the common denominator of two partial sums gives a quadratic
integer, simultaneously in both real embeddings. -/
private theorem clear_denominator (s t : ℕ → Bool) (n : ℕ) (P Q R : ℤ × ℤ) :
    ∃ p : ℤ × ℤ,
      realValue p = denom n * linearForm realValue P Q R (partialValue t n) (partialValue s n) ∧
      conjugate p = denom n * linearForm conjugate P Q R (partialValue t n) (partialValue s n) := by
  obtain ⟨x,hx⟩ := numerator s n
  obtain ⟨y,hy⟩ := numerator t n
  refine ⟨(P.1*y-Q.1*x-R.1*denom n,P.2*y-Q.2*x-R.2*denom n),?_⟩
  simp [realValue,conjugate,linearForm,hx,hy]; constructor <;> ring

/-- An exact affine relation over the golden integers must already hold
at every sufficiently late pair of partial sums. -/
private theorem eventual_exact (s t : ℕ → Bool) (P Q R : ℤ × ℤ)
    (eq : realValue P * value t = realValue Q * value s + realValue R) :
    ∃ N : ℕ, ∀ n ≥ N,
      linearForm realValue P Q R (partialValue t n) (partialValue s n) = 0 := by
  let A := |realValue P| + |realValue Q|
  let B := |conjugate P| * value t + |conjugate Q| * value s + |conjugate R|
  obtain ⟨N,hN⟩ := exists_nat_gt (A*B)
  refine ⟨max N 3,fun n hn => ?_⟩
  let d : ℝ := denom n
  have hd : 1 ≤ d := by
    simp only [d,denom,Int.cast_pow,Int.cast_ofNat]
    exact one_le_pow₀ (by norm_num)
  have large : A*B < d := by
    apply hN.trans_le
    have nd : n ≤ 2^(n+1)! := (Nat.le_succ n).trans ((n+1).self_le_factorial.trans Nat.lt_two_pow_self.le)
    simp only [d,denom,Int.cast_pow,Int.cast_ofNat]
    exact_mod_cast (le_trans (le_max_left N 3) hn).trans nd
  have cube : d^3 ≤ d^(n+1) := pow_le_pow_right₀ hd (((le_max_right N 3).trans hn).trans (Nat.le_succ n))
  have err (v : ℕ → Bool) : 0 ≤ partialValue v n ∧ partialValue v n ≤ value v ∧
      value v - partialValue v n ≤ 1/d^3 := by
    obtain ⟨a,b,c⟩ := approximation v n
    exact ⟨a,sub_nonneg.mp b,c.le.trans (one_div_le_one_div_of_le (by positivity) cube)⟩
  let y := partialValue t n
  let x := partialValue s n
  have small : |linearForm realValue P Q R y x| ≤ A*(1/d^3) := by
    have e : linearForm realValue P Q R y x = realValue Q*(value s-x)-realValue P*(value t-y) := by
      unfold linearForm; linear_combination eq
    rw [e]
    apply (abs_sub ..).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr (err s).2.1),abs_of_nonneg (sub_nonneg.mpr (err t).2.1)]
    exact (add_le_add (mul_le_mul_of_nonneg_left (err s).2.2 (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (err t).2.2 (abs_nonneg _))).trans_eq (by dsimp [A]; ring)
  have bounded : |linearForm conjugate P Q R y x| ≤ B := by
    apply (abs_sub ..).trans
    dsimp only [B]; apply add_le_add _ le_rfl
    apply (abs_sub ..).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (err t).1,abs_of_nonneg (err s).1]
    exact add_le_add (mul_le_mul_of_nonneg_left (err t).2.1 (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (err s).2.1 (abs_nonneg _))
  obtain ⟨p,hp,hc⟩ := clear_denominator s t n P Q R
  change realValue p = d*_ at hp
  change conjugate p = d*_ at hc
  have pos : 0 < d := lt_of_lt_of_le zero_lt_one hd
  have norm : |realValue p * conjugate p| < 1 := by
    rw [hp,hc,abs_mul,abs_mul,abs_mul,abs_of_pos pos]
    calc
      _ ≤ (d*(A*(1/d^3))) * (d*B) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left small pos.le)
          (mul_le_mul_of_nonneg_left bounded pos.le) (by positivity)
          (mul_nonneg pos.le ((abs_nonneg _).trans small))
      _ = (A*B)/d := by field_simp
      _ < 1 := (div_lt_one pos).mpr large
  exact (mul_eq_zero.mp (hp.symm.trans (norm_gap p norm))).resolve_left pos.ne'

/-- Subtract two consecutive exact truncations at a late occurrence of any
chosen row. The common power of two cancels. -/
private theorem row_equation (s t : ℕ → Bool) (P Q R : ℤ × ℤ)
    (eq : realValue P * value t = realValue Q * value s + realValue R) (i : ℕ) :
    realValue P * (digit t (Nat.pair i 0) : ℝ) = realValue Q * (digit s (Nat.pair i 0) : ℝ) := by
  obtain ⟨N,exactFrom⟩ := eventual_exact s t P Q R eq
  let k := Nat.pair i (N+1)
  have hk : N < k := Nat.lt_succ_self N |>.trans_le (Nat.right_le_pair ..)
  have succ : k-1+1 = k := by omega
  have a := exactFrom (k-1) (by omega)
  have b := exactFrom k hk.le
  have add (v : ℕ → Bool) : partialValue v k = partialValue v (k-1) + term v k := by
    simp [partialValue,succ,sum_range_succ]
  rw [add t,add s] at b
  have e : realValue P * term t k = realValue Q * term s k := by
    unfold linearForm at a b; linear_combination b-a
  simp only [term,← mul_div_assoc,div_left_inj₀ (by positivity : (2 : ℝ)^(k+1)! ≠ 0)] at e
  simpa [digit,k] using e

private theorem coefficients_eq (s t : ℕ → Bool) (P Q R : ℤ × ℤ)
    (eq : realValue P * value t = realValue Q * value s + realValue R) :
    realValue P = realValue Q := by simpa [digit] using row_equation s t P Q R eq 0

private theorem recover_bits (s t : ℕ → Bool) (P Q R : ℤ × ℤ) (hp : realValue P ≠ 0)
    (eq : realValue P * value t = realValue Q * value s + realValue R) : s = t := by
  have h := coefficients_eq s t P Q R eq
  funext i
  have row := row_equation s t P Q R eq (i+1)
  cases hs : s i <;> cases ht : t i <;> simp_all [digit]

def weights : Labels := ![1,1,1,1,-4]
private def coefficient (w : Labels) (j : Index) : ℤ × ℤ := (w (j-1)+w (j+1),-w j)

private theorem weight_ne (j : Index) : realValue (coefficient weights j) ≠ 0 := by
  apply realValue_ne_zero
  fin_cases j <;> decide

/-- All five offsets lie on one explicitly specified line in the balanced hyperplane. -/
def offsets (s : ℕ → Bool) (j : Index) : ℝ := value s * weights j

theorem offsets_balanced (s : ℕ → Bool) : ∑ j, offsets s j = 0 := by
  simp [offsets,weights,Fin.sum_univ_succ]; ring

private theorem discrepancy_offsets (s : ℕ → Bool) (j : Index) :
    discrepancy (offsets s) j = realValue (coefficient weights j) * value s := by
  simp [discrepancy,offsets,realValue,coefficient]; ring

/-- The fixed row also excludes every triple crossing. In particular the
all-zero input still produces an ordinary regular grid. -/
theorem offsets_regular (s : ℕ → Bool) : Regular (offsets s) := by
  apply (regular_iff_discrepancy (offsets_balanced s)).mpr
  intro j a b h
  rw [discrepancy_offsets] at h
  apply weight_ne j
  have eq : realValue (coefficient weights j) * value s =
      realValue (0,0) * value s + realValue (a,b) := by simpa [realValue] using h
  simpa [realValue] using coefficients_eq s s _ _ _ eq

end BinaryPhase

/-- The balanced regular pentagrid with offsets `(x,x,x,x,-4x)` for the
factorial-place encoding `x = BinaryPhase.value s`. -/
def binaryPentagrid (s : ℕ → Bool) : GridParameter :=
  ⟨BinaryPhase.offsets s,BinaryPhase.offsets s,BinaryPhase.offsets_balanced s,
    BinaryPhase.offsets_balanced s,BinaryPhase.offsets_regular s⟩

open BinaryPhase in
/-- Distinct infinite binary sequences give noncongruent arrow-matched
tilings, even when reflections are allowed. -/
theorem binaryPentagrid_congruent_iff (s t : ℕ → Bool) :
    Congruent (binaryPentagrid s).rhombs (binaryPentagrid t).rhombs ↔ s = t := by
  constructor
  · intro congr
    obtain ⟨f,m,z,_,hz⟩ := (regular_congruent_iff _ _ (offsets_regular t)).mp congr
    let w (j : Index) := AxisFrame.sign f.neg (weights (f.back j))
    have move (j : Index) : f.offsets (offsets s) j = value s * w j := by
      cases e : f.neg <;> simp [AxisFrame.offsets,AxisFrame.sign,offsets,w,e]
    have h (j : Index) : value t * weights j = value s * w j + m j + projection z j := by
      simpa only [binaryPentagrid,move,offsets] using hz j
    apply recover_bits s t (coefficient weights 1) (coefficient w 1) (coefficient m 1) (weight_ne 1)
    simp only [realValue,coefficient,Int.cast_add,Int.cast_neg]
    linear_combination h (1-1) + h (1+1) - ratio*h 1 + Frame.proj_step z 1
  · rintro rfl
    apply (regular_congruent_iff _ _ (offsets_regular s)).mpr
    exact ⟨⟨0,false,false⟩,0,0,by simp,by simp [AxisFrame.offsets,AxisFrame.back,AxisFrame.sign,projection]⟩
end Gardner.Penrose.Inflation
