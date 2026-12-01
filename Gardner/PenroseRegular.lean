module
public import Gardner.Penrose
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # An explicit regular pentagrid

Offsets congruent to one fifth modulo one give a pentagrid with no triple
crossing. The obstruction is algebraic: the trace of a primitive fifth
root cannot be rational, because its minimal polynomial has degree four.
-/
@[expose] public section
namespace Gardner.Penrose
noncomputable section
open Polynomial Complex
open scoped ComplexConjugate

def regularOffset (j : Index) : ℝ := if j = 4 then -4/5 else 1/5

theorem regularOffset_sum : ∑ j, regularOffset j = 0 := by
  norm_num [regularOffset, Fin.sum_univ_succ]

private theorem direction_add (i j : Index) :
    direction (i+j) = direction i * direction j := by
  simp only [direction, Fin.val_add, ← pow_add]
  exact (pow_eq_pow_mod _ primitive.pow_eq_one).symm

private theorem direction_neg (j : Index) : direction (-j) = conj (direction j) := by
  have hroot := Complex.norm_eq_one_of_pow_eq_one primitive.pow_eq_one (by decide)
  have hnorm : ‖direction j‖ = 1 := by simp [direction, norm_pow, hroot]
  apply mul_right_cancel₀ (show direction j ≠ 0 by
    intro e; simp [e] at hnorm)
  rw [← direction_add, neg_add_cancel, Complex.conj_mul', hnorm]
  simp [direction]

/-- The two outer projection coordinates of a three-term progression are
related to its middle coordinate by the trace of the step direction. -/
private theorem progression_projection (z : ℂ) (m d : Index) :
    projection z (m-d) + projection z (m+d) = (2*(direction d).re)*projection z m := by
  simp [projection, sub_eq_add_neg, direction_add, direction_neg, Complex.mul_re,
    Complex.mul_im]
  ring

private theorem no_integer_trace {u : ℂ} (hu : IsPrimitiveRoot u 5) (a b : ℤ) (ha : a ≠ 0) :
    (a:ℝ) * (2*u.re) ≠ b := by
  intro h
  let p : ℤ[X] := C a * X^2 - C b * X + C a
  have normU := Complex.norm_eq_one_of_pow_eq_one hu.pow_eq_one (by decide)
  have invU : conj u * u = 1 := by simp [Complex.conj_mul', normU]
  have traceU : (a:ℂ) * (u + conj u) = b := by
    rw [Complex.add_conj]
    exact_mod_cast h
  have hp : aeval u p = 0 := by
    simp only [p, map_add, map_sub, map_mul, map_pow, aeval_X, eq_intCast, map_intCast]
    linear_combination u * traceU - (a:ℂ) * invU
  have nonzero : p ≠ 0 := by
    intro hzero
    have e := congrArg (eval (0:ℤ)) hzero
    exact ha (by simpa [p] using e)
  have divides := (minpoly.isIntegrallyClosed_dvd_iff (hu.isIntegral (by decide)) p).mp hp
  rw [← cyclotomic_eq_minpoly hu (by decide)] at divides
  have deg := Polynomial.natDegree_le_of_dvd divides nonzero
  have bound : p.natDegree ≤ 2 := by dsimp [p]; compute_degree
  rw [natDegree_cyclotomic, show Nat.totient 5 = 4 by decide] at deg
  omega

/-- On a line, five times the projection is an integer congruent to four
modulo five. In particular the middle coordinate above cannot be zero. -/
private theorem scaled_projection {z : ℂ} {j : Index} (h : OnLine regularOffset z j) :
    ∃ a : ℤ, (a:ℝ) = 5 * projection z j ∧ a % 5 = 4 := by
  unfold OnLine at h
  by_cases eq : j = 4
  · subst j
    rw [show regularOffset 4 = -4/5 by simp [regularOffset]] at h
    refine ⟨5*(address regularOffset z 4)+4, ?_, by omega⟩
    push_cast
    change 5*(address regularOffset z 4 : ℝ)+4 = _
    linarith
  · rw [show regularOffset j = 1/5 by simp [regularOffset, eq]] at h
    refine ⟨5*(address regularOffset z j)-1, ?_, by omega⟩
    push_cast
    change projection z j + 1 / 5 = (address regularOffset z j : ℝ) at h
    linarith

private theorem three_indices : ∀ i j k : Index, i ≠ j → j ≠ k → k ≠ i →
    ∃ m d : Index, (d = 1 ∨ d = 2) ∧ ∀ l : Index, l = m-d ∨ l = m ∨ l = m+d →
      l = i ∨ l = j ∨ l = k := by decide +kernel

theorem regularOffset_no_triple (z : ℂ) (i j k : Index) (hij : i ≠ j)
    (hjk : j ≠ k) (hki : k ≠ i) :
    ¬(OnLine regularOffset z i ∧ OnLine regularOffset z j ∧ OnLine regularOffset z k) := by
  rintro ⟨hi,hj,hk⟩
  obtain ⟨m,d,hd,cover⟩ := three_indices i j k hij hjk hki
  have line (l : Index) (hl : l = m-d ∨ l = m ∨ l = m+d) : OnLine regularOffset z l := by
    rcases cover l hl with rfl|rfl|rfl <;> assumption
  obtain ⟨a,ha,ham⟩ := scaled_projection (line m (Or.inr (Or.inl rfl)))
  obtain ⟨b,hb,_⟩ := scaled_projection (line (m-d) (Or.inl rfl))
  obtain ⟨c,hc,_⟩ := scaled_projection (line (m+d) (Or.inr (Or.inr rfl)))
  have hdroot : IsPrimitiveRoot (direction d) 5 := by
    apply primitive.pow_of_coprime
    rcases hd with rfl|rfl <;> decide
  apply no_integer_trace hdroot a (b+c) (by omega)
  push_cast
  rw [ha,hb,hc]
  linarith [congrArg (5 * ·) (progression_projection z m d)]

/-- This explicit sum-zero regular pentagrid has no nonzero translation
period, even allowing a one-sided translation inclusion. -/
theorem regularOffset_aperiodic (t : ℂ)
    (h : ∀ x ∈ vertices regularOffset, x+t ∈ vertices regularOffset) : t = 0 :=
  no_translation_period _ t h

/-- An actual crossing of the first two line families. Together with
`crossing_rhomb` it supplies four dual vertices in this regular example. -/
theorem regularOffset_crossing :
    ∃ z, OnLine regularOffset z 0 ∧ OnLine regularOffset z 1 := by
  have him : root.im ≠ 0 := by
    intro h
    have he : conj root = root := by apply Complex.ext <;> simp [h]
    have hn := Complex.norm_eq_one_of_pow_eq_one primitive.pow_eq_one (by decide)
    have hsq : root^2 = 1 := by
      calc root^2 = conj root * root := by rw [he, sq]
           _ = 1 := by simp [Complex.conj_mul', hn]
    have impossible := primitive.pow_inj (show 2 < 5 by decide) (show 0 < 5 by decide)
      (hsq.trans (pow_zero root).symm)
    omega
  let z : ℂ := ⟨-1/5, (root.re-1)/(5*root.im)⟩
  have onzero (j : Index) (hz : projection z j + regularOffset j = 0) :
      OnLine regularOffset z j := by simp [OnLine,address,hz]
  refine ⟨z, onzero 0 ?_, onzero 1 ?_⟩
  · norm_num [projection,direction,regularOffset,z]
  · norm_num [projection,direction,regularOffset,z,Complex.mul_re]
    field_simp
    ring

end
end Gardner.Penrose
