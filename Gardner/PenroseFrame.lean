module
public import Gardner.PenroseBridge
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-! Two adjacent grid projections determine the other three. -/
@[expose] public section
noncomputable section
namespace Gardner.Penrose.Frame
open Gardner.Robinson Complex
open scoped ComplexConjugate

def coordinates (X Y : ℝ) : Fin 5 → ℝ :=
  ![X, Y, ratio*Y-X, -ratio*(X+Y), ratio*X-Y]

private theorem dir_add (i j : Index) :
    direction (i+j) = direction i * direction j := by
  simp only [direction, Fin.val_add, ← pow_add]
  exact (pow_eq_pow_mod _ primitive.pow_eq_one).symm

private theorem dir_unit (i : Index) : conj (direction i) * direction i = 1 := by
  rw [Complex.conj_mul']
  simp [direction, norm_pow, primitive.norm'_eq_one (by decide)]

private theorem dir_one : direction 1 = root := by simp [direction]

private theorem trace_root : root + conj root = (ratio : ℂ) := by
  rw [Complex.add_conj, Bridge.root_re]
  push_cast
  ring

private theorem dir_step (i : Index) :
    direction (i+1) + direction (i-1) = (ratio : ℂ) * direction i := by
  have inv : direction (-1) = conj root := by
    apply mul_right_cancel₀ (primitive.ne_zero (by decide))
    rw [← dir_one]
    rw [← dir_add, neg_add_cancel, dir_unit]
    rfl
  rw [dir_add, sub_eq_add_neg, dir_add, inv]
  rw [dir_one]
  rw [← mul_add, trace_root, mul_comm]

theorem triple_direction (i : Index) :
    direction (i-1) + direction i + direction (i+1) = (Real.goldenRatio : ℂ) * direction i := by
  have hp : (Real.goldenRatio : ℂ) = ratio + 1 := by unfold ratio; push_cast; ring
  rw [hp]
  linear_combination dir_step i

theorem proj_step (z : ℂ) (i : Index) :
    projection z (i+1) + projection z (i-1) = ratio * projection z i := by
  have h := congrArg (fun u : ℂ => (z * conj u).re) (dir_step i)
  simp only [map_add, map_mul, conj_ofReal, mul_add, add_re] at h
  unfold projection
  rw [h, mul_left_comm z (ratio : ℂ)]
  simp

theorem projection_eq (z : ℂ) (base l : Index) :
    projection z (base+l) = coordinates (projection z base) (projection z (base+1)) l := by
  let X := projection z base
  let Y := projection z (base+1)
  have recur (j : Index) : projection z (base+(j+1)) + projection z (base+(j-1)) =
      ratio * projection z (base+j) := by
    simpa only [add_assoc, add_sub_assoc] using proj_step z (base+j)
  have second : projection z (base+2) = ratio*Y-X := by
    have h := recur 1
    change projection z (base+2) + projection z (base+0) = ratio*Y at h
    simpa [X] using eq_sub_of_add_eq h
  have third : projection z (base+3) = -ratio*(X+Y) := by
    have h := recur 2
    change projection z (base+3) + Y = ratio * projection z (base+2) at h
    rw [second] at h
    linear_combination h + Y * ratio_sq
  have fourth : projection z (base+4) = ratio*X-Y := by
    have h := recur 0
    change Y + projection z (base+4) = ratio * projection z (base+0) at h
    rw [add_zero] at h
    dsimp [X]
    linarith
  fin_cases l
  · simp [coordinates]
  · rfl
  · exact second
  · exact third
  · exact fourth

private theorem root_im_ne : root.im ≠ 0 := by
  intro h
  have norm : Complex.normSq root = 1 := by
    rw [Complex.normSq_eq_norm_sq, primitive.norm'_eq_one (by decide)]; norm_num
  rw [Complex.normSq_apply, h, Bridge.root_re] at norm
  nlinarith [ratio_lt_one,ratio_pos,ratio_sq]

/-- Every pair of real adjacent projection coordinates is realized by a
point, for any cyclic choice of the first normal. -/
theorem realize (base : Index) (X Y : ℝ) :
    ∃ z, ∀ l : Index, projection z (base+l) = coordinates X Y l := by
  let q : ℂ := ⟨X, (Y-X*root.re)/root.im⟩
  let z := q * direction base
  have h (j : Index) : projection z (base+j) = projection q j := by
    unfold projection z
    rw [dir_add, map_mul]
    congr 1
    calc
      q * direction base * (conj (direction base) * conj (direction j)) =
        q * (conj (direction base) * direction base) * conj (direction j) := by ring
      _ = _ := by rw [dir_unit, mul_one]
  have hx : projection z base = X := by
    simpa [projection, direction, q] using h 0
  have hy : projection z (base+1) = Y := by
    rw [h]
    unfold projection; rw [dir_one]
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    change X*root.re - ((Y-X*root.re)/root.im) * -root.im = Y
    field_simp [root_im_ne]
    ring
  exact ⟨z,fun l => (projection_eq z base l).trans (by rw [hx,hy])⟩

end Gardner.Penrose.Frame
