module

public import Gardner.Penrose
public import Gardner.PenrosePotential
public import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The five directions form a tight frame. The sum of their one-dimensional
potentials has quadratic growth, so every linear tilt attains a minimum. -/
@[expose] public section
noncomputable section
namespace Gardner.Penrose
open Complex Set
open scoped InnerProductSpace ComplexConjugate

def energy (γ : Index → ℝ) (z : ℂ) : ℝ := ∑ j, G (projection z j + γ j)

theorem continuous_energy (γ : Index → ℝ) : Continuous (energy γ) := by
  apply continuous_finsetSum
  intro j _
  apply continuous_G.comp
  exact (Complex.continuous_re.comp (continuous_id.mul continuous_const)).add continuous_const

/-- Twice the sum of the orthogonal projections onto the five axes is five
times the original vector. The second Fourier mode vanishes. -/
private theorem reconstruction (z : ℂ) :
    ∑ j : Index, (2 * projection z j) • direction j = (5 : ℝ) • z := by
  have hn := Complex.norm_eq_one_of_pow_eq_one primitive.pow_eq_one (by decide)
  have hs : ∑ j : Index, (root^2)^j.val = 0 := by
    rw [Fin.sum_univ_eq_sum_range]
    exact (primitive.pow_of_coprime 2 (by decide)).geom_sum_eq_zero (by decide)
  have step (j : Index) :
      (2 * projection z j) • direction j = z + conj z * (root^2)^j.val := by
    have hu : conj (direction j) * direction j = 1 := by
      rw [Complex.conj_mul']
      simp [direction, norm_pow, hn]
    have hx := Complex.add_conj (z * conj (direction j))
    simp only [map_mul, conj_conj] at hx
    push_cast at hx
    rw [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat, projection, ← hx,
      add_mul, mul_assoc, hu, mul_one, mul_assoc]
    rw [direction, ← mul_pow, ← sq]
  simp_rw [step, Finset.sum_add_distrib, ← Finset.mul_sum, hs]
  simp [Complex.real_smul]

theorem projection_squares (z : ℂ) :
    2 * ∑ j : Index, (projection z j)^2 = 5 * ‖z‖^2 := by
  have e := congrArg (fun u : ℂ => ⟪u,z⟫_ℝ) (reconstruction z)
  simp only [sum_inner, real_inner_smul_left, real_inner_self_eq_norm_sq] at e
  change (∑ j : Index, 2 * projection z j * projection z j) = _ at e
  simpa only [sq, ← mul_assoc, Finset.mul_sum] using e

theorem exists_minimum (γ : Index → ℝ) (t : ℂ) :
    ∃ z : ℂ, ∀ y, energy γ z - ⟪t,z⟫_ℝ ≤ energy γ y - ⟪t,y⟫_ℝ := by
  let f (z : ℂ) := energy γ z - ⟪t,z⟫_ℝ
  let C (j : Index) := (γ j)^2/2 + γ j/2 + 1/4
  have lower (y : ℂ) : (∑ j : Index, (projection y j)^2)/4 - ∑ j, C j ≤ energy γ y := by
    have h (j : Index) : (projection y j)^2/4 - C j ≤ G (projection y j + γ j) := by
      dsimp [C]
      nlinarith [G_lower (projection y j + γ j), sq_nonneg (projection y j/2 + γ j + 1/2)]
    simpa only [energy, Finset.sum_sub_distrib, Finset.sum_div] using
      Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)
  have bound (y : ℂ) : ‖y‖ ≤ f y + ∑ j, C j + (‖t‖ + 1)^2 := by
    change ‖y‖ ≤ energy γ y - ⟪t,y⟫_ℝ + ∑ j, C j + (‖t‖ + 1)^2
    nlinarith [lower y, projection_squares y, real_inner_le_norm t y,
      sq_nonneg (‖y‖/2 - (‖t‖+1)), sq_nonneg ‖y‖]
  let R := f 0 + ∑ j, C j + (‖t‖ + 1)^2
  have zero_mem : (0 : ℂ) ∈ Metric.closedBall 0 R := by
    simpa [Metric.mem_closedBall, R] using bound 0
  have cont : Continuous f := (continuous_energy γ).sub (continuous_const.inner continuous_id)
  obtain ⟨z, _, hz⟩ := (isCompact_closedBall (0 : ℂ) R).exists_isMinOn
    ⟨0, zero_mem⟩ cont.continuousOn
  refine ⟨z, fun y => ?_⟩
  by_cases hy : y ∈ Metric.closedBall 0 R
  · exact hz hy
  · have outside : R < ‖y‖ := by simpa [Metric.mem_closedBall] using hy
    exact (hz zero_mem).trans (by dsimp [R] at outside; linarith [bound y] : f 0 ≤ f y)

end Gardner.Penrose
