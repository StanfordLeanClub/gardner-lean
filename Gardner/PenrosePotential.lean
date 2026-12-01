module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A continuous convex primitive of the ceiling function. Its integer
supporting slopes are precisely the adjacent pentagrid strip indices. -/
@[expose] public section
noncomputable section
namespace Gardner.Penrose
open Filter
open scoped Topology

def G (x : ℝ) : ℝ :=
  let n : ℝ := ⌈x⌉
  n*x - n*(n-1)/2

theorem G_lower (x : ℝ) : x^2/2 + x/2 ≤ G x := by
  have h := Int.le_ceil x
  have h' := Int.ceil_lt_add_one x
  unfold G
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h'.le)]

theorem G_local_slope (x : ℝ) :
    ∀ᶠ y in 𝓝 x, ∃ k : ℤ, x ≤ (k:ℝ) ∧ (k:ℝ) ≤ x+1 ∧ G y - G x = (k:ℝ)*(y-x) := by
  let n : ℤ := ⌈x⌉
  have lo : (n:ℝ)-1 < x := by dsimp [n]; linarith [Int.ceil_lt_add_one x]
  have hi : x ≤ (n:ℝ) := Int.le_ceil x
  rcases eq_or_lt_of_le hi with eq | lt
  · filter_upwards [lt_mem_nhds lo, gt_mem_nhds (by linarith : x < (n:ℝ)+1)] with y hy hy'
    by_cases h : y ≤ (n:ℝ)
    · have ceilY := Int.ceil_eq_iff.mpr ⟨hy,h⟩
      refine ⟨n, hi, by linarith, ?_⟩
      unfold G; rw [ceilY]; change _ - ((n:ℝ)*x - n*(n-1)/2) = _; ring
    · have ceilY : ⌈y⌉ = n+1 := Int.ceil_eq_iff.mpr (by push_cast; constructor <;> linarith)
      refine ⟨n+1, by push_cast; linarith, by push_cast; linarith, ?_⟩
      unfold G
      rw [ceilY]
      change _ - ((n:ℝ)*x - n*(n-1)/2) = _
      push_cast
      rw [eq]
      ring
  · filter_upwards [lt_mem_nhds lo, gt_mem_nhds lt] with y hy hy'
    have ceilY := Int.ceil_eq_iff.mpr ⟨hy, hy'.le⟩
    refine ⟨n, hi, by linarith, ?_⟩
    unfold G; rw [ceilY]; change _ - ((n:ℝ)*x - n*(n-1)/2) = _; ring

theorem continuous_G : Continuous G := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (g := fun y : ℝ => (|x|+1)*|y-x|)
  · filter_upwards [G_local_slope x] with y hy
    obtain ⟨k, hlo, hhi, hs⟩ := hy
    rw [Real.dist_eq, hs, abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact abs_le.mpr ⟨by linarith [neg_le_abs x], by linarith [le_abs_self x]⟩
  · have h : ContinuousAt (fun y : ℝ => (|x|+1)*|y-x|) x :=
      continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).abs)
    have ht : Tendsto (fun y : ℝ => (|x|+1)*|y-x|) (𝓝 x) (𝓝 ((|x|+1)*|x-x|)) := h.tendsto
    simpa only [sub_self, abs_zero, mul_zero] using ht

private theorem line_below (k : ℤ) (y : ℝ) : (k:ℝ)*y-k*(k-1)/2 ≤ G y := by
  let m : ℤ := ⌈y⌉
  change _ ≤ (m:ℝ)*y-m*(m-1)/2
  obtain ⟨lower, upper⟩ : (m:ℝ)-1 < y ∧ y ≤ m := Int.ceil_eq_iff.mp rfl
  rcases lt_trichotomy k m with lt | eq | gt
  · have hk : (k:ℝ)+1 ≤ m := by exact_mod_cast Int.add_one_le_iff.mpr lt
    nlinarith [mul_nonneg (by linarith : 0 ≤ (m:ℝ)-k)
      (by linarith : 0 ≤ 2*y-((m:ℝ)+k-1))]
  · simp [eq]
  · have hk : (m:ℝ)+1 ≤ k := by exact_mod_cast Int.add_one_le_iff.mpr gt
    nlinarith [mul_nonneg (by linarith : 0 ≤ (k:ℝ)-m)
      (by linarith : 0 ≤ (m:ℝ)+k-1-2*y)]

theorem G_support {x : ℝ} {k : ℤ} (lo : x ≤ k) (hi : (k:ℝ) ≤ x+1) (y : ℝ) :
    (k:ℝ)*(y-x) ≤ G y - G x := by
  have hz := line_below k y
  have ce := Int.ceil_le.mpr lo
  rcases eq_or_lt_of_le ce with eq | lt
  · unfold G at *
    rw [eq]
    linarith
  · have hk : (⌈x⌉:ℝ)+1 ≤ k := by exact_mod_cast Int.add_one_le_iff.mpr lt
    have hx : x = (⌈x⌉:ℝ) := by linarith [Int.le_ceil x]
    have kx : (k:ℝ) = (⌈x⌉:ℝ)+1 := by linarith [Int.le_ceil x]
    change _ ≤ G y - ((⌈x⌉:ℝ)*x - (⌈x⌉:ℝ)*((⌈x⌉:ℝ)-1)/2)
    rw [kx] at hz ⊢
    nlinarith [congrArg (fun z : ℝ => z*((⌈x⌉:ℝ)+1)) hx]

end Gardner.Penrose
