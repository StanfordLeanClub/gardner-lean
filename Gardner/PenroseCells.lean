module
public import Gardner.Penrose
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith

/-! Dual cells of the pentagrid and a variational criterion for plane coverage. -/

@[expose] public section
noncomputable section
namespace Gardner.Penrose
open Polynomial Complex Set Filter
open scoped Topology InnerProductSpace

def corners (γ : Index → ℝ) (z : ℂ) : Set ℂ :=
  (fun k : Index → ℤ => aeval root (code k)) '' {k | MeshAt γ z k}

def cell (γ : Index → ℝ) (z : ℂ) : Set ℂ := convexHull ℝ (corners γ z)

theorem finite_corners (γ : Index → ℝ) (z : ℂ) : (corners γ z).Finite := by
  apply Set.Finite.image
  let label (bits : Index → Bool) (j : Index) := address γ z j + if bits j then 1 else 0
  apply (Set.finite_range label).subset
  intro k hk
  change MeshAt γ z k at hk
  refine ⟨fun j => decide (address γ z j < k j), funext fun j => ?_⟩
  have low : address γ z j ≤ k j := Int.ceil_le.mpr (hk j).1
  have h := (hk j).2
  have b := Int.le_ceil (projection z j + γ j)
  have hi : k j ≤ address γ z j + 1 := by
    change k j ≤ ⌈projection z j + γ j⌉ + 1
    exact_mod_cast (by linarith : (k j : ℝ) ≤ (⌈projection z j + γ j⌉ : ℤ) + (1 : ℝ))
  simp only [label, decide_eq_true_eq]
  split <;> omega

/-- A global minimum of the tilted potential places the target in the dual cell,
provided each local directional increment is realized by a corner slope. -/
theorem mem_cell_of_minimum {γ : Index → ℝ} {E : ℂ → ℝ} {z t : ℂ}
    (minimum : ∀ y, E z - ⟪t,z⟫_ℝ ≤ E y - ⟪t,y⟫_ℝ)
    (secant : ∀ v : ℂ, ∀ᶠ r : ℝ in 𝓝 0, ∃ p ∈ corners γ z,
      E (z+r•v) - E z = r*⟪p,v⟫_ℝ) : t ∈ cell γ z := by
  by_contra miss
  obtain ⟨L, c, below, above⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (corners γ z)) ((finite_corners γ z).isCompact_convexHull ℝ).isClosed miss
  let v := (InnerProductSpace.toDual ℝ ℂ).symm L
  have inner_v (p : ℂ) : ⟪p,v⟫_ℝ = L p := (real_inner_comm ..).trans InnerProductSpace.toDual_symm_apply
  have right := (secant v).filter_mono (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  have positive : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, p, hp, he⟩ := (positive.and right).exists
  have hs := minimum (z+r•v)
  rw [inner_add_right, real_inner_smul_right, inner_v] at hs
  rw [inner_v] at he
  have lt := mul_lt_mul_of_pos_left ((below p (subset_convexHull ℝ _ hp)).trans above) hr
  linarith

theorem cells_disjoint_interiors {γ : Index → ℝ} {E : ℂ → ℝ}
    (supports : ∀ z p, p ∈ corners γ z → ∀ y, ⟪p,y-z⟫_ℝ ≤ E y - E z)
    {z w : ℂ} (hne : z ≠ w) : Disjoint (interior (cell γ z)) (interior (cell γ w)) := by
  have hull (a b p : ℂ) (hp : p ∈ cell γ a) : ⟪p,b-a⟫_ℝ ≤ E b - E a := by
    apply convexHull_min (fun q hq => supports a q hq b) (convex_halfSpace_le
      (show IsLinearMap ℝ (fun q : ℂ => ⟪q,b-a⟫_ℝ) from
        ⟨fun x y => inner_add_left .., fun c x => real_inner_smul_left ..⟩) _) hp
  rw [Set.disjoint_left]
  intro p hp hq
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  let d := w-z
  have hd : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  let ε := r / (2 * ‖d‖)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have near : p + ε • d ∈ Metric.ball p r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le]
    dsimp [ε]
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hd.ne']
    linarith
  have h₁ := hull z w _ (hb near)
  have h₂ := hull w z _ (interior_subset hq)
  change ⟪p + ε • d,d⟫_ℝ ≤ _ at h₁
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at h₁
  rw [show z-w = -d by simp [d], inner_neg_right] at h₂
  linarith [mul_pos hε (sq_pos_of_pos hd)]

end Gardner.Penrose
