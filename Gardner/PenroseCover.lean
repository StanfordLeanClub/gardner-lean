module
public import Gardner.PenroseCells
public import Gardner.PenroseEnergy
import Mathlib.Tactic.Linarith

/-! Each grid line contributes one slope jump to the convex potential.
Its supporting slopes fill the dual cells. -/

@[expose] public section
noncomputable section
namespace Gardner.Penrose
open Polynomial Complex Set Filter
open scoped Topology InnerProductSpace

private theorem slope_inner (k : Index → ℤ) (v : ℂ) :
    ⟪(aeval root) (code k), v⟫_ℝ = ∑ j, (k j : ℝ) * projection v j := by
  have rep : aeval root (code k) = ∑ j, (k j : ℝ) • direction j := by
    simp [code, direction, Complex.real_smul]
  rw [rep, sum_inner]
  simp only [real_inner_smul_left, projection, Complex.inner]

private theorem energy_secant (γ : Index → ℝ) (z v : ℂ) :
    ∀ᶠ r : ℝ in 𝓝 0, ∃ p ∈ corners γ z, energy γ (z+r•v) - energy γ z = r*⟪p,v⟫_ℝ := by
  have affine (r : ℝ) (j : Index) :
      projection (z+r•v) j = projection z j + r*projection v j := by
    simp only [projection, ← Complex.inner, inner_add_right, real_inner_smul_right]
  have all := Filter.eventually_all.mpr fun j : Index =>
    (show Tendsto (fun r : ℝ => projection z j + r*projection v j + γ j)
      (𝓝 0) (𝓝 (projection z j + γ j)) by
        have cont : Continuous (fun r : ℝ => projection z j + r*projection v j + γ j) :=
          (continuous_const.add (continuous_id.mul continuous_const)).add continuous_const
        simpa using cont.continuousAt (x := 0) |>.tendsto).eventually
      (G_local_slope (projection z j + γ j))
  filter_upwards [all] with r hr
  choose k low high diff using hr
  refine ⟨_, ⟨k, fun j => ⟨low j, high j⟩, rfl⟩, ?_⟩
  rw [slope_inner, energy, energy, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [affine, diff j]
  ring

theorem cells_cover (γ : Index → ℝ) (p : ℂ) : ∃ z, p ∈ cell γ z := by
  obtain ⟨z, hz⟩ := exists_minimum γ p
  exact ⟨z, mem_cell_of_minimum hz (energy_secant γ z)⟩

private theorem energy_support (γ : Index → ℝ) (z p : ℂ) (hp : p ∈ corners γ z) (y : ℂ) :
    ⟪p,y-z⟫_ℝ ≤ energy γ y - energy γ z := by
  obtain ⟨k, hk, rfl⟩ := hp
  rw [slope_inner, energy, energy, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro j _
  have h := G_support (x := projection z j + γ j) (k := k j) (hk j).1 (hk j).2
    (projection y j + γ j)
  simp only [projection, ← Complex.inner, inner_sub_right] at h ⊢
  linarith only [h]

theorem cells_separate (γ : Index → ℝ) {z w : ℂ} (hne : z ≠ w) :
    Disjoint (interior (cell γ z)) (interior (cell γ w)) :=
  cells_disjoint_interiors (energy_support γ) hne

end Gardner.Penrose
