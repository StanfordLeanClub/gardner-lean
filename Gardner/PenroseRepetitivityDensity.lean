module
public import Gardner.PenroseRepetitivity
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! Relative density of the set of translation occurrences of a finite pentagrid patch. -/
@[expose] public section
noncomputable section
namespace Gardner.Penrose.Inflation
open Set Gardner.Penrose.Bridge Gardner.Robinson

private def residual (γ : Index → ℝ) (z : ℂ) (j : Index) :=
  (address γ z j : ℝ) - (projection z j + γ j)

private theorem nearby_shift (γ : Index → ℝ) (ε : ℝ) (pos : 0 < ε) (h : ℤ) :
    ∃ R ≥ (0 : ℝ), ∀ z : ℂ, (∑ j, address γ z j) = h →
      ∃ v m, dist (errorVector v m) 0 < ε ∧ (∑ j, m j) = 0 ∧
        ‖evalLabel 0 m - dualVertex γ z‖ ≤ R := by
  classical
  let Z := {z : ℂ | (∑ j, address γ z j) = h}
  let S := residual γ '' Z
  have bounded : TotallyBounded S := by
    apply (isCompact_closedBall (0 : Index → ℝ) 1).totallyBounded.subset
    rintro _ ⟨z,_,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by norm_num)]
    intro j
    dsimp [residual,address]
    exact abs_le.mpr ⟨by linarith [Int.le_ceil (projection z j+γ j)],
      by linarith [Int.ceil_lt_add_one (projection z j+γ j)]⟩
  obtain ⟨t,sub,finite,cover⟩ := Metric.finite_approx_of_totallyBounded bounded ε pos
  choose q hq eq using fun j : t => sub j.property
  let := finite.fintype
  let R := ∑ j : t, ‖dualVertex γ (q j)‖
  refine ⟨R, Finset.sum_nonneg (fun _ _ => norm_nonneg _), ?_⟩
  intro z hz
  have near := cover (show residual γ z ∈ S from ⟨z,hz,rfl⟩)
  simp only [mem_iUnion] at near
  obtain ⟨p,hp,distZ⟩ := near
  let j : t := ⟨p,hp⟩
  let w := q j
  let m := address γ z - address γ w
  have e : errorVector (z-w) m = residual γ z - residual γ w := by
    funext l
    simp [errorVector,m,residual,projection,sub_mul]; ring
  have resid : residual γ w = p := eq j
  refine ⟨z-w,m,?_,?_,?_⟩
  · rw [e,dist_zero_right,← dist_eq_norm,resid]
    exact distZ
  · simp only [m, Pi.sub_apply, Finset.sum_sub_distrib,hz,show (∑ j,address γ w j) = h from hq j,sub_self]
  · have ev (a : ℂ) : evalLabel 0 (address γ a) = dualVertex γ a := by
      rw [← eval_address γ 0 a]; congr 1; funext l; simp [rotate]
    rw [evalLabel_sub,ev,ev,sub_right_comm,sub_self,zero_sub,norm_neg]
    exact Finset.single_le_sum (fun j _ => norm_nonneg (dualVertex γ (q j))) (Finset.mem_univ j)

private theorem near_lower_vertex {γ : Index → ℝ} (regular : Regular γ) (balanced : ∑ j, γ j = 0)
    (x : ℂ) : ∃ z, ((∑ j,address γ z j) = 1 ∨ (∑ j,address γ z j) = 2) ∧
      ‖dualVertex γ z - x‖ ≤ 2 := by
  obtain ⟨s,⟨z,i,j,ne,hi,hj,rfl⟩,hx⟩ := rhombsAt_cover γ x
  refine ⟨z,crossing_height regular balanced ne hi hj,?_⟩
  have unit (i : Index) : ‖direction i‖ = 1 := by
    simp [direction,norm_pow,primitive.norm'_eq_one (by decide)]
  have inc : corners γ z ⊆ Metric.closedBall (dualVertex γ z) 2 := by
    rw [crossing_shape regular ne hi hj]
    rintro y (rfl|rfl|rfl|rfl) <;>
      simp [Metric.mem_closedBall,dist_eq_norm,unit,add_assoc,show ‖direction i+direction j‖ ≤ 2 by
        linarith [norm_add_le (direction i) (direction j),unit i,unit j]]
  have ball := convexHull_min inc (convex_closedBall _ _) hx
  rw [norm_sub_rev]; simpa only [Metric.mem_closedBall,dist_eq_norm] using ball

/-- Every finite patch occurs under translations within a fixed distance
of every target displacement. The bound depends on the patch and the grid. -/
theorem patch_repetitive {γ : Index → ℝ} (regular : Regular γ) (balanced : ∑ j, γ j = 0)
    (P : List Tile) (hp : ∀ t ∈ P, InTriangulation regular t) :
    ∃ R > (0 : ℝ), ∀ x : ℂ, ∃ v : ℂ, ‖v-x‖ ≤ R ∧
      ∀ t ∈ P, InTriangulation regular (Plane.shifted t (point v)) := by
  obtain ⟨ε,pos,stable⟩ := stable_patch regular balanced P hp
  obtain ⟨R1,hr1,r1⟩ := nearby_shift γ ε pos 1
  obtain ⟨R2,hr2,r2⟩ := nearby_shift γ ε pos 2
  refine ⟨R1+R2+2,by linarith,?_⟩
  intro x
  obtain ⟨z,h,near⟩ := near_lower_vertex regular balanced x
  have use_shift {R : ℝ} (hR : R ≤ R1+R2) (earns : ∃ v m, dist (errorVector v m) 0 < ε ∧
      (∑ j,m j) = 0 ∧ ‖evalLabel 0 m - dualVertex γ z‖ ≤ R) :
      ∃ v : ℂ, ‖v-x‖ ≤ R1+R2+2 ∧ ∀ t ∈ P, InTriangulation regular (Plane.shifted t (point v)) := by
    obtain ⟨v,m,he,hm,hbound⟩ := earns
    exact ⟨_,(norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (by linarith),stable v m he hm⟩
  rcases h with h|h
  · exact use_shift (by linarith : R1 ≤ R1+R2) (r1 z h)
  · exact use_shift (by linarith : R2 ≤ R1+R2) (r2 z h)

end Gardner.Penrose.Inflation
