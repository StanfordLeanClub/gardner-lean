module
public import Gardner.PenroseBridgeGeometry
import Mathlib.Data.Pi.Interval

/-! A bounded physical neighborhood meets finitely many pentagrid triangles. -/
@[expose] public section
noncomputable section
namespace Gardner.Penrose.Bridge
open Set Polynomial Gardner.Robinson

private theorem vertex_error (γ : Index → ℝ) (z : ℂ) :
    ‖dualVertex γ z - (5/2 : ℝ) • z‖ ≤ ∑ j, (|γ j|+1) := by
  have decomp : (∑ j, projection z j • direction j) = (5/2 : ℝ) • z := by
    have eq := congrArg (fun w : ℂ => (1/2 : ℝ) • w) (reconstruction z)
    simpa only [Finset.smul_sum, smul_smul, ← mul_assoc, show (1/2:ℝ)*2 = 1 by norm_num,
      one_mul, show (1/2:ℝ)*5 = 5/2 by ring] using eq
  rw [← decomp]
  have first : dualVertex γ z = ∑ j, (address γ z j : ℝ) • direction j := by
    simp [dualVertex,code,direction,Complex.real_smul,eq_intCast]
  rw [first, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have un : ‖direction j‖ = 1 := by simp [direction,norm_pow,primitive.norm'_eq_one (by decide)]
  rw [← sub_smul,norm_smul,un,mul_one,Real.norm_eq_abs]
  apply abs_le.mpr
  have lo := Int.le_ceil (projection z j+γ j)
  have hi := Int.ceil_lt_add_one (projection z j+γ j)
  unfold address
  constructor <;> linarith [abs_nonneg (γ j), le_abs_self (γ j), neg_le_abs (γ j)]

/-- Uniform finiteness as the grid phase varies in a bounded set. -/
theorem bounded_labels (R C : ℝ) :
    {k | ∃ γ : Index → ℝ, (∑ j, (|γ j|+1)) ≤ C ∧ ∃ z, ‖dualVertex γ z‖ ≤ R ∧ k = address γ z}.Finite := by
  have upper {γ : Index → ℝ} (bound : (∑ j, (|γ j|+1)) ≤ C) {z : ℂ}
      (hz : ‖dualVertex γ z‖ ≤ R) : ‖z‖ ≤ R+C := by
    have h := norm_sub_le (dualVertex γ z) (dualVertex γ z - (5/2:ℝ) • z)
    rw [sub_sub_cancel, norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0 ≤ (5/2:ℝ))] at h
    linarith [vertex_error γ z,norm_nonneg z]
  let B := ⌈R+C+C+1⌉
  refine (Set.finite_Icc (fun _ : Index => -B) (fun _ : Index => B)).subset ?_
  rintro k ⟨γ,bound,z,hz,rfl⟩
  have proj (j : Index) : |projection z j| ≤ ‖z‖ := by
    have h := Complex.abs_re_le_norm (z*star (direction j))
    simpa [projection,norm_mul,direction,norm_pow,primitive.norm'_eq_one (by decide)] using h
  have bound (j : Index) : |(address γ z j : ℝ)| ≤ (B : ℝ) := by
    have c : |γ j|+1 ≤ C := (Finset.single_le_sum (fun i _ => by positivity : ∀ i ∈ Finset.univ, 0 ≤ |γ i|+1)
      (Finset.mem_univ j)).trans bound
    have hp := abs_le.mp (proj j)
    have uh := upper bound hz
    have ub := Int.le_ceil (R+C+C+1)
    have lo := Int.le_ceil (projection z j+γ j)
    have hi := Int.ceil_lt_add_one (projection z j+γ j)
    dsimp [B,address]
    exact abs_le.mpr ⟨by linarith [le_abs_self (γ j),neg_le_abs (γ j),norm_nonneg z],
      by linarith [le_abs_self (γ j)]⟩
  exact ⟨fun j => by exact_mod_cast (abs_le.mp (bound j)).1,
    fun j => by exact_mod_cast (abs_le.mp (bound j)).2⟩

/-- The physical lower vertex of a rhomb is at distance at most two from every point in it. -/
theorem inside_bound {γ : Index → ℝ} (regular : Regular γ) {z x : ℂ}
    {i j : Index} (ne : i ≠ j) (hi : OnLine γ z i) (hj : OnLine γ z j)
    (hx : x ∈ convexHull ℝ (corners γ z)) : ‖dualVertex γ z - x‖ ≤ 2 := by
  have unit (i : Index) : ‖direction i‖ = 1 := by
    simp [direction,norm_pow,primitive.norm'_eq_one (by decide)]
  have sub : corners γ z ⊆ Metric.closedBall (dualVertex γ z) 2 := by
    rw [crossing_shape regular ne hi hj]
    rintro y (rfl|rfl|rfl|rfl) <;>
      simp [Metric.mem_closedBall,dist_eq_norm,unit,add_assoc,show ‖direction i+direction j‖ ≤ 2 by
        linarith [norm_add_le (direction i) (direction j),unit i,unit j]]
  rw [norm_sub_rev]
  simpa only [Metric.mem_closedBall,dist_eq_norm] using convexHull_min sub (convex_closedBall _ _) hx

theorem finite_rhombs_meeting_uniform (R C : ℝ) :
    {s | ∃ γ : Index → ℝ, (∑ j, (|γ j|+1)) ≤ C ∧ Regular γ ∧
      RhombAt γ s ∧ (convexHull ℝ s ∩ Metric.closedBall 0 R).Nonempty}.Finite := by
  let region (i j : Index) (k : Index → ℤ) :=
    fourCorners (aeval root (code k)) (direction i) (direction j)
  have bound := Set.finite_iUnion (fun i : Index => Set.finite_iUnion
    (fun j : Index => (bounded_labels (R+2) C).image (region i j)))
  apply bound.subset
  rintro s ⟨γ,boundC,regular,⟨z,i,j,ne,hi,hj,rfl⟩,x,hx,hR⟩
  have close := inside_bound regular ne hi hj hx
  have normx : ‖x‖ ≤ R := by simpa using hR
  have hdual := norm_add_le (dualVertex γ z - x) x
  rw [sub_add_cancel] at hdual
  exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,_,⟨γ,boundC,z,by linarith,rfl⟩,(crossing_shape regular ne hi hj).symm⟩⟩

theorem finite_rhombs_meeting {γ : Index → ℝ} (regular : Regular γ) (R : ℝ) :
    {s | RhombAt γ s ∧ (convexHull ℝ s ∩ Metric.closedBall 0 R).Nonempty}.Finite :=
  (finite_rhombs_meeting_uniform R (∑ j, (|γ j|+1))).subset fun _ h => ⟨γ,le_rfl,regular,h⟩

theorem finite_tiles_meeting {γ : Index → ℝ} (regular : Regular γ) (R : ℝ) :
    {t | InTriangulation regular t ∧ (convexHull ℝ (cornersOf t) ∩ Metric.closedBall 0 R).Nonempty}.Finite := by
  classical
  let candidates (s : Set ℂ) := if h : RhombAt γ s then Set.range ((frameAt regular h).half) else ∅
  have fin (s : Set ℂ) : (candidates s).Finite := by dsimp [candidates]; split <;> simp
  refine ((finite_rhombs_meeting regular R).biUnion (fun s _ => fin s)).subset ?_
  rintro t ⟨⟨s,hs,i,rfl⟩,x,hx,hR⟩
  have sub : cornersOf ((frameAt regular hs).half i) ⊆ s := by
    conv_rhs => rw [← corners_halves (frameAt regular hs)]
    cases i
    · exact subset_union_left
    · exact subset_union_right
  refine mem_iUnion.mpr ⟨s, mem_iUnion.mpr ⟨⟨hs,x,convexHull_mono sub hx,hR⟩,?_⟩⟩
  simp only [candidates,dite_eq_left hs]
  exact ⟨i,rfl⟩

end Gardner.Penrose.Bridge
