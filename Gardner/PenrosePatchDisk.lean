module
public import Gardner.PenrosePatch

/-! Large disks in images of the nested Robinson supertiles. -/
@[expose] public section
noncomputable section
namespace Gardner.Penrose.Inflation
open Set Gardner.Robinson Bridge Plane
open scoped Pointwise

def Similarity.act (g : Similarity) (z : ℂ) := g.factor * reflect g.mirror z + g.origin

private theorem reflect_sub (m : Bool) (z w : ℂ) : reflect m (z-w) = reflect m z - reflect m w := by
  cases m <;> simp [reflect]

private theorem reflect_norm (m : Bool) (z : ℂ) : ‖reflect m z‖ = ‖z‖ := by cases m <;> simp [reflect]

theorem Similarity.dist (g : Similarity) (z w : ℂ) : dist (g.act z) (g.act w) = ‖g.factor‖ * dist z w := by
  simp only [dist_eq_norm,Similarity.act,add_sub_add_right_eq_sub,← mul_sub,← reflect_sub,norm_mul,reflect_norm]

theorem Similarity.surjective (g : Similarity) : Function.Surjective g.act := by
  intro z
  refine ⟨reflect g.mirror ((z-g.origin)/g.factor),?_⟩
  cases h : g.mirror <;> simp [Similarity.act,reflect,h,mul_div_cancel₀ _ g.factor_ne]

theorem Similarity.hull (g : Similarity) (t : Tile) :
    g.act '' convexHull ℝ (cornersOf t) = convexHull ℝ (cornersOf (mapTriangle g.map t)) := by
  let L : ℂ →ₗ[ℝ] ℂ := {
    toFun z := g.factor * reflect g.mirror z
    map_add' a b := by cases h : g.mirror <;> simp [reflect,mul_add]
    map_smul' r z := by cases h : g.mirror <;> simp [reflect,Complex.real_smul,mul_left_comm] }
  let A := (AffineEquiv.constVAdd ℝ ℂ g.origin).toAffineMap.comp L.toAffineMap
  have eq : g.act = A := funext fun z => add_comm ..
  rw [eq,A.image_convexHull]
  congr 1
  rw [← eq]
  simp [mapTriangle,cornersOf,Similarity.act,Similarity.map]

private theorem seed_mem (n : ℕ) : supertile 0 ∈ patch n := by
  induction n with
  | zero => simp [patch,iterations]
  | succ n ih => exact patch_nested n ih

private theorem seed_factor {γ : Index → ℝ} {reg : Regular γ} {n : ℕ} {g : Similarity}
    (all : ∀ t ∈ patch n, InTriangulation reg (mapTriangle g.map t)) :
    ‖g.factor‖ * ‖coord (supertile 0).b - coord (supertile 0).a‖ = 1 := by
  let t := supertile 0
  let u := mapTriangle g.map t
  have h := (triangle_shape reg (all _ (seed_mem n))).2.1
  have en (a b : Point) : ‖coord b-coord a‖^2 = distanceSq a b := by
    rw [← Complex.normSq_eq_norm_sq]; simp [Complex.normSq_apply,coord,distanceSq]; ring
  have eqn := en u.a u.b
  rw [h] at eqn
  have one : ‖coord u.b - coord u.a‖ = 1 := by nlinarith [norm_nonneg (coord u.b-coord u.a)]
  rw [← dist_eq_norm] at one
  change dist (g.act (coord t.b)) (g.act (coord t.a)) = 1 at one
  rwa [g.dist,dist_eq_norm] at one

private theorem scaled_hull (n : ℕ) :
    convexHull ℝ (cornersOf (supertile n)) =
    (growth^n) • convexHull ℝ (cornersOf (supertile 0)) := by
  rw [← convexHull_smul]
  congr 1
  have ha : coord (supertile n).a = growth^n • coord (supertile 0).a := by
    apply Complex.ext <;> simp [supertile,thickAt,coord] <;> simp only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im] <;> simp [mul_comm]
  have hb : coord (supertile n).b = growth^n • coord (supertile 0).b := by
    apply Complex.ext <;> simp [supertile,thickAt,coord] <;> simp only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im] <;> simp [mul_comm]
  have hc : coord (supertile n).c = growth^n • coord (supertile 0).c := by
    apply Complex.ext <;> simp [supertile,thickAt,coord] <;> simp only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im] <;> simp [mul_comm]
  simp only [cornersOf,ha,hb,hc,Set.smul_set_insert,Set.smul_set_singleton]

/-- Some finite patch of the Robinson plane embedded in the grid covers
a disk of any prescribed radius. All its tiles belong to the one patch. -/
theorem embedded_disk {γ : Index → ℝ} (reg : Regular γ) (bal : ∑ j, γ j = 0) (R : ℝ) :
    ∃ (n : ℕ) (g : Similarity) (c : ℂ),
      (∀ t ∈ patch n, InTriangulation reg (mapTriangle g.map t)) ∧
      ∀ z ∈ Metric.ball c R, ∃ t ∈ patch n, z ∈ convexHull ℝ (cornersOf (mapTriangle g.map t)) := by
  let seed := supertile 0
  have hs := shape_thickAt (growth^0) (by simp)
  have origin : (0 : ℂ) ∈ interior (convexHull ℝ (cornersOf seed)) :=
    (interior_iff_inside hs 0).mpr (origin_inside 0)
  obtain ⟨r,hr,ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp origin)
  let D := ‖coord seed.b - coord seed.a‖
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (R*D/r) growth_gt
  have scale : 0 < growth^n := pow_pos (zero_lt_one.trans growth_gt) n
  obtain ⟨g,all⟩ := supertile_occurs (shape_thickAt _ scale) (4*n) reg bal
  have factor := seed_factor (n := n) (g := g) all
  change ‖g.factor‖ * D = 1 at factor
  have hD : 0 < D := by
    apply lt_of_le_of_ne (norm_nonneg _)
    intro h; change 0 = D at h; rw [← h,mul_zero] at factor; norm_num at factor
  refine ⟨n,g,g.act 0,all,?_⟩
  intro z hz
  obtain ⟨u,rfl⟩ := g.surjective z
  rw [Metric.mem_ball,g.dist,dist_zero_right] at hz
  have small : ‖u‖ < growth^n * r := by
    have ineq := mul_lt_mul_of_pos_right hz hD
    rw [mul_right_comm, factor,one_mul] at ineq
    linarith [(div_lt_iff₀ hr).mp hn]
  have inside : (growth^n)⁻¹ • u ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_pos.mpr scale).le,
      inv_mul_lt_iff₀ scale]
    exact small
  have big : u ∈ convexHull ℝ (cornersOf (supertile n)) := by
    rw [scaled_hull]
    exact ⟨_,ball inside,by change growth^n • ((growth^n)⁻¹ • u) = u; rw [smul_smul,mul_inv_cancel₀ scale.ne',one_smul]⟩
  have start := (hull_iff_contains (shape_thickAt _ scale) u).mp big
  obtain ⟨t,ht,hp⟩ := (iterations_cover [supertile n] (4*n) (point u)).mpr
    ⟨_,List.mem_singleton_self _,start⟩
  refine ⟨t,ht,?_⟩
  rw [← g.hull]
  exact ⟨u,(hull_iff_contains (tile_shape ⟨n,ht⟩) u).mpr hp,rfl⟩

end Gardner.Penrose.Inflation
