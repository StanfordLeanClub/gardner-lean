module
public import Gardner.PenroseFanDisk

/-! Every disk of radius 1/100 lies in a single vertex star of a unit
P3 tiling. A point in a rhomb belongs to one of the four half-scale
parallelograms based at its corners. -/
@[expose] public section
noncomputable section
namespace Gardner.Penrose.Matching.Star
open Set

private theorem rhomb_coordinates (t : Tile) {x : ℂ} (hx : x ∈ t.region) :
    ∃ a ∈ Icc (0:ℝ) 1, ∃ b ∈ Icc (0:ℝ) 1,
      x = t.origin+(a:ℂ)*t.heading+(b:ℂ)*(t.heading*t.shape.slope) := by
  let h := t.heading
  let w := h*t.shape.slope
  let S := {x : ℂ | ∃ a ∈ Icc (0:ℝ) 1, ∃ b ∈ Icc (0:ℝ) 1, x = t.origin+(a:ℂ)*h+(b:ℂ)*w}
  apply convexHull_min (s := range t.point) (t := S) _ _ hx
  · rintro _ ⟨c,rfl⟩
    cases c
    · exact ⟨0,by simp,0,by simp,by simp [Tile.point]⟩
    · exact ⟨1,by simp,0,by simp,by simp [Tile.point,h]⟩
    · exact ⟨1,by simp,1,by simp,by simp [Tile.point,h,w]⟩
    · exact ⟨0,by simp,1,by simp,by simp [Tile.point,h,w]⟩
  · rintro x ⟨a,ha,b,hb,rfl⟩ y ⟨c,hc,d,hd,rfl⟩ u v hu hv huv
    refine ⟨u*a+v*c,(convex_Icc (0:ℝ) 1 ha hc hu hv huv),u*b+v*d,
      (convex_Icc (0:ℝ) 1 hb hd hu hv huv),?_⟩
    have sum : (u:ℂ)+v=1 := by exact_mod_cast huv
    simp only [Complex.real_smul,Complex.ofReal_add,Complex.ofReal_mul]
    linear_combination t.origin * sum

private theorem quarter (t : Tile) {x : ℂ} (hx : x ∈ t.region) :
    ∃ (c : Corner) (a b : ℝ), a ∈ Icc 0 (1/2) ∧ b ∈ Icc 0 (1/2) ∧
      let s : Sector := (t,c)
      x = t.point c+(a:ℂ)*s.ray+(b:ℂ)*(t.point c.prev-t.point c) := by
  obtain ⟨a,ha,b,hb,rfl⟩ := rhomb_coordinates t hx
  by_cases A : a ≤ 1/2 <;> by_cases B : b ≤ 1/2
  · refine ⟨.sw,a,b,⟨ha.1,A⟩,⟨hb.1,B⟩,?_⟩
    simp [Sector.ray,Corner.next,Corner.prev,Tile.point]
  · refine ⟨.nw,1-b,a,⟨by linarith [hb.2],by linarith⟩,⟨ha.1,A⟩,?_⟩
    simp [Sector.ray,Corner.next,Corner.prev,Tile.point]; ring
  · refine ⟨.se,b,1-a,⟨hb.1,B⟩,⟨by linarith [ha.2],by linarith⟩,?_⟩
    simp [Sector.ray,Corner.next,Corner.prev,Tile.point]; ring
  · refine ⟨.ne,1-a,1-b,⟨by linarith [ha.2],by linarith⟩,⟨by linarith [hb.2],by linarith⟩,?_⟩
    simp [Sector.ray,Corner.next,Corner.prev,Tile.point]; ring

private theorem quarter_neighborhood {T : Set Tile} {s : Sector} {rest : List Sector}
    (fan : Fan T s s (10-s.1.shape.angle s.2) rest) {a b : ℝ}
    (ha : a ∈ Icc 0 (1/2)) (hb : b ∈ Icc 0 (1/2)) :
    let p := s.1.point s.2
    let u := s.ray
    let w := u*turn^(s.1.shape.angle s.2)
    let x := p+(a:ℂ)*u+(b:ℂ)*w
    ∀ z : ℂ, ‖z-x‖ < 1/100 → ∃ q ∈ s::rest, z ∈ q.1.region := by
  intro p u w x z hz
  have unit : ‖u‖=1 := norm_ray _
  have unW : ‖w‖=1 := by simp [w,norm_pow,unit,norm_turn]
  have dx : ‖x-p‖ ≤ a+b := by
    have := norm_add_le ((a:ℂ)*u) ((b:ℂ)*w)
    simpa [x,add_assoc,norm_mul,Complex.norm_real,Real.norm_of_nonneg ha.1,
      Real.norm_of_nonneg hb.1,unit,unW] using this
  by_cases near : a+b ≤ 53/100
  · apply fan_disk fan
    have tri := norm_add_le (z-x) (x-p)
    rw [sub_add_sub_cancel] at tri
    linarith
  have angle := s.angle_bounds
  have D : 11/20 < det u w := by
    have e : det u w = (turn^(s.1.shape.angle s.2)).im := by
      unfold det; dsimp [w]; rw [← mul_assoc,Complex.conj_mul',unit]; norm_num
    rw [e]; exact angle_det_lower angle.1 angle.2
  have pos : 0 < det u w := by linarith
  let α := det (z-x) w/det u w
  let β := det u (z-x)/det u w
  have small {d : ℝ} (h : |d| ≤ ‖z-x‖) : |d / det u w| < 1/50 := by
    rw [abs_div,abs_of_pos pos,div_lt_iff₀ pos]; linarith
  have A := abs_lt.mp (small (show |det (z-x) w| ≤ _ by simpa [unW] using det_bound (z-x) w))
  have B := abs_lt.mp (small (show |det u (z-x)| ≤ _ by simpa [unit] using det_bound u (z-x)))
  change -(1/50) < α ∧ α < 1/50 at A
  change -(1/50) < β ∧ β < 1/50 at B
  have inside := s.box (a := a+α) (b := b+β) ⟨by linarith [hb.2,A.1],by linarith [ha.2,A.2]⟩
    ⟨by linarith [ha.2,B.1],by linarith [hb.2,B.2]⟩
  have repr : z-x = (α:ℂ)*u+(β:ℂ)*w := coordinates _ _ _ pos.ne'
  refine ⟨s,by simp,?_⟩
  convert inside using 1
  change z = p+((a+α:ℝ):ℂ)*u+((b+β:ℝ):ℂ)*w
  dsimp [x] at repr
  push_cast; linear_combination repr

/-- A radius works simultaneously for all tilings, all orientations, and
all choices of the center, including centers on a tile edge or vertex. -/
theorem disk_in_vertex_star {T : Set Tile} (valid : IsTiling T) (x : ℂ) :
    ∃ s : Sector, s.1 ∈ T ∧ ∃ rest, Fan T s s (10-s.1.shape.angle s.2) rest ∧
      ∀ z : ℂ, ‖z-x‖ < 1/100 → ∃ q ∈ s::rest, z ∈ q.1.region := by
  obtain ⟨t,ht,hx⟩ := valid.cover x
  obtain ⟨c,a,b,ha,hb,eq⟩ := quarter t hx
  obtain ⟨rest,fan⟩ := valid.fans t ht c
  refine ⟨(t,c),ht,rest,fan,?_⟩
  rw [eq,(show t.point c.prev-t.point c = _ from Sector.turn_eq (t,c))]
  exact quarter_neighborhood fan ha hb

end Gardner.Penrose.Matching.Star
