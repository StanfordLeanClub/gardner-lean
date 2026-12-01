module
public import Gardner.PenrosePentagridStarPlacement

/-! A full vertex star contains a disk whose radius is uniform over all
legal stars. The determinant of any pair of consecutive sector edges is
at least sin(π/5). -/
@[expose] public section
noncomputable section
namespace Gardner.Penrose.Matching.Star
open Set Gardner.Robinson Bridge

def det (u w : ℂ) : ℝ := ((starRingEnd ℂ u)*w).im

theorem det_bound (u w : ℂ) : |det u w| ≤ ‖u‖ * ‖w‖ := by
  simpa [det,norm_mul] using Complex.abs_im_le_norm ((starRingEnd ℂ u)*w)

theorem coordinates (u w y : ℂ) (nz : det u w ≠ 0) :
    y = ((det y w / det u w : ℝ) : ℂ)*u + ((det u y / det u w : ℝ) : ℂ)*w := by
  simp only [det,Complex.mul_im,Complex.conj_im,Complex.conj_re] at nz ⊢
  have nz' : w.im*u.re-w.re*u.im ≠ 0 := by intro e; apply nz; linear_combination e
  apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero] <;>
    field_simp [nz] <;> ring_nf <;> field_simp [nz']

private theorem det_turn {r : ℂ} (unit : ‖r‖ = 1) {a b : ℕ} (le : a ≤ b) :
    det (r*turn^a) (r*turn^b) = (turn^(b-a)).im := by
  have hr : (starRingEnd ℂ (r*turn^a))*(r*turn^a) = 1 := by
    rw [Complex.conj_mul']; simp [unit,norm_pow,norm_turn]
  unfold det
  conv_lhs => arg 1; rhs; rhs; rw [← Nat.add_sub_of_le le,pow_add]
  rw [← mul_assoc r,← mul_assoc,hr,one_mul]

private theorem im_nonneg {a : ℕ} (h : a < 5) : 0 ≤ (turn^a).im := by
  rcases Nat.eq_zero_or_pos a with rfl|hp
  · simp
  · exact (turn_im_pos hp h).le

theorem angle_det_lower {n : ℕ} (hn : 0 < n) (lt : n < 5) : 11/20 < (turn^n).im := by
  have re (j : Index) : (direction j).re = Frame.coordinates 1 (ratio/2) j := by
    have h := Frame.projection_eq 1 0 j
    simpa [projection,direction,← map_pow,Bridge.root_re] using h
  have un : (turn^n).re^2+(turn^n).im^2=1 := by
    simpa [Complex.normSq_apply,sq] using (Complex.normSq_eq_norm_sq (turn^n)).trans
      (by rw [norm_pow,norm_turn]; norm_num)
  have twice : (root^n).re = (turn^n).re^2-(turn^n).im^2 := by
    rw [← turn_sq,← pow_mul,mul_comm, pow_mul,sq,Complex.mul_re]; ring
  have rat : ratio < 3/4 := by
    by_contra! h
    nlinarith [ratio_sq,mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ ratio+7/4 by linarith [ratio_pos])]
  have real : (root^n).re ≤ 3/8 := by
    interval_cases n <;> first
      | (have h := re 1; simp [direction,Frame.coordinates] at h; simp; linarith)
      | (have h := re 2; simp [direction,Frame.coordinates] at h; nlinarith [ratio_sq,ratio_pos])
      | (have h := re 3; simp [direction,Frame.coordinates] at h; nlinarith [ratio_sq,ratio_pos])
      | (have h := re 4; simp [direction,Frame.coordinates] at h; linarith)
  have pos := turn_im_pos hn lt
  by_contra! h
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 11/20+(turn^n).im by linarith)]

private theorem step_sign (f : ℕ → ℝ) (n m : ℕ) (start : 0 ≤ f n) (last : f (n+m+1) ≤ 0) :
    ∃ j, n ≤ j ∧ j ≤ n+m ∧ 0 ≤ f j ∧ f (j+1) ≤ 0 := by
  induction m generalizing n with
  | zero => exact ⟨n,by omega,by omega,start,by simpa using last⟩
  | succ m ih =>
    by_cases h : f (n+1) ≤ 0
    · exact ⟨n,by omega,by omega,start,h⟩
    · obtain ⟨j,a,b,c,d⟩ := ih (n+1) (le_of_not_ge h) (by rwa [show n+1+m+1 = n+(m+1)+1 by omega])
      exact ⟨j,by omega,by omega,c,d⟩

private theorem small_wedge (r y : ℂ) :
    ∃ k < 10, 0 ≤ det (r*turn^k) y ∧ det (r*turn^(k+1)) y ≤ 0 := by
  let f n := det (r*turn^n) y
  have opp n : f (n+5) = -f n := by
    dsimp only [f]; rw [pow_add,turn_five]; simp [det]
  by_cases sign : 0 ≤ f 0
  · obtain ⟨j,_,le,a,b⟩ := step_sign f 0 4 sign (by rw [show 0+4+1=0+5 by rfl,opp]; linarith)
    exact ⟨j,by omega,a,b⟩
  · have h₅ := opp 0
    obtain ⟨j,_,le,a,b⟩ := step_sign f 5 4 (by simp at h₅; linarith)
      (by rw [show 5+4+1=5+5 by rfl,opp]; simp at h₅; linarith)
    exact ⟨j,by omega,a,b⟩

private theorem covering_sector {T first last n tail} (h : Fan T first last n tail)
    (r p : ℂ) (j k : ℕ) (ray : last.ray = r*turn^j) (point : last.1.point last.2 = p)
    (lo : j ≤ k) (hi : k < j+last.1.shape.angle last.2+n) :
    ∃ s ∈ last::tail, ∃ a ≤ k, k < a+s.1.shape.angle s.2 ∧ s.ray = r*turn^a ∧ s.1.point s.2 = p := by
  induction h generalizing j with
  | close adj => exact ⟨_,by simp,j,lo,by omega,ray,point⟩
  | @add last next n tail hn adj _ ih =>
    by_cases endHere : k < j+last.1.shape.angle last.2
    · exact ⟨last,by simp,j,lo,endHere,ray,point⟩
    · obtain ⟨s,hs,a,ha,rest⟩ := ih (j+last.1.shape.angle last.2)
          (by rw [adj.ray,ray,pow_add,mul_assoc]) (adj.1.symm.trans point) (by omega) (by omega)
      exact ⟨s,List.mem_cons_of_mem _ hs,a,ha,rest⟩

/-- Each point within distance 11/20 of the common vertex belongs to a
rhomb in the fan. This radius exceeds half an edge length. -/
theorem fan_disk {T : Set Matching.Tile} {s : Sector} {rest}
    (fan : Fan T s s (10-s.1.shape.angle s.2) rest) {z : ℂ}
    (close : ‖z-s.1.point s.2‖ < 11/20) : ∃ p ∈ s::rest, z ∈ p.1.region := by
  let y := z-s.1.point s.2
  let R (a : ℕ) := s.ray*turn^a
  have unit (a : ℕ) : ‖R a‖=1 := by simp [R,norm_ray,norm_pow,norm_turn]
  obtain ⟨k,hk,lo,hi⟩ := small_wedge s.ray y
  obtain ⟨p,mem,a,ha,hb,pr,pc⟩ := covering_sector fan s.ray (s.1.point s.2) 0 k
    (by simp) rfl (by omega) (by have := s.angle_bounds; omega)
  let b := a+p.1.shape.angle p.2
  have span : b-a = p.1.shape.angle p.2 := Nat.add_sub_cancel_left _ _
  have ab : a ≤ b := by dsimp [b]; omega
  have d (i j : ℕ) (h : i ≤ j) : det (R i) (R j) = (turn^(j-i)).im := det_turn (norm_ray s) h
  have ds : 0 < det (R k) (R (k+1)) := by
    rw [d _ _ (by omega)]; apply turn_im_pos <;> omega
  have reverse (u w : ℂ) : det u w = -det w u := by simp [det,Complex.mul_im]; ring
  let m := det y (R (k+1))/det (R k) (R (k+1))
  let n := det (R k) y/det (R k) (R (k+1))
  have hm : 0 ≤ m := div_nonneg (by rw [reverse]; linarith) ds.le
  have hn : 0 ≤ n := div_nonneg lo ds.le
  have small : y = (m:ℂ)*R k+(n:ℂ)*R (k+1) := coordinates _ _ _ ds.ne'
  have nonneg (i j : ℕ) (h : i ≤ j) (w : j-i < 5) : 0 ≤ det (R i) (R j) := by rw [d _ _ h]; exact im_nonneg w
  have narrow := p.angle_bounds
  change k < b at hb
  have left : 0 ≤ det (R a) y := by
    rw [small]
    have lin : det (R a) ((m:ℂ)*R k+(n:ℂ)*R (k+1)) =
        m*det (R a) (R k)+n*det (R a) (R (k+1)) := by simp [det,Complex.mul_im,Complex.mul_re]; ring
    rw [lin]
    exact add_nonneg (mul_nonneg hm (nonneg a k ha (by omega))) (mul_nonneg hn (nonneg _ _ (by omega) (by omega)))
  have right : 0 ≤ det y (R b) := by
    rw [small]
    have lin : det ((m:ℂ)*R k+(n:ℂ)*R (k+1)) (R b) =
        m*det (R k) (R b)+n*det (R (k+1)) (R b) := by simp [det,Complex.mul_im,Complex.mul_re]; ring
    rw [lin]
    exact add_nonneg (mul_nonneg hm (nonneg _ _ (by omega) (by omega))) (mul_nonneg hn (nonneg _ _ (by omega) (by omega)))
  have D : 11/20 < det (R a) (R b) := by rw [d _ _ ab,span]; exact angle_det_lower narrow.1 narrow.2
  have pos : 0 < det (R a) (R b) := by linarith
  have upper₁ := (le_abs_self _).trans (det_bound y (R b))
  have upper₂ := (le_abs_self _).trans (det_bound (R a) y)
  rw [unit,mul_one] at upper₁
  rw [unit,one_mul] at upper₂
  change ‖y‖ < _ at close
  have inside := p.box (a := det y (R b) / det (R a) (R b))
    (b := det (R a) y / det (R a) (R b)) ⟨div_nonneg right pos.le,(div_le_one₀ pos).mpr (by linarith)⟩
      ⟨div_nonneg left pos.le,(div_le_one₀ pos).mpr (by linarith)⟩
  have last : p.ray*turn^(p.1.shape.angle p.2) = R b := by rw [pr]; simp [b,R,pow_add,mul_assoc]
  rw [last,pr,pc,show s.ray*turn^a = R a from rfl,add_assoc,← coordinates _ _ _ pos.ne'] at inside
  exact ⟨p,mem,by simpa [y] using inside⟩

end Gardner.Penrose.Matching.Star
