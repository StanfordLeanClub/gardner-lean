module

public import Gardner.PenroseMatchingInitial
public import Gardner.PenroseMatchingReassembly

/-! An arbitrary ordered unit Robinson triangle can be realized as one
of the two hands of the corresponding decorated P3 prototile. -/
@[expose] public section
noncomputable section
namespace Gardner.Penrose.Matching
open Gardner.Robinson

private theorem root_unit : ‖root‖ = 1 := primitive.norm'_eq_one (by decide)

private theorem slope_unit (k : Shape) : ‖k.slope‖ = 1 := by
  cases k <;> simp [Shape.slope,norm_pow,root_unit]

private theorem slope_re (k : Shape) : k.slope.re =
    if k = .thin then (1+ratio)/2 else ratio/2 := by
  cases k with
  | thick => simpa [Shape.slope] using Bridge.root_re
  | thin =>
    have co : star root = root^4 := by
      change (starRingEnd ℂ) root = _
      apply mul_right_cancel₀ (primitive.ne_zero (by decide))
      rw [Complex.conj_mul', root_unit, ← pow_succ, primitive.pow_eq_one]
      norm_num
    have conj2 : star (root^2) = root^3 := by
      rw [star_pow,co,← pow_mul,show 4*2=5+3 by decide,pow_add,primitive.pow_eq_one,one_mul]
    have unit : root.re^2+root.im^2 = 1 := by
      simpa [Complex.normSq_apply,sq] using (Complex.normSq_eq_norm_sq root).trans (by rw [root_unit]; norm_num)
    change (-root^3).re = _
    rw [← conj2,Complex.neg_re,Complex.star_def,Complex.conj_re,sq,Complex.mul_re]
    rw [Bridge.root_re] at *
    simp only [ite_true]
    nlinarith [ratio_sq]

private theorem same_or_inverse (k : Shape) (u v : ℂ) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (hr : ((star u)*v).re = k.slope.re) :
    v=u*k.slope ∨ u=v*k.slope := by
  let w := (star u)*v
  have hw : ‖w‖=1 := by simp [w,hu,hv]
  have unit (z : ℂ) (h : ‖z‖=1) : z.re^2+z.im^2=1 := by
    simpa [Complex.normSq_apply,sq] using (Complex.normSq_eq_norm_sq z).trans (by rw [h]; norm_num)
  change w.re = k.slope.re at hr
  have sqw := unit w hw
  rw [hr] at sqw
  have him : w.im=k.slope.im ∨ w.im= -k.slope.im := by
    apply eq_or_eq_neg_of_sq_eq_sq
    linarith [unit k.slope (slope_unit k)]
  have eq₁ : u*w=v := by
    unfold w
    rw [← mul_assoc]
    change u*((starRingEnd ℂ) u)*v=v
    rw [Complex.mul_conj',hu]; norm_num
  rcases him with h|h
  · left; rw [← eq₁,show w=k.slope from Complex.ext hr h]
  · right
    have mirror : w=star k.slope := Complex.ext (by simpa using hr) (by simpa using h)
    rw [← eq₁,mul_assoc,mirror]
    change u=u*(((starRingEnd ℂ) k.slope)*k.slope)
    rw [Complex.conj_mul',slope_unit]; norm_num

private theorem dist_eq (p q : Point) : Complex.normSq (Bridge.coord p-Bridge.coord q) = distanceSq p q := by
  simp [Complex.normSq_apply,Bridge.coord,distanceSq,sq]

/-- The ordered B and C vertices fix the single-arrow and double-arrow
endpoints. Both possible hands arise from the same oriented prototile. -/
theorem exists_half_of_shape {t : Robinson.Tile} (h : HasShape t 1) :
    ∃ r : Tile, ∃ i, asHalf r i = t := by
  obtain ⟨⟨a,b,c⟩,k⟩ := t
  obtain ⟨_,ab,ac,bc⟩ := h
  let A := Bridge.coord a
  let B := Bridge.coord b
  let C := Bridge.coord c
  let x := B-A
  let y := C-A
  have nx : Complex.normSq x=1 := by
    rw [show x= -(A-B) by dsimp [x]; ring,Complex.normSq_neg,dist_eq]; exact ab
  have ny : Complex.normSq y=1 := by
    rw [show y= -(A-C) by dsimp [y]; ring,Complex.normSq_neg,dist_eq]; exact ac
  have ux : ‖x‖=1 := by rw [Complex.norm_def,nx,Real.sqrt_one]
  have uy : ‖y‖=1 := by rw [Complex.norm_def,ny,Real.sqrt_one]
  have base : Complex.normSq (x-y) = distanceSq b c := by
    rw [show x-y = B-C by dsimp [x,y]; ring,dist_eq]
  have dot : 2*((star y)*x).re = 2-distanceSq b c := by
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.star_def,
      Complex.mul_re,Complex.conj_re,Complex.conj_im] at nx ny base ⊢
    nlinarith
  have extTri (r : Tile) (i : Bool)
      (ha : r.point (apex r.shape i)=A)
      (hb : r.point (if r.shape=.thin then .nw else .ne)=B)
      (hc : r.point (if r.shape=.thin then .se else .sw)=C)
      (hk : (if r.shape=.thin then Kind.thin else Kind.thick)=k) :
      asHalf r i = ⟨⟨a,b,c⟩,k⟩ := by
    cases hh : r.shape <;> simp [hh] at ha hb hc hk <;>
      simp [asHalf,Half.triangle,Half.kind,Half.a,Half.b,Half.c,hh,ha,hb,hc,hk,A,B,C,Bridge.point,Bridge.coord]
  cases k with
  | thin =>
    change distanceSq b c = ratio^2 * 1 at bc
    have angle : ((star y)*x).re = Shape.thin.slope.re := by rw [slope_re]; simp only [ite_true]; nlinarith [ratio_sq]
    rcases same_or_inverse .thin y x uy ux angle with hx|hy
    · let r : Tile := ⟨.thin,A,y,uy⟩
      exact ⟨r,false,extTri r false rfl (by change A+y*Shape.thin.slope=B; rw [← hx]; dsimp [x]; ring)
        (by change A+y=C; dsimp [y]; ring) rfl⟩
    · let r : Tile := ⟨.thin,C+x,-x,by simp [ux]⟩
      exact ⟨r,true,extTri r true (by change C+x+ -x+ -x*Shape.thin.slope=A; rw [neg_mul,← hy]; dsimp [y]; ring)
        (by change C+x+ -x*Shape.thin.slope=B; rw [neg_mul,← hy]; dsimp [x,y]; ring)
        (by change C+x+ -x=C; ring) rfl⟩
  | thick =>
    change distanceSq b c = (1+ratio)^2 * 1 at bc
    have angle : ((star (-y))*x).re = Shape.thick.slope.re := by
      rw [star_neg,neg_mul,Complex.neg_re,slope_re]; simp only [reduceCtorEq,ite_false]; nlinarith [ratio_sq]
    rcases same_or_inverse .thick (-y) x (by simp [uy]) ux angle with hx|hy
    · let r : Tile := ⟨.thick,C,-y,by simp [uy]⟩
      exact ⟨r,false,extTri r false (by change C+ -y=A; dsimp [y]; ring)
        (by change C+ -y+ -y*Shape.thick.slope=B; rw [← hx]; dsimp [x,y]; ring) rfl rfl⟩
    · let r : Tile := ⟨.thick,C,x,ux⟩
      exact ⟨r,true,extTri r true (by change C+x*Shape.thick.slope=A; rw [← hy]; dsimp [y]; ring)
        (by change C+x+x*Shape.thick.slope=B; rw [← hy]; dsimp [x,y]; ring) rfl rfl⟩

end Gardner.Penrose.Matching
