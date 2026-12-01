module
public import Gardner.PenroseMatchingBoundary
public import Gardner.PenroseMatchingParents
import Mathlib.Data.Finset.Preimage

/-! Edge balance for the Robinson halves of a tiling by arrow-matched rhombs. -/
@[expose] public section
noncomputable section
namespace Gardner.Penrose.Matching
open Gardner.Robinson.Plane.Marking

private theorem point_inj {a b : ℂ} : Bridge.point a = Bridge.point b ↔ a=b :=
  ⟨fun h => by simpa using congrArg Bridge.coord h,congrArg _⟩

private theorem slope_im (k : Shape) : 0 < k.slope.im := by
  have hi : 0 < root.im := by
    rw [root, show (2*(Real.pi : ℂ)*Complex.I/5) = ((2*Real.pi/5 : ℝ) : ℂ)*Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  cases k with
  | thick => exact hi
  | thin =>
    have co : star root = root^4 := by
      change (starRingEnd ℂ) root = _
      apply mul_right_cancel₀ (primitive.ne_zero (by decide))
      rw [Complex.conj_mul', primitive.norm'_eq_one (by decide), ← pow_succ, primitive.pow_eq_one]
      norm_num
    have conj2 : star (root^2) = root^3 := by
      rw [star_pow,co,← pow_mul,show 4*2=5+3 by decide,pow_add,primitive.pow_eq_one,one_mul]
    change 0 < (-root^3).im
    rw [← conj2,Complex.neg_im,Complex.star_def,Complex.conj_im,neg_neg,sq,Complex.mul_im,Bridge.root_re]
    positivity [Gardner.Robinson.ratio_pos]

private theorem det_formula {T} (s : Half T) :
    determinant s.triangle = (if (s.kind = .thin) = (s.val.2 = false)
      then -s.kind.slope.im else s.kind.slope.im) := by
  obtain ⟨⟨⟨k,z,u,hu⟩,h⟩,hs⟩ := s
  have norm : u.re*u.re+u.im*u.im = 1 := by
    change Complex.normSq u = 1
    rw [Complex.normSq_eq_norm_sq,hu]; norm_num
  cases k <;> cases h <;>
    simp only [Half.kind,determinant,Half.triangle,Half.a,Half.b,Half.c,apex,Tile.point,
      Bridge.point,Gardner.Robinson.side,ite_true,ite_false,reduceCtorEq,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,eq_iff_iff,iff_true,iff_false,not_true_eq_false,
      one_mul] <;>
    first | linear_combination Shape.thin.slope.im*norm | linear_combination -Shape.thin.slope.im*norm |
      linear_combination Shape.thick.slope.im*norm | linear_combination -Shape.thick.slope.im*norm

def Arrow.mark : Arrow → Mark
  | .single => .single | .double => .double

abbrev Sector.outward (s : Sector) := 0 < s.1.shape.mark s.2

def Sector.directed (s : Sector) (m : Mark) : Edge :=
  let a := Bridge.point (s.1.point s.2)
  let b := Bridge.point (s.1.point s.2.next)
  if s.outward then ⟨m,a,b⟩ else ⟨m,b,a⟩

def polarity (s : Sector) : ℤ := if s.outward then 1 else -1

theorem arrow_weight {T} (s : Half T) (a : Arrow) (x y : Gardner.Robinson.Point) :
    boundary s.triangle (probe ⟨a.mark,x,y⟩) =
      if (s.side a).directed a.mark = ⟨a.mark,x,y⟩ then polarity (s.side a) else 0 := by
  unfold boundary
  rw [det_formula]
  obtain ⟨⟨⟨k,z,u,hu⟩,h⟩,ht⟩ := s
  have h₁ := slope_im Shape.thin
  have h₂ := slope_im Shape.thick
  cases k <;> cases h <;> cases a <;>
    simp [sides,Half.triangle,Half.kind,Half.a,Half.b,Half.c,apex,Half.side,edge,Arrow.mark,
      probe,sign,Sector.directed,polarity,Sector.outward,Shape.mark,Corner.next,h₁,h₂,h₁.not_gt,h₂.not_gt]
      <;> split <;> simp_all

theorem pasted_iff {T} (s r : Half T) (a : Arrow) :
    Pasted (s.side a) (r.side a) ↔ (s.side a).directed a.mark = (r.side a).directed a.mark ∧
      polarity (s.side a) = -polarity (r.side a) := by
  obtain ⟨⟨⟨k,z,u,hu⟩,i⟩,ht⟩ := s
  obtain ⟨⟨⟨l,w,v,hv⟩,j⟩,hr⟩ := r
  cases k <;> cases l <;> cases i <;> cases j <;> cases a <;>
    simp [Pasted,Half.side,Half.kind,edge,Sector.directed,Sector.outward,
      polarity,Shape.mark,Corner.next,point_inj,and_comm]

private theorem side_inj {T} (a : Arrow) : Function.Injective (fun s : Half T => s.side a) := by
  rintro ⟨⟨t,i⟩,ht⟩ ⟨⟨r,j⟩,hr⟩ eqn
  have hh : t = r := congrArg Prod.fst eqn
  subst r
  have h := congrArg Prod.snd eqn
  change edge t.shape i a = edge t.shape j a at h
  have : i = j := by cases e : t.shape <;> cases i <;> cases j <;> cases a <;> simp_all [edge]
  subst j; rfl

private theorem arrow_pairs {T} (v : IsTiling T) (a : Arrow) (p q : Gardner.Robinson.Point) :
    let w := probe ⟨a.mark,p,q⟩
    (∀ t ∈ Set.range (@Half.triangle T), boundary t w = 0) ∨
      ∃ x ∈ Set.range (@Half.triangle T), ∃ y ∈ Set.range (@Half.triangle T),
        x ≠ y ∧ boundary x w + boundary y w = 0 ∧
        ∀ t ∈ Set.range (@Half.triangle T), boundary t w ≠ 0 → t=x ∨ t=y := by
  let e : Edge := ⟨a.mark,p,q⟩
  by_cases has : ∃ s : Half T, (s.side a).directed a.mark = e
  · right
    obtain ⟨s,hs⟩ := has
    let r := mate v a s
    have hsr := (pasted_iff s r a).mp (mate_pasted v a s)
    have hr : (r.side a).directed a.mark = e := hsr.1.symm.trans hs
    have ws : boundary s.triangle (probe e) = polarity (s.side a) := by rw [arrow_weight,ite_eq_left hs]
    have wr : boundary r.triangle (probe e) = polarity (r.side a) := by rw [arrow_weight,ite_eq_left hr]
    have nonzero (f : Sector) : polarity f ≠ 0 := by unfold polarity; split <;> decide
    refine ⟨s.triangle,⟨s,rfl⟩,r.triangle,⟨r,rfl⟩,?_,?_,?_⟩
    · intro eqn
      have heq : polarity (s.side a) = polarity (r.side a) := ws.symm.trans (eqn ▸ wr)
      have := nonzero (s.side a)
      omega
    · change boundary s.triangle (probe e) + boundary r.triangle (probe e) = 0
      rw [ws,wr,hsr.2,neg_add_cancel]
    · rintro _ ⟨t,rfl⟩ hn
      have ht : (t.side a).directed a.mark = e := by
        by_contra hh
        exact hn (by rw [arrow_weight,ite_eq_right hh])
      by_cases pol : polarity (s.side a) = polarity (t.side a)
      · have paste := (pasted_iff r t a).mpr ⟨hr.trans ht.symm,by rw [← pol,hsr.2,neg_neg]⟩
        exact Or.inl (congrArg Half.triangle (side_inj a (v.edge_unique _ r.property _ _ t.property s.property paste (mate_pasted v a s).symm)))
      · have opp : polarity (s.side a) = -polarity (t.side a) := by
          have range (b : Sector) : polarity b = 1 ∨ polarity b = -1 := by
            unfold polarity; split <;> simp
          rcases range (s.side a) with hs|hs <;> rcases range (t.side a) with ht|ht <;> omega
        have paste := (pasted_iff s t a).mpr ⟨hs.trans ht.symm,opp⟩
        exact Or.inr (congrArg Half.triangle (side_inj a (v.edge_unique _ s.property _ _ t.property r.property paste (mate_pasted v a s))))
  · left
    rintro _ ⟨s,rfl⟩
    exact (arrow_weight s a p q).trans (ite_eq_right (fun hh => has ⟨s,hh⟩))

def diagMark : Shape → Mark
  | .thin => .thinBase | .thick => .thickBase

def diagonal {T} (s : Half T) : Edge :=
  ⟨diagMark s.kind,Bridge.point s.b,Bridge.point s.c⟩

def diagPol {T} (s : Half T) : ℤ :=
  if (s.kind = .thin) = (s.val.2 = false) then -1 else 1

theorem diagonal_weight {T} (s : Half T) (k : Shape) (x y : Gardner.Robinson.Point) :
    boundary s.triangle (probe ⟨diagMark k,x,y⟩) =
      if diagonal s = ⟨diagMark k,x,y⟩ then diagPol s else 0 := by
  unfold boundary
  rw [det_formula]
  have h₁ := slope_im Shape.thin
  have h₂ := slope_im Shape.thick
  obtain ⟨⟨⟨l,z,u,hu⟩,h⟩,ht⟩ := s
  cases l <;> cases h <;> cases k <;>
    simp [sides,Half.triangle,Half.kind,Half.a,Half.b,Half.c,apex,diagMark,diagonal,diagPol,
      probe,sign,h₁,h₂,h₁.not_gt,h₂.not_gt]

def flipHalf {T} (s : Half T) : Half T := ⟨(s.val.1,!s.val.2),s.property⟩

theorem diagonal_flip {T} (s : Half T) : diagonal (flipHalf s) = diagonal s := rfl

theorem flip_pol {T} (s : Half T) : diagPol (flipHalf s) = -diagPol s := by
  cases h : s.kind <;> cases b : s.val.2 <;> simp [flipHalf,diagPol,Half.kind] at h ⊢ <;> simp [h,b]

theorem same_diagonal {T} {s r : Half T} (h : diagonal s = diagonal r) :
    s=r ∨ flipHalf s=r := by
  obtain ⟨⟨⟨k,z,u,hu⟩,i⟩,ht⟩ := s
  obtain ⟨⟨⟨l,w,v,hv⟩,j⟩,hr⟩ := r
  have h₅ := primitive.pow_eq_one
  have rel : 1+root+root^2+root^3+root^4=0 := by
    simpa [Finset.sum_range_succ] using primitive.geom_sum_eq_zero (by decide : 1 < 5)
  cases k <;> cases l <;> simp [diagonal,diagMark,Half.kind,Half.b,Half.c,Tile.point,Shape.slope,point_inj] at h
  all_goals
    obtain ⟨h₁,h₂⟩ := h
    have eq₁ : z = w := by grind only
    have eq₂ : u = v := by grind only
    subst w; subst v
    cases i <;> cases j <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem diagonal_pairs {T : Set Tile} (k : Shape) (p q : Gardner.Robinson.Point) :
    let w := probe ⟨diagMark k,p,q⟩
    (∀ t ∈ Set.range (@Half.triangle T), boundary t w = 0) ∨
      ∃ x ∈ Set.range (@Half.triangle T), ∃ y ∈ Set.range (@Half.triangle T),
        x ≠ y ∧ boundary x w + boundary y w = 0 ∧
        ∀ t ∈ Set.range (@Half.triangle T), boundary t w ≠ 0 → t=x ∨ t=y := by
  let e : Edge := ⟨diagMark k,p,q⟩
  by_cases has : ∃ s : Half T, diagonal s = e
  · right
    obtain ⟨s,hs⟩ := has
    let r := flipHalf s
    have ws : boundary s.triangle (probe e) = diagPol s := by rw [diagonal_weight,ite_eq_left hs]
    have wr : boundary r.triangle (probe e) = -diagPol s := by
      rw [diagonal_weight,ite_eq_left ((diagonal_flip s).trans hs),flip_pol]
    refine ⟨s.triangle,⟨s,rfl⟩,r.triangle,⟨r,rfl⟩,?_,?_,?_⟩
    · intro eqn
      have hn : diagPol s ≠ 0 := by unfold diagPol; split <;> decide
      have hpol : diagPol s = -diagPol s := ws.symm.trans (eqn ▸ wr)
      omega
    · change boundary s.triangle (probe e) + boundary r.triangle (probe e) = 0
      rw [ws,wr,add_neg_cancel]
    · rintro _ ⟨t,rfl⟩ hn
      have ht : diagonal t = e := by
        by_contra hh
        exact hn (by rw [diagonal_weight,ite_eq_right hh])
      rcases same_diagonal (hs.trans ht.symm) with eqn|eqn
      · exact Or.inl (congrArg Half.triangle eqn.symm)
      · exact Or.inr (congrArg Half.triangle eqn.symm)
  · left
    rintro _ ⟨s,rfl⟩
    exact (diagonal_weight s k p q).trans (ite_eq_right (fun hh => has ⟨s,hh⟩))

/-- Every arrow-matched P3 plane has zero signed boundary on splitting
its rhombs into Robinson triangles, for every finitely supported edge test. -/
theorem halves_balanced {T} (v : IsTiling T) : Balanced (Set.range (@Half.triangle T)) := by
  apply balanced_of_pairs
  rintro ⟨m,p,q⟩
  cases m with
  | single => exact arrow_pairs v .single p q
  | double => exact arrow_pairs v .double p q
  | thinBase => exact diagonal_pairs .thin p q
  | thickBase => exact diagonal_pairs .thick p q

private theorem normalize_coords (p : Robinson.Point) :
    normalize p = (Robinson.ratio*p.1, Robinson.ratio*p.2) := by
  ext <;> simp [normalize,shrink,Bridge.coord,Bridge.point]

theorem normalization_injective : Function.Injective normalize := by
  intro p q h
  rw [normalize_coords,normalize_coords] at h
  exact Prod.ext (mul_left_cancel₀ Robinson.ratio_pos.ne' (congrArg Prod.fst h))
    (mul_left_cancel₀ Robinson.ratio_pos.ne' (congrArg Prod.snd h))

theorem triangle_normalization_injective : Function.Injective normalizeTriangle := by
  rintro ⟨⟨a,b,c⟩,k⟩ ⟨⟨p,q,r⟩,j⟩ e
  simpa [normalizeTriangle, normalization_injective.eq_iff] using e

private def normalizeEdge (e : Edge) : Edge := ⟨e.mark,normalize e.src,normalize e.dst⟩

private theorem normEdge_inj : Function.Injective normalizeEdge := by
  rintro ⟨m,p,q⟩ ⟨n,a,b⟩ h
  simpa [normalizeEdge,normalization_injective.eq_iff] using h

private theorem boundary_normalize (t : Robinson.Tile) (w : Edge → ℤ) :
    boundary (normalizeTriangle t) w = boundary t (w ∘ normalizeEdge) := by
  have det : determinant (normalizeTriangle t) = Robinson.ratio^2 * determinant t := by
    simp [determinant,normalizeTriangle,Robinson.side,normalize_coords]; ring
  have pos := sq_pos_of_pos Robinson.ratio_pos
  have sg : sign (determinant (normalizeTriangle t)) = sign (determinant t) := by
    rw [det]
    rcases lt_trichotomy 0 (determinant t) with h|h|h
    · simp [sign,h,mul_pos pos h]
    · simp [← h,sign]
    · simp [sign,h,h.not_gt,mul_neg_of_pos_of_neg pos h,(mul_neg_of_pos_of_neg pos h).not_gt]
  unfold boundary
  rw [sg]
  cases k : t.kind <;> simp [sides,normalizeTriangle,k,normalizeEdge]

/-- Normalization from parent scale to unit edge length preserves all
oriented boundary cancellations. -/
theorem balanced_normalize {C} (bal : Balanced C) : Balanced (normalizeTriangle '' C) := by
  classical
  rintro w ⟨E,hw⟩
  have finite : FiniteTest (w ∘ normalizeEdge) := ⟨E.preimage normalizeEdge normEdge_inj.injOn,
    fun e he => Finset.mem_preimage.mpr (hw _ he)⟩
  obtain ⟨s,hs,supp,zero⟩ := bal _ finite
  refine ⟨s.image normalizeTriangle,?_,?_,?_⟩
  · intro t ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    exact ⟨u,hs _ hu,rfl⟩
  · rintro _ ⟨u,hu,rfl⟩ hn
    exact Finset.mem_image_of_mem _ (supp u hu (by rwa [← boundary_normalize]))
  · rw [Finset.sum_image (fun _ _ _ _ h => triangle_normalization_injective h)]
    simpa only [boundary_normalize] using zero

end Gardner.Penrose.Matching
