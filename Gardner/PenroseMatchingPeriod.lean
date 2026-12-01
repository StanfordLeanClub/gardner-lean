module
public import Gardner.PenroseMatchingInflation

/-! Translation symmetry and the uniform separation of periods of unit P3 tilings. -/
@[expose] public section
noncomputable section
namespace Gardner.Penrose.Matching
open Set Gardner.Robinson

def Tile.translated (t : Tile) (x : ℂ) : Tile := {t with origin := t.origin + x}

@[simp] theorem translated_shape (t : Tile) (x : ℂ) : (t.translated x).shape = t.shape := rfl

def Preserves (T : Set Tile) (x : ℂ) := ∀ t ∈ T, t.translated x ∈ T

@[simp] theorem translated_point (t : Tile) (x : ℂ) (c : Corner) :
    (t.translated x).point c = t.point c + x := by
  cases c <;> simp [Tile.translated,Tile.point] <;> ring

def Half.translated {T x} (p : Preserves T x) (s : Half T) : Half T :=
  ⟨(s.val.1.translated x, s.val.2), p _ s.property⟩

theorem translated_mate {T x} (v : IsTiling T) (p : Preserves T x) (a : Arrow) (s : Half T) :
    mate v a (s.translated p) = (mate v a s).translated p := by
  apply mate_unique
  obtain ⟨l,r,h⟩ := mate_pasted v a s
  exact ⟨by simpa [Half.side,Half.kind,Half.translated] using congrArg (· + x) l,
    by simpa [Half.side,Half.kind,Half.translated] using congrArg (· + x) r,h⟩

private theorem parent_translated {T x} (v : IsTiling T) (p : Preserves T x) (s : Half T) :
    parentTile v (s.translated p) = (parentTile v s).translated (shrink*x) := by
  have ha : (s.translated p).a = s.a+x := translated_point ..
  have hb : (s.translated p).b = s.b+x := translated_point ..
  have hc : (s.translated p).c = s.c+x := translated_point ..
  have hf : (s.translated p).far = s.far+x := by unfold Half.far; rw [hb,hc]; ring
  simp only [parentTile,translated_mate]
  change parentAt (s.translated p) (decide ((mate v .double s).kind = .thin)) = _
  generalize decide ((mate v .double s).kind = .thin) = h
  have extTile (u w : Tile) (k : u.shape = w.shape) (o : u.origin = w.origin)
      (a : u.heading = w.heading) : u = w := by cases u; cases w; congr
  refine extTile _ _ ?_ ?_ ?_
  · rfl
  · cases h <;> simp only [parentAt,Tile.translated,Bool.false_eq_true,
    ite_false,ite_true,ha,hf] <;> try simp only [Half.translated, Tile.translated]
    all_goals ring
  · rfl

theorem parents_preserve {T x} (v : IsTiling T) (p : Preserves T x) :
    Preserves (parents v) ((ratio : ℂ)*x) := by
  rintro _ ⟨s,hs,rfl⟩
  exact ⟨s.translated p,hs,parent_translated v p s⟩

private def proto (k : Shape) : Tile := ⟨k,0,1,norm_one⟩

private theorem proto_ball (k : Shape) :
    ∃ c : ℂ, ∃ r > (0 : ℝ), Metric.ball c r ⊆ (proto k).region := by
  let s : Sector := (proto k,.sw)
  have h : 0 < s.1.shape.angle s.2 := by cases k <;> decide
  obtain ⟨u, hu⟩ := (s.wedge_inside h).exists
  obtain ⟨r,hr,inc⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu)
  exact ⟨_,r,hr,inc⟩

/-- A unit heading and translation take a prototype onto its placed tile. -/
private theorem place_proto (t : Tile) (z : ℂ) (hz : z ∈ (proto t.shape).region) :
    t.origin + t.heading*z ∈ t.region := by
  let L : ℂ →ₗ[ℝ] ℂ := (LinearMap.mulLeft ℂ t.heading).restrictScalars ℝ
  let A : ℂ →ᵃ[ℝ] ℂ := (AffineEquiv.constVAdd ℝ ℂ t.origin).toAffineMap.comp L.toAffineMap
  have h (c : Corner) : A ((proto t.shape).point c) = t.point c := by
    change t.origin + t.heading * _ = _
    cases c <;> simp [Tile.point,proto]; ring
  have e : A '' range (proto t.shape).point = range t.point := by
    ext x
    constructor
    · rintro ⟨_,⟨c,rfl⟩,rfl⟩; exact ⟨c,(h c).symm⟩
    · rintro ⟨c,rfl⟩; exact ⟨_,⟨c,rfl⟩,h c⟩
  have mem := mem_image_of_mem A hz
  change A z ∈ A '' convexHull ℝ _ at mem
  rwa [A.image_convexHull,e] at mem

private theorem placed_ball (t : Tile) {c : ℂ} {r : ℝ}
    (inc : Metric.ball c r ⊆ (proto t.shape).region) :
    Metric.ball (t.origin + t.heading*c) r ⊆ interior t.region := by
  apply interior_maximal _ Metric.isOpen_ball
  intro z hz
  have hne : t.heading ≠ 0 := fun e => by have := t.unit; simp [e] at this
  let w := (z-t.origin)/t.heading
  have eqn : t.origin + t.heading*w = z := by dsimp [w]; field_simp; ring
  rw [← eqn, Metric.mem_ball, dist_eq_norm, add_sub_add_left_eq_sub, ← mul_sub_left_distrib] at hz
  rw [← eqn]
  apply place_proto t w (inc ?_)
  simpa [Metric.mem_ball,dist_eq_norm,norm_mul,t.unit] using hz

/-- Every nonzero period has length bounded below by a positive constant
which works for both prototiles, in any orientation. -/
theorem period_gap : ∃ r > (0 : ℝ), ∀ T, IsTiling T → ∀ x, Preserves T x → ‖x‖ < r → x = 0 := by
  obtain ⟨c,a,ha,ba⟩ := proto_ball .thin
  obtain ⟨d,b,hb,bb⟩ := proto_ball .thick
  refine ⟨min a b, lt_min ha hb, ?_⟩
  intro T v x p small
  obtain ⟨t,ht,_⟩ := v.cover 0
  have close (z : ℂ) (r : ℝ) (ball : Metric.ball z r ⊆ (proto t.shape).region) (lt : ‖x‖ < r) :
      x = 0 := by
    let center := t.origin + t.heading*z
    have a := placed_ball t ball
    have b := placed_ball (t.translated x) ball
    have inside₁ : center+x ∈ interior t.region := a (by simpa [center,Metric.mem_ball,dist_eq_norm] using lt)
    have inside₂ : center+x ∈ interior (t.translated x).region := by
      apply b
      change center+x ∈ Metric.ball (t.origin+x+t.heading*z) r
      rw [show t.origin+x+t.heading*z = center+x by dsimp [center]; ring]
      exact Metric.mem_ball_self (lt_of_le_of_lt (norm_nonneg _) lt)
    have eq : t = t.translated x := by
      by_contra ne
      exact Set.disjoint_left.mp (v.separate _ ht _ (p _ ht) ne) inside₁ inside₂
    have same := congrArg Tile.origin eq
    change t.origin = t.origin + x at same
    simpa using (add_left_cancel (show t.origin+x = t.origin+0 by simpa using same.symm))
  cases e : t.shape with
  | thin => exact close c a (by simpa [e] using ba) (lt_of_lt_of_le small (min_le_left ..))
  | thick => exact close d b (by simpa [e] using bb) (lt_of_lt_of_le small (min_le_right ..))

/-- Iterating a symmetry-preserving composition at the golden scale
forces any initial translation period to vanish. -/
theorem aperiodic_of_composition
    (coarsen : ∀ T, IsTiling T → ∀ x, Preserves T x →
      ∃ U, IsTiling U ∧ Preserves U ((ratio : ℂ)*x)) {T x}
    (valid : IsTiling T) (period : Preserves T x) : x = 0 := by
  have iter (n : ℕ) : ∃ U, IsTiling U ∧ Preserves U ((ratio : ℂ)^n*x) := by
    induction n with
    | zero => exact ⟨T,valid,by simpa using period⟩
    | succ n ih =>
      obtain ⟨U,v,p⟩ := ih
      simpa [pow_succ',mul_assoc] using coarsen U v _ p
  obtain ⟨r,hr,bound⟩ := period_gap
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos hr (show 0 < ‖x‖+1 by positivity)) ratio_lt_one
  obtain ⟨U,v,p⟩ := iter n
  have zero := bound U v _ p (by
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ratio_pos]
    have := (lt_div_iff₀ (show 0 < ‖x‖+1 by positivity)).mp hn
    nlinarith [pow_pos ratio_pos n])
  exact (mul_eq_zero.mp zero).resolve_left (pow_ne_zero _ (by exact_mod_cast ratio_pos.ne'))

/-- No nonzero translation takes each tile of a plane tiling by the two
arrow-matched P3 prototiles to another identically marked tile. -/
theorem arrows_aperiodic {T : Set Tile} (valid : IsTiling T) {x : ℂ}
    (period : Preserves T x) : x = 0 :=
  aperiodic_of_composition (fun _ v _ p => ⟨parents v,parents_valid v,parents_preserve v p⟩)
    valid period

end Gardner.Penrose.Matching
