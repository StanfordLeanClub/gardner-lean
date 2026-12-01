module
public import Gardner.PenroseMatchingChains
public import Gardner.PenroseBridge
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The two- and three-piece groups recognized by the P3 arrows have
the vertex coordinates of the two Robinson parent triangles. -/

@[expose] public section
noncomputable section
namespace Gardner.Penrose.Matching

def Half.a {T} (s : Half T) : ℂ := s.val.1.point (apex s.kind s.val.2)

def Half.b {T} (s : Half T) : ℂ := s.val.1.point (if s.kind = .thin then .nw else .ne)

def Half.c {T} (s : Half T) : ℂ := s.val.1.point (if s.kind = .thin then .se else .sw)

/-- Cyclotomic expression for the golden ratio. -/
def stretch : ℂ := -(root^2 + root^3)

def Half.far {T} (s : Half T) := s.b + stretch * (s.b - s.c)

private theorem root_rel : 1 + root + root^2 + root^3 + root^4 = 0 := by
  have h := primitive.geom_sum_eq_zero (by decide : 1 < 5)
  simpa [Finset.sum_range_succ] using h

theorem single_geometry {T} {x y : Half T} (hx : x.kind = .thin)
    (hy : y.kind = .thick) (p : Pasted (x.side .single) (y.side .single)) :
    y.a = x.b ∧ y.b = x.a ∧ y.c = x.far := by
  obtain ⟨⟨⟨k,z,u,hu⟩,h⟩,ht⟩ := x
  obtain ⟨⟨⟨l,w,v,hv⟩,j⟩,hw⟩ := y
  change k = .thin at hx
  change l = .thick at hy
  subst k; subst l
  have h₅ := primitive.pow_eq_one
  have ht₅ : root^5 = 1 := h₅
  have ht₄ := root_rel
  cases h <;> cases j <;>
    simp [Pasted, Half.side, Half.kind, edge, Shape.mark, Corner.next,
      Tile.point, Shape.slope] at p <;>
    simp [Half.a,Half.b,Half.c,Half.far,Half.kind,apex,Tile.point,Shape.slope,stretch]
  all_goals obtain ⟨p,q⟩ := p
  all_goals grind only

theorem double_geometry {T} {x y : Half T} (hx : x.kind = .thin)
    (hy : y.kind = .thick) (p : Pasted (x.side .double) (y.side .double)) :
    y.a = x.a ∧ y.c = x.c ∧ y.b = x.far + stretch * (x.a - x.far) := by
  obtain ⟨⟨⟨k,z,u,hu⟩,h⟩,ht⟩ := x
  obtain ⟨⟨⟨l,w,v,hv⟩,j⟩,hw⟩ := y
  change k = .thin at hx
  change l = .thick at hy
  subst k; subst l
  have ht₅ : root^5 = 1 := primitive.pow_eq_one
  have ht₄ := root_rel
  cases h <;> cases j <;>
    simp [Pasted, Half.side, Half.kind, edge, Shape.mark, Corner.next,
      Tile.point, Shape.slope] at p <;>
    simp [Half.a,Half.b,Half.c,Half.far,Half.kind,apex,Tile.point,Shape.slope,stretch]
  all_goals obtain ⟨p,q⟩ := p
  all_goals grind only

theorem stretch_eq_golden : stretch = (Real.goldenRatio : ℂ) := by
  have conj : (starRingEnd ℂ) root = root^4 := by
    apply mul_right_cancel₀ (primitive.ne_zero (by decide))
    rw [Complex.conj_mul', primitive.norm'_eq_one (by decide), ← pow_succ]
    simp [primitive.pow_eq_one]
  have pair := Complex.add_conj root
  rw [conj, Bridge.root_re] at pair
  push_cast at pair
  have r : (Gardner.Robinson.ratio : ℂ) = Real.goldenRatio - 1 := by
    simp [Gardner.Robinson.ratio]
  unfold stretch
  linear_combination -root_rel + pair + r

open Gardner.Robinson in
def Half.triangle {T} (s : Half T) : Gardner.Robinson.Tile :=
  ⟨⟨Bridge.point s.a, Bridge.point s.b, Bridge.point s.c⟩,
    if s.kind = .thin then .thin else .thick⟩

/-- Determine the parent's ordered vertices from the thin child's
ordered vertices and whether it touches another thin child on AC. -/
def parentTriangle {T} (v : IsTiling T) (s : Half T) : Gardner.Robinson.Tile :=
  if (mate v .double s).kind = .thin then
    ⟨⟨Bridge.point s.far, Bridge.point s.c, Bridge.point s.a⟩,.thin⟩
  else
    ⟨⟨Bridge.point s.c, Bridge.point s.far,
      Bridge.point (s.far + stretch * (s.a - s.far))⟩,.thick⟩

private theorem cut_far {T} (x : Half T) :
    Gardner.Robinson.cut (Bridge.point x.far) (Bridge.point x.c) = Bridge.point x.b := by
  unfold Half.far
  rw [stretch_eq_golden]
  have rel := Gardner.Robinson.ratio_mul_golden
  have ratio : Gardner.Robinson.ratio = Real.goldenRatio - 1 := rfl
  ext <;> simp [Gardner.Robinson.cut,Bridge.point,Complex.mul_re,Complex.mul_im] <;> grind only

private theorem cut_long (a b : ℂ) :
    Gardner.Robinson.cut (Bridge.point b) (Bridge.point (b+stretch*(a-b))) = Bridge.point a := by
  rw [stretch_eq_golden]
  have rel := Gardner.Robinson.ratio_mul_golden
  ext <;> simp [Gardner.Robinson.cut,Bridge.point,Complex.mul_re,Complex.mul_im] <;> grind only

/-- Subdividing the recovered parent returns exactly the two or three
ordered triangles selected by the arrow matches, in substitution order. -/
theorem children_parentTriangle {T} (v : IsTiling T) (s : Half T) (hs : s.kind = .thin) :
    Gardner.Robinson.children (parentTriangle v s) =
      if (mate v .double s).kind = .thin then [s.triangle,(mate v .single s).triangle]
      else [(mate v .double s).triangle,(mate v .single s).triangle,s.triangle] := by
  have hsingle := thin_single_thick v s hs
  obtain ⟨a₁,b₁,c₁⟩ := single_geometry hs hsingle (mate_pasted v .single s)
  cases hdouble : (mate v .double s).kind
  · simp [parentTriangle,hdouble,Gardner.Robinson.children,Half.triangle,hs,hsingle,
      a₁,b₁,c₁,cut_far]
  · obtain ⟨a₂,c₂,b₂⟩ := double_geometry hs hdouble (mate_pasted v .double s)
    simp [parentTriangle,hdouble,Gardner.Robinson.children,Half.triangle,hs,hsingle,
      a₁,b₁,c₁,a₂,b₂,c₂,cut_long,cut_far]

def shrink : ℂ := (Gardner.Robinson.ratio : ℂ)

theorem shrink_mul_stretch : shrink * stretch = 1 := by
  rw [stretch_eq_golden,shrink]
  exact_mod_cast Gardner.Robinson.ratio_mul_golden

/-- Scale Cartesian coordinates about zero by the positive factor 1/φ. -/
def normalize (p : Gardner.Robinson.Point)  := Bridge.point (shrink * Bridge.coord p)

def normalizeTriangle (t : Robinson.Tile) : Robinson.Tile :=
  ⟨⟨normalize t.a,normalize t.b,normalize t.c⟩,t.kind⟩

end Gardner.Penrose.Matching
