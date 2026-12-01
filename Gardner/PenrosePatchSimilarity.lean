module
public import Gardner.PenroseInflationGeometry
public import Gardner.PenrosePlane
import Mathlib.Tactic.FieldSimp

/-! Similarities between ordered Robinson prototiles and their finite patches. -/
@[expose] public section
noncomputable section
namespace Gardner.Penrose.Inflation
open Gardner.Robinson Bridge

def reflect (mirror : Bool) (z : ℂ) : ℂ := if mirror then star z else z

structure Similarity where
  mirror : Bool
  factor : ℂ
  factor_ne : factor ≠ 0
  origin : ℂ

def Similarity.map (g : Similarity) (x : Point) :=
  point (g.factor * reflect g.mirror (coord x) + g.origin)

def mapTriangle (F : Point → Point) (t : Tile) : Tile :=
  ⟨⟨F t.a, F t.b, F t.c⟩, t.kind⟩

private theorem point_coord (p : Point) : point (coord p) = p := rfl

private theorem edge_norm (a b : Point) :
    Complex.normSq (coord b - coord a) = distanceSq a b := by
  simp [Complex.normSq_apply,coord,distanceSq]; ring

private theorem norm_pair {x y : ℂ} (h : Complex.normSq x = Complex.normSq y)
    (hx : Complex.normSq (x-1) = Complex.normSq (y-1)) :
    ∃ m, reflect m x = y := by
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,
    Complex.one_im,sub_zero] at h hx
  have re : x.re = y.re := by nlinarith
  rw [re] at h
  have sqr : (x.im-y.im)*(x.im+y.im) = 0 := by nlinarith
  rcases mul_eq_zero.mp sqr with pos|neg
  · exact ⟨false,Complex.ext re (sub_eq_zero.mp pos)⟩
  · refine ⟨true, Complex.ext re ?_⟩
    change -x.im = y.im
    linarith

/-- The ordered apex and base endpoints determine a similarity, allowing
reflection, between any two Robinson triangles of the same kind. -/
theorem similar_prototiles {t u : Tile} {s r : ℝ} (ht : HasShape t s) (hu : HasShape u r)
    (kind : t.kind = u.kind) : ∃ g : Similarity, mapTriangle g.map t = u := by
  let A (t : Tile) := coord t.b - coord t.a
  let B (t : Tile) := coord t.c - coord t.a
  let Z (t : Tile) := B t / A t
  have norms {t : Tile} {s : ℝ} (h : HasShape t s) :
      A t ≠ 0 ∧ Complex.normSq (Z t) = 1 ∧ Complex.normSq (Z t - 1) =
        (if t.kind = .thin then ratio^2 else (1+ratio)^2) := by
    have a : Complex.normSq (A t) = s := (edge_norm ..).trans h.2.1
    have b : Complex.normSq (B t) = s := (edge_norm ..).trans h.2.2.1
    have c : B t - A t = coord t.c - coord t.b := by dsimp [A,B]; ring
    have ne : A t ≠ 0 := by intro e; rw [e,map_zero] at a; linarith [h.1]
    refine ⟨ne,by simp [Z,map_div₀,a,b,h.1.ne'],?_⟩
    rw [show Z t-1 = (B t-A t)/A t by dsimp [Z]; field_simp]
    rw [map_div₀,c,edge_norm,a,h.2.2.2]
    cases t.kind <;> simp [h.1.ne']
  obtain ⟨nt,ht₁,ht₂⟩ := norms ht
  obtain ⟨nu,hu₁,hu₂⟩ := norms hu
  obtain ⟨m,eq⟩ := norm_pair (ht₁.trans hu₁.symm) (ht₂.trans (kind ▸ hu₂.symm))
  let f := reflect m
  have sub (a b) : f (a-b) = f a-f b := by cases m <;> simp [f,reflect]
  have div (a b) : f (a/b) = f a/f b := by cases m <;> simp [f,reflect]
  have den : f (A t) ≠ 0 := by cases m <;> simpa [f,reflect] using nt
  let k := A u / f (A t)
  have first : k * f (A t) = A u := div_mul_cancel₀ _ den
  have second : k * f (B t) = B u := by
    change f (B t / A t) = B u / A u at eq
    rw [div,div_eq_div_iff den nu] at eq
    dsimp [k]; field_simp; linear_combination eq
  let g : Similarity := ⟨m,k,div_ne_zero nu den,coord u.a-k*f (coord t.a)⟩
  have mapAt (x y) (e : k * f (coord x-coord t.a) = coord y - coord u.a) : g.map x = y := by
    rw [sub,mul_sub] at e
    change point (k*f (coord x)+(coord u.a-k*f (coord t.a))) = y
    rw [show k*f (coord x)+(coord u.a-k*f (coord t.a)) = coord y by linear_combination e]
    rfl
  have ma : g.map t.a = u.a := mapAt _ _ (by rw [sub]; ring)
  have mb := mapAt _ _ first
  have mc := mapAt _ _ second
  refine ⟨g,?_⟩
  cases u; simp only [mapTriangle,ma,mb,mc,kind]

theorem Similarity.map_cut (g : Similarity) (a b : Point) : g.map (cut a b) = cut (g.map a) (g.map b) := by
  obtain ⟨m,k,_,c⟩ := g
  cases m <;> ext <;> simp [Similarity.map,reflect,coord,point,cut,Complex.mul_re,Complex.mul_im] <;> ring

theorem map_children {F : Point → Point} (cutF : ∀ a b, F (cut a b) = cut (F a) (F b)) (t : Tile) :
    (children t).map (mapTriangle F) = children (mapTriangle F t) := by
  obtain ⟨s,k⟩ := t
  cases k <;> simp [children,mapTriangle,cutF]

theorem Similarity.expand (g : Similarity) : ∃ h : Similarity, ∀ t, mapTriangle h.map t =
    expandTile (mapTriangle g.map t) := by
  let r : ℂ := Real.goldenRatio
  have hr : r ≠ 0 := Complex.ofReal_ne_zero.mpr Real.goldenRatio_ne_zero
  refine ⟨⟨g.mirror,r*g.factor,mul_ne_zero hr g.factor_ne,r*g.origin⟩,fun t => ?_⟩
  have eq (z : ℂ) : point (r*g.factor*z+r*g.origin) = Real.goldenRatio • point (g.factor*z+g.origin) := by
    rw [mul_assoc,← mul_add]
    ext <;> simp [point,r]
  simp [mapTriangle,Similarity.map,expandTile,eq]

end Gardner.Penrose.Inflation
