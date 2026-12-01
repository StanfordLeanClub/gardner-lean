module
public import Gardner.PenroseTiling
public import Gardner.PenroseSubdivision
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Module

/-! Diagonal bisection of the regular pentagrid's rhombs into Robinson triangles. -/
@[expose] public section
noncomputable section
namespace Gardner.Penrose.Bridge
open Set Gardner.Robinson

def point (z : ℂ) : Point := (z.re, z.im)
def coord (p : Point) : ℂ := ⟨p.1, p.2⟩

@[simp] theorem coord_point (z : ℂ) : coord (point z) = z := rfl

/-- A choice of cyclic edge directions for one rhomb. -/
structure Frame (s : Set ℂ) where
  v : ℂ
  u : ℂ
  unit : ‖u‖ = 1
  d : ℕ
  step : d = 1 ∨ d = 2
  corners_eq : s = fourCorners v u (u * root^d)

def Frame.w {s} (f : Frame s) := f.u * root^f.d

/-- The base ends at the corner marked by the two double arrows. For a
height-one crossing this is the lower corner; for height two it is the
opposite corner, of height four (de Bruijn, 1981, §5). -/
def HeightOrdered {γ : Index → ℝ} {s : Set ℂ} (f : Frame s) : Prop :=
  ∃ z i j, i ≠ j ∧ OnLine γ z i ∧ OnLine γ z j ∧ s = corners γ z ∧
    let low := dualVertex γ z
    let high := low + (direction i + direction j)
    if (∑ k, address γ z k) = 1 then f.v = high ∧ f.v+f.u+f.w = low
    else f.v = low ∧ f.v+f.u+f.w = high

theorem exists_heightOrdered {γ : Index → ℝ} (regular : Regular γ) {s : Set ℂ} (hs : RhombAt γ s) :
    ∃ f : Frame s, HeightOrdered (γ := γ) f := by
  obtain ⟨z,i,j,ne,hi,hj,rfl⟩ := hs
  obtain ⟨u,hu,d,hd,diag,he⟩ := crossing_prototiles regular ne hi hj
  have hd' : d = 1 ∨ d = 2 := by simpa using hd
  let low := dualVertex γ z
  let w := u * root^d
  change u+w = direction i + direction j at diag
  by_cases h : (∑ k, address γ z k) = 1
  · have flip : corners γ z = fourCorners (low+u+w) (-u) ((-u)*root^d) := by
      rw [he]
      ext x
      simp only [fourCorners, neg_mul, mem_insert_iff, mem_singleton_iff]
      change (x = low ∨ x = low+u ∨ x = low+w ∨ x = low+u+w) ↔
        x = low+u+w ∨ x = low+u+w+-u ∨ x = low+u+w+-w ∨ x = low+u+w+-u+-w
      simp only [show low+u+w+-u = low+w by ring, show low+u+w+-w = low+u by ring,
        show low+w+-w = low by ring]
      tauto
    let f : Frame (corners γ z) := ⟨low+u+w,-u,by simpa using hu,d,hd',flip⟩
    refine ⟨f,z,i,j,ne,hi,hj,rfl,?_⟩
    simp only [h,ite_true]
    change low+u+w = low+(direction i + direction j) ∧ low+u+w+-u+(-u)*root^d = low
    rw [← diag, neg_mul]
    change _ ∧ low+u+w+-u+-w = low
    constructor <;> ring
  · let f : Frame (corners γ z) := ⟨low,u,hu,d,hd',he⟩
    refine ⟨f,z,i,j,ne,hi,hj,rfl,?_⟩
    simp only [h, ite_false]
    change low = low ∧ low+u+w = low+(direction i+direction j)
    exact ⟨rfl,by rw [← diag,add_assoc]⟩

def frameAt {γ : Index → ℝ} (regular : Regular γ) {s : Set ℂ} (hs : RhombAt γ s) : Frame s :=
  Classical.choose (exists_heightOrdered regular hs)

theorem frameAt_ordered {γ : Index → ℝ} (regular : Regular γ) {s : Set ℂ} (hs : RhombAt γ s) :
    HeightOrdered (γ := γ) (frameAt regular hs) := Classical.choose_spec (exists_heightOrdered regular hs)

abbrev frame {s : Set ℂ} (hs : Rhomb s) : Frame s := frameAt regularOffset_no_triple hs

/-- The two triangles share the diagonal from v to v+u+w. -/
def Frame.half {s} (f : Frame s) (second : Bool) : Tile :=
  ⟨⟨point (f.v + (if second then f.w else f.u)), point f.v, point (f.v+f.u+f.w)⟩,
    if f.d = 1 then .thick else .thin⟩

def cornersOf (t : Tile) : Set ℂ := {coord t.a, coord t.b, coord t.c}

private theorem distance (x y : ℂ) : distanceSq (point x) (point y) = Complex.normSq (x-y) := by
  simp [distanceSq, point, Complex.normSq_apply, pow_two]

theorem root_re : root.re = ratio / 2 := by
  have e : 2 * (Real.pi : ℂ) * Complex.I / 5 = (2 * Real.pi / 5 : ℝ) * Complex.I := by
    push_cast
    ring
  rw [root, e, Complex.exp_ofReal_mul_I_re]
  rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul, Real.cos_pi_div_five]
  unfold ratio Real.goldenRatio
  nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (5 : ℝ))]

private theorem unit_root : Complex.normSq root = 1 := by
  rw [Complex.normSq_eq_norm_sq, Complex.norm_eq_one_of_pow_eq_one primitive.pow_eq_one (by decide)]
  norm_num

private theorem diag (d : ℕ) (hd : d = 1 ∨ d = 2) :
    Complex.normSq (1+root^d) = if d = 1 then (1+ratio)^2 else ratio^2 := by
  have unit : root.re * root.re + root.im * root.im = 1 := unit_root
  have two : (root^2).re = -(1+ratio)/2 := by
    rw [sq, Complex.mul_re]
    nlinarith [root_re, ratio_sq, congrArg (· ^ 2) root_re]
  have aux (z : ℂ) (hz : Complex.normSq z = 1) : Complex.normSq (1+z) = 2+2*z.re := by
    change z.re*z.re+z.im*z.im = 1 at hz
    simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.add_im,
      Complex.one_im, zero_add]
    nlinarith
  rcases hd with rfl | rfl
  · simp [aux _ unit_root, root_re]; nlinarith [ratio_sq]
  · have h₂ : Complex.normSq (root^2) = 1 := by rw [map_pow, unit_root]; norm_num
    simp [aux _ h₂, two]; nlinarith [ratio_sq]

theorem half_shape {s} (f : Frame s) (i : Bool) : HasShape (f.half i) 1 := by
  have hu : Complex.normSq f.u = 1 := by rw [Complex.normSq_eq_norm_sq, f.unit]; norm_num
  have hw : Complex.normSq f.w = 1 := by simp [Frame.w, map_mul, map_pow, hu, unit_root]
  have hd : Complex.normSq (f.u+f.w) = if f.d = 1 then (1+ratio)^2 else ratio^2 := by
    rw [Frame.w, ← mul_one_add, map_mul, hu, one_mul, diag _ f.step]
  cases i <;> rcases f.step with h|h <;>
    simp [Frame.half, h, HasShape, distance, show f.v - (f.v+f.u+f.w) = -(f.u+f.w) by ring,
      show f.v+f.u - (f.v+f.u+f.w) = -f.w by ring,
      show f.v+f.w - (f.v+f.u+f.w) = -f.u by ring, hu, hw] <;> rw [show -f.w + -f.u = -(f.u+f.w) by ring, Complex.normSq_neg, hd] <;> simp [h]

theorem corners_halves {s} (f : Frame s) :
    cornersOf (f.half false) ∪ cornersOf (f.half true) = s := by
  apply Eq.trans _ f.corners_eq.symm
  ext
  simp [cornersOf, Frame.half, fourCorners, Frame.w]
  tauto

variable {γ : Index → ℝ} (regular : Regular γ)

def InTriangulation (t : Tile) : Prop :=
  ∃ s, ∃ hs : RhombAt γ s, ∃ i, t = (frameAt regular hs).half i

/-- Complete the rhomb by reflecting the apex in the midpoint of its base. -/
def parentCorners (t : Tile) : Set ℂ :=
  insert (coord t.b + coord t.c - coord t.a) (cornersOf t)

theorem parentCorners_half {s} (f : Frame s) (i : Bool) :
    parentCorners (f.half i) = s := by
  apply Eq.trans _ f.corners_eq.symm
  cases i <;> ext x <;>
    simp only [parentCorners, Frame.half, Bool.false_eq_true, ite_false, ite_true,
      cornersOf, coord_point, fourCorners, mem_insert_iff, mem_singleton_iff,
      show f.v + (f.v+f.u+f.w) - (f.v+f.u) = f.v+f.w by ring,
      show f.v + (f.v+f.u+f.w) - (f.v+f.w) = f.v+f.u by ring] <;>
    change _ ↔ x = f.v ∨ x = f.v+f.u ∨ x = f.v+f.w ∨ x = f.v+f.u+f.w <;> tauto

/-- Joining the halves recovers the entire original unlabelled pentagrid tiling. -/
theorem rhomb_iff_parent (s : Set ℂ) :
    RhombAt γ s ↔ ∃ t, InTriangulation regular t ∧ parentCorners t = s := by
  constructor
  · intro hs
    exact ⟨_,⟨s,hs,false,rfl⟩,parentCorners_half (frameAt regular hs) false⟩
  · rintro ⟨_,⟨r,hr,i,rfl⟩,he⟩
    rw [parentCorners_half] at he
    exact he ▸ hr

theorem triangle_shape {t : Tile} (h : InTriangulation regular t) : HasShape t 1 := by
  obtain ⟨s,hs,i,rfl⟩ := h
  exact half_shape _ _

theorem vertices_eq (z : ℂ) :
    (∃ t, InTriangulation regular t ∧ z ∈ cornersOf t) ↔ z ∈ vertices γ := by
  rw [is_vertex_iff_cornerAt]
  constructor
  · rintro ⟨t,⟨s,hs,i,rfl⟩,hz⟩
    refine ⟨s,hs,?_⟩
    rw [← corners_halves (frameAt regular hs)]
    cases i
    · exact Or.inl hz
    · exact Or.inr hz
  · rintro ⟨s,hs,hz⟩
    rw [← corners_halves (frameAt regular hs)] at hz
    rcases hz with h|h
    · exact ⟨_,⟨s,hs,false,rfl⟩,h⟩
    · exact ⟨_,⟨s,hs,true,rfl⟩,h⟩

/-- Even after forgetting triangle labels and vertex order, a translation
preserving these corner triples is zero. -/
theorem triangulation_aperiodic (v : ℂ)
    (preserves : ∀ t, InTriangulation regular t → ∃ u, InTriangulation regular u ∧
      cornersOf u = (· + v) '' cornersOf t) : v = 0 := by
  apply no_translation_period γ
  intro z hz
  obtain ⟨t, ht, hzt⟩ := (vertices_eq regular z).mpr hz
  obtain ⟨u, hu, he⟩ := preserves t ht
  exact (vertices_eq regular _).mp ⟨u, hu, he ▸ mem_image_of_mem _ hzt⟩

end Gardner.Penrose.Bridge
