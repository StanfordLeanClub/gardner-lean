module

public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Euclidean triangles and the straight cuts used in Robinson subdivision. -/
@[expose] public section

namespace Gardner.Robinson

noncomputable section

abbrev Point := ℝ × ℝ

/-- The fraction of an edge used in a golden cut, equal to `1/φ`. -/
def ratio : ℝ := Real.goldenRatio - 1

theorem ratio_pos : 0 < ratio := sub_pos.mpr Real.one_lt_goldenRatio

theorem ratio_lt_one : ratio < 1 := by unfold ratio; linarith [Real.goldenRatio_lt_two]

theorem ratio_sq : ratio ^ 2 = 1 - ratio := by
  unfold ratio
  nlinarith [Real.goldenRatio_sq]

theorem ratio_mul_golden : ratio * Real.goldenRatio = 1 := by
  unfold ratio
  nlinarith [Real.goldenRatio_sq]

def cut (a b : Point) : Point :=
  ((1-ratio)*a.1 + ratio*b.1, (1-ratio)*a.2 + ratio*b.2)

structure Triangle where
  a : Point
  b : Point
  c : Point

/-- Signed twice-area relative to an oriented line, with orientation
multiplier `s` to handle both hands of a tile. -/
def side (s : ℝ) (a b x : Point) : ℝ :=
  s * ((b.1-a.1)*(x.2-a.2) - (b.2-a.2)*(x.1-a.1))

def closedOn (s : ℝ) (t : Triangle) (x : Point) : Prop :=
  0 ≤ side s t.a t.b x ∧ 0 ≤ side s t.b t.c x ∧ 0 ≤ side s t.c t.a x

def openOn (s : ℝ) (t : Triangle) (x : Point) : Prop :=
  0 < side s t.a t.b x ∧ 0 < side s t.b t.c x ∧ 0 < side s t.c t.a x

/-- Closed triangle, using the three oriented edge half-planes. -/
def Contains (t : Triangle) (x : Point) := closedOn 1 t x ∨ closedOn (-1) t x

/-- Strict triangle interior, excluding all three boundary lines. -/
def Inside (t : Triangle) (x : Point) := openOn 1 t x ∨ openOn (-1) t x

private theorem cut_edges (s : ℝ) (a b c x : Point) :
    side s (cut a b) b x = (1-ratio)*side s a b x ∧
    side s a (cut a b) x = ratio*side s a b x ∧
    side s c (cut a b) x = (1-ratio)*side s c a x - ratio*side s b c x ∧
    side s (cut a b) c x = -((1-ratio)*side s c a x - ratio*side s b c x) := by
  simp only [side, cut]
  constructor <;> repeat' constructor
  all_goals ring

private theorem closed_split (s : ℝ) (a b c x : Point) :
    closedOn s ⟨a,b,c⟩ x ↔
      closedOn s ⟨c,cut a b,b⟩ x ∨ closedOn s ⟨cut a b,c,a⟩ x := by
  obtain ⟨e₁,e₂,e₃,e₄⟩ := cut_edges s a b c x
  have h := ratio_pos
  have h' : 0 < 1-ratio := sub_pos.mpr ratio_lt_one
  simp only [closedOn, e₁, e₂, e₃, e₄, mul_nonneg_iff_of_pos_left h,
    mul_nonneg_iff_of_pos_left h', neg_nonneg]
  constructor
  · rintro ⟨hw,hu,hv⟩
    rcases le_total (ratio * side s b c x) ((1-ratio) * side s c a x) with hcut | hcut
    · exact Or.inl ⟨by linarith only [hcut],hw,hu⟩
    · exact Or.inr ⟨by linarith only [hcut],hv,hw⟩
  · rintro (⟨he,hw,hu⟩ | ⟨he,hv,hw⟩)
    · exact ⟨hw,hu,(mul_nonneg_iff_of_pos_left h').mp (by linarith [mul_nonneg h.le hu])⟩
    · exact ⟨hw,(mul_nonneg_iff_of_pos_left h).mp (by linarith [mul_nonneg h'.le hv]),hv⟩

private theorem open_split (s : ℝ) (a b c x : Point) :
    (openOn s ⟨c,cut a b,b⟩ x ∨ openOn s ⟨cut a b,c,a⟩ x) →
      openOn s ⟨a,b,c⟩ x := by
  obtain ⟨e₁,e₂,e₃,e₄⟩ := cut_edges s a b c x
  have h := ratio_pos
  have h' : 0 < 1-ratio := sub_pos.mpr ratio_lt_one
  simp only [openOn, e₁, e₂, e₃, e₄, mul_pos_iff_of_pos_left h,
    mul_pos_iff_of_pos_left h', neg_pos]
  rintro (⟨he,hw,hu⟩ | ⟨he,hv,hw⟩)
  · exact ⟨hw,hu,(mul_pos_iff_of_pos_left h').mp (by linarith [mul_pos h hu])⟩
  · exact ⟨hw,(mul_pos_iff_of_pos_left h).mp (by linarith [mul_pos h' hv]),hv⟩

theorem split_cover (a b c x : Point) :
    Contains ⟨a,b,c⟩ x ↔ Contains ⟨c,cut a b,b⟩ x ∨ Contains ⟨cut a b,c,a⟩ x := by
  unfold Contains
  rw [closed_split 1 a b c, closed_split (-1) a b c]
  tauto

theorem split_inside (a b c x : Point)
    (h : Inside ⟨c,cut a b,b⟩ x ∨ Inside ⟨cut a b,c,a⟩ x) : Inside ⟨a,b,c⟩ x := by
  rcases h with (h|h)|(h|h)
  · exact Or.inl (open_split _ _ _ _ _ (Or.inl h))
  · exact Or.inr (open_split _ _ _ _ _ (Or.inl h))
  · exact Or.inl (open_split _ _ _ _ _ (Or.inr h))
  · exact Or.inr (open_split _ _ _ _ _ (Or.inr h))

theorem split_disjoint (a b c x : Point) :
    ¬(Inside ⟨c,cut a b,b⟩ x ∧ Inside ⟨cut a b,c,a⟩ x) := by
  have h := ratio_pos
  have h' : 0 < 1-ratio := sub_pos.mpr ratio_lt_one
  have neg (p q : Point) : side (-1) p q x = -side 1 p q x := by simp [side]
  obtain ⟨e₁,e₂,e₃,e₄⟩ := cut_edges 1 a b c x
  simp only [Inside, openOn, neg, e₁, e₂, e₃, e₄, mul_pos_iff_of_pos_left h,
    mul_pos_iff_of_pos_left h', neg_pos, neg_neg]
  rintro ⟨(⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩), (⟨h₄,h₅,h₆⟩|⟨h₄,h₅,h₆⟩)⟩
  all_goals first | linarith | linarith [mul_pos h h₂] | linarith [mul_pos h' h₆]

theorem contains_cycle (a b c x : Point) : Contains ⟨a,b,c⟩ x ↔ Contains ⟨b,c,a⟩ x := by
  unfold Contains closedOn
  tauto

theorem inside_cycle (a b c x : Point) : Inside ⟨a,b,c⟩ x ↔ Inside ⟨b,c,a⟩ x := by
  unfold Inside openOn
  tauto

private theorem side_reverse (s : ℝ) (a b x : Point) : side s a b x = side (-s) b a x := by
  unfold side
  ring

theorem contains_reverse (a b c x : Point) : Contains ⟨a,b,c⟩ x ↔ Contains ⟨c,b,a⟩ x := by
  unfold Contains closedOn
  simp only
  rw [side_reverse 1 a b, side_reverse 1 b c, side_reverse 1 c a,
    side_reverse (-1) a b, side_reverse (-1) b c, side_reverse (-1) c a]
  simp only [neg_neg]
  tauto

theorem inside_reverse (a b c x : Point) : Inside ⟨a,b,c⟩ x ↔ Inside ⟨c,b,a⟩ x := by
  unfold Inside openOn
  simp only
  rw [side_reverse 1 a b, side_reverse 1 b c, side_reverse 1 c a,
    side_reverse (-1) a b, side_reverse (-1) b c, side_reverse (-1) c a]
  simp only [neg_neg]
  tauto

end
end Gardner.Robinson
