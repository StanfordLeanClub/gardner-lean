module
public import Gardner.PenroseInflationCrossing

/-! Regularity is preserved in both directions by the change of pentagrid
parameters. A singularity occurs exactly when a fivefold projection
recurrence has discrepancy in the quadratic integer ring ℤ[1/φ]. -/
@[expose] public section
noncomputable section
namespace Gardner.Penrose.Inflation
open Gardner.Robinson

def discrepancy (γ : Index → ℝ) (i : Index) :=
  γ (i-1) + γ (i+1) - ratio*γ i

private def Resonant (γ : Index → ℝ) : Prop :=
  ∃ (i : Index) (a b : ℤ), discrepancy γ i = a + ratio*b

private theorem five_sum (v : Index → ℝ) (i : Index) :
    v (i-2) + v (i-1) + v i + v (i+1) + v (i+2) = ∑ l, v l := by
  rw [← sum_rotate v i]
  simp only [Fin.sum_univ_succ,rotate]
  have m₁ : i-1 = i+4 := by fin_cases i <;> rfl
  have m₂ : i-2 = i+3 := by fin_cases i <;> rfl
  rw [m₁,m₂]
  simp; ring

private theorem line_of_value {γ : Index → ℝ} {z : ℂ} {i : Index} {n : ℤ}
    (h : projection z i + γ i = n) : OnLine γ z i := by simp [OnLine,address,h]

private theorem irregular_of_resonant {γ : Index → ℝ} (res : Resonant γ) : ¬Regular γ := by
  obtain ⟨i,a,b,e⟩ := res
  obtain ⟨z,h⟩ := Frame.realize (i-1) (-γ (i-1)) (-b - γ i)
  have left : projection z (i-1) = -γ (i-1) := by simpa [Frame.coordinates] using h 0
  have mid : projection z i = -b - γ i := by simpa [Frame.coordinates] using h 1
  have right := Frame.proj_step z i
  unfold discrepancy at e
  have eq₀ : projection z (i-1)+γ (i-1) = (0 : ℤ) := by rw [left]; simp
  have eq₁ : projection z i + γ i = ((-b : ℤ) : ℝ) := by rw [mid]; push_cast; ring
  have eq₂ : projection z (i+1) + γ (i+1) = (a : ℝ) := by
    rw [left,mid] at right
    linear_combination e + right
  have ne : ∀ j : Index, j-1 ≠ j ∧ j ≠ j+1 ∧ j+1 ≠ j-1 := by decide
  exact fun reg => reg z _ _ _ (ne i).1 (ne i).2.1 (ne i).2.2
    ⟨line_of_value eq₀,line_of_value eq₁,line_of_value eq₂⟩

private theorem resonant_of_irregular {γ : Index → ℝ} (bal : ∑ l, γ l = 0)
    (nonreg : ¬ Regular γ) : Resonant γ := by
  unfold Regular at nonreg
  push Not at nonreg
  obtain ⟨z,i,j,k,ij,jk,ki,hi,hj,hk⟩ := nonreg
  obtain ⟨m,d,hd,subset⟩ := three_indices i j k ij jk ki
  let v l := projection z l + γ l
  have line (l : Index) (hl : l = m-d ∨ l = m ∨ l = m+d) :
      v l = (address γ z l : ℝ) := by
    rcases subset l hl with rfl|rfl|rfl <;> assumption
  have vm := line m (Or.inr (Or.inl rfl))
  have vl := line (m-d) (Or.inl rfl)
  have vr := line (m+d) (Or.inr (Or.inr rfl))
  have zero : ∑ l, v l = 0 := by simp [v,Finset.sum_add_distrib,bal,sum_projection]
  have integral : ∃ a : ℤ, v (m-1) + v (m+1) = a := by
    rcases hd with rfl|rfl
    · exact ⟨_, by rw [vl,vr,← Int.cast_add]⟩
    · refine ⟨-(address γ z (m-2) + address γ z m + address γ z (m+2)), ?_⟩
      have eqn := five_sum v m
      rw [zero, vl,vm,vr] at eqn
      push_cast; linarith
  obtain ⟨a,ha⟩ := integral
  refine ⟨m,a,-address γ z m,?_⟩
  dsimp [v] at vm ha
  unfold discrepancy
  push_cast
  linear_combination ha - ratio*vm - Frame.proj_step z m

/-- On the balanced hyperplane the exceptional parameters are a countable
union of affine hyperplanes. -/
theorem regular_iff_discrepancy {γ : Index → ℝ} (bal : ∑ l, γ l = 0) :
    Regular γ ↔ ∀ (i : Index) (a b : ℤ), discrepancy γ i ≠ a + ratio*b := by
  constructor
  · intro reg i a b h; exact irregular_of_resonant ⟨i,a,b,h⟩ reg
  · intro h; by_contra bad
    obtain ⟨i,a,b,e⟩ := resonant_of_irregular bal bad
    exact h i a b e

private theorem discrepancy_triple {γ : Index → ℝ} (bal : ∑ l, γ l = 0) (i : Index) :
    discrepancy (triple γ) i = -ratio*discrepancy γ i := by
  have sum := five_sum γ i
  rw [bal] at sum
  unfold discrepancy triple
  have h₁ : i-1-1 = i-2 := by abel
  have h₂ : i+1+1 = i+2 := by abel
  simp only [sub_add_cancel,add_sub_cancel_right,h₁,h₂]
  linear_combination sum - γ i * ratio_sq

theorem regular_triple_iff {γ : Index → ℝ} (bal : ∑ l, γ l = 0) :
    Regular (triple γ) ↔ Regular γ := by
  have bal' : ∑ l, triple γ l = 0 := by rw [sum_triple,bal]; norm_num
  constructor
  · intro reg
    by_contra nonreg
    obtain ⟨i,a,b,h⟩ := resonant_of_irregular bal nonreg
    apply irregular_of_resonant (γ := triple γ) _ reg
    refine ⟨i,-b,b-a,?_⟩
    rw [discrepancy_triple bal,h]
    push_cast
    linear_combination -(b : ℝ)*ratio_sq
  · intro reg
    by_contra nonreg
    obtain ⟨i,a,b,h⟩ := resonant_of_irregular bal' nonreg
    rw [discrepancy_triple bal] at h
    apply irregular_of_resonant (γ := γ) _ reg
    refine ⟨i,-a-b,-a,?_⟩
    push_cast
    linear_combination -(1+ratio)*h + (-(b : ℝ)-discrepancy γ i)*ratio_sq

/-- The inverse parameter change on the hyperplane of balanced offsets. -/
def neighbors (γ : Index → ℝ) (j : Index) := γ (j-1) + γ (j+1)

theorem sum_neighbors {γ : Index → ℝ} (bal : ∑ l, γ l = 0) :
    ∑ l, neighbors γ l = 0 := by
  have h := sum_triple γ
  simp only [triple,Finset.sum_add_distrib,bal,add_zero] at h
  simpa [neighbors,Finset.sum_add_distrib] using h

theorem parameter_inverse {γ : Index → ℝ} (bal : ∑ l, γ l = 0) :
    triple (neighbors γ) = γ ∧ neighbors (triple γ) = γ := by
  constructor <;> ext i <;> have h := five_sum γ i <;> rw [bal] at h <;>
    simp only [triple,neighbors,sub_add_cancel,add_sub_cancel_right,
      show i-1-1 = i-2 by abel, show i+1+1 = i+2 by abel] <;> linarith

theorem regular_neighbors_iff {γ : Index → ℝ} (bal : ∑ l, γ l = 0) :
    Regular (neighbors γ) ↔ Regular γ := by
  have h := regular_triple_iff (sum_neighbors bal)
  rwa [(parameter_inverse bal).1, iff_comm] at h

/-- After four steps the explicit pentagrid returns to the same line
families. The integer changes to the labels translate its dual tiling. -/
theorem four_steps_regularOffset (j : Index) :
    triple (triple (triple (triple regularOffset))) j =
      regularOffset j + ((![(-1),2,2,-1,-2] j : ℤ) : ℝ) := by
  let q (l : Index) : ℚ := if l = 4 then -4/5 else 1/5
  let shift : Index → ℤ := ![-1,2,2,-1,-2]
  have cert : ∀ l, triple (triple (triple (triple q))) l = q l + shift l := by decide +kernel
  have repr (l) : regularOffset l = (q l : ℝ) := by
    by_cases e : l = 4 <;> norm_num [q,regularOffset,e]
  have c := congrArg (Rat.cast (K := ℝ)) (cert j)
  simpa only [triple, Rat.cast_add,Rat.cast_intCast, ← repr] using c

end Gardner.Penrose.Inflation
