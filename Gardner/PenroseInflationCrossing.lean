module
public import Gardner.PenroseInflationGap
public import Gardner.PenroseFrame

/-! Actual grid crossings under de Bruijn's change of offsets. The test uses
only the two incident lines and the three open strips at a crossing. -/
@[expose] public section
noncomputable section
namespace Gardner.Penrose.Inflation
open Gardner.Robinson

def rotate {R : Type*} (v : Index → R) (i : Index) := fun l : Index => v (i+l)

theorem sum_rotate {R : Type*} [AddCommMonoid R] (v : Index → R) (i : Index) :
    ∑ l, rotate v i l = ∑ l, v l := Equiv.sum_comp (Equiv.addLeft i) v

theorem sum_triple {R : Type*} [AddCommMonoid R] (v : Index → R) :
    ∑ l, triple v l = (∑ l, v l) + (∑ l, v l) + ∑ l, v l := by
  have hm := sum_rotate v (-1)
  have hp := sum_rotate v 1
  simp only [rotate, add_comm (-1 : Index), ← sub_eq_add_neg, add_comm (1 : Index)] at hm hp
  simp only [triple, Finset.sum_add_distrib, hm, hp]

def stripGap (γ : Index → ℝ) (i : Index) (k : Labels) (z : ℂ) (l : Index) :=
  k l - (projection z (i+l) + γ (i+l))

/-- The integers k are written in cyclic order starting at family i.
Exactly the two specified lower walls meet at z. -/
def Crosses (γ : Index → ℝ) (i : Index) (k : Labels) (thin upper : Bool) : Prop :=
  (∑ l, k l) = height upper ∧ ∃ z : ℂ,
    stripGap γ i k z 0 = 0 ∧ stripGap γ i k z (step thin) = 0 ∧
    ∀ l, l ≠ 0 → l ≠ step thin → 0 < stripGap γ i k z l ∧ stripGap γ i k z l < 1

private theorem simplex (thin upper : Bool) (e : Index → ℝ) (h₀ : e 0 = 0)
    (hs : e (step thin) = 0) (sum : ∑ l, e l = (height upper : ℝ))
    (he : ∀ l, l ≠ 0 → l ≠ step thin → 0 < e l ∧ e l < 1) :
    ∃ w : Fin 3 → ℝ, (∑ n, w n) = 1 ∧ (∀ n, 0 < w n) ∧
      ∀ l, e l = ∑ n, w n * (extreme thin upper n l : ℝ) := by
  let w n := if upper then 1 - e (freeAxis thin n) else e (freeAxis thin n)
  have free : ∀ b n, freeAxis b n ≠ 0 ∧ freeAxis b n ≠ step b := by decide
  refine ⟨w, ?_, ?_, ?_⟩
  · cases thin <;> cases upper <;>
      simp [w, step, freeAxis, height, Fin.sum_univ_succ, h₀] at * <;> linarith
  · intro n
    obtain ⟨lo,hi⟩ := he _ (free thin n).1 (free thin n).2
    dsimp [w]; split <;> linarith
  · intro l
    cases thin <;> cases upper <;> fin_cases l <;>
      norm_num [w, extreme, freeAxis, height, step, Fin.sum_univ_succ, h₀] at * <;> linarith

theorem realize_interp (base : Index) (thin : Bool) (a b : ℝ) :
    ∃ z : ℂ, ∀ l : Index, projection z (base+l) = interpolate ratio thin a b l := by
  cases thin
  · exact Frame.realize base a b
  · obtain ⟨z,h⟩ := Frame.realize base a ((1+ratio)*(a+b))
    refine ⟨z, fun l => ?_⟩
    rw [h]
    fin_cases l <;> simp [Frame.coordinates,interpolate] <;>
      first | linear_combination (a+b) * ratio_sq | linear_combination -(a+b) * ratio_sq | ring

private theorem projection_triple (z : ℂ) (l : Index) :
    triple (projection z) l = projection ((Real.goldenRatio : ℂ)*z) l := by
  have h := congrArg (fun d : ℂ => (z*star d).re) (Frame.triple_direction l)
  simp [triple, projection, mul_add, mul_assoc, mul_comm] at h ⊢
  exact h

private theorem rot_triple {R : Type*} [Add R] (v : Index → R) (i l : Index) :
    triple (rotate v i) l = triple v (i+l) := by simp [triple,rotate,add_assoc,add_sub_assoc]

theorem interp_wall (t : Bool) (a b : ℝ) :
    interpolate ratio t a b 0 = a ∧ interpolate ratio t a b (step t) = b := by
  cases t <;> simp [interpolate,step]

/-- Each entry of the subdivision certificate is realized by a crossing of
the fine pentagrid with offsets γⱼ₋₁ + γⱼ + γⱼ₊₁. -/
theorem child_crosses {γ : Index → ℝ} (balanced : ∑ l, γ l = 0) {i k thin upper second}
    (parent : Crosses γ i k thin upper) {f : Face} (hf : f ∈ faces thin upper second) :
    Crosses (triple γ) (i+f.axis) (rotate (triple k + f.offset) f.axis) f.thin f.upper := by
  obtain ⟨heightK, z, hz, hs, strict⟩ := parent
  let e := stripGap γ i k z
  have es : ∑ l, e l = (height upper : ℝ) := by
    have hp := sum_rotate (projection z) i
    have hg := sum_rotate γ i
    simp only [rotate] at hp hg
    simp [e,stripGap,Finset.sum_sub_distrib, Finset.sum_add_distrib, hp,hg,
      sum_projection,balanced,← Int.cast_sum,heightK]
  obtain ⟨w, hw, pos, comb⟩ := simplex thin upper e hz hs es strict
  let v l := (f.offset l : ℝ) + triple e l
  obtain ⟨u, hu⟩ := realize_interp (i+f.axis) f.thin (v f.axis) (v (f.axis+step f.thin))
  let Z := (Real.goldenRatio : ℂ)*z+u
  have evalGap (l : Index) :
      stripGap (triple γ) (i+f.axis) (rotate (triple k + f.offset) f.axis) Z l =
      gap f ratio e (f.axis+l) := by
    let j := f.axis+l
    have identity : triple e j = ((triple k j : ℤ) : ℝ) -
        (projection ((Real.goldenRatio : ℂ)*z) (i+j) + triple γ (i+j)) := by
      rw [← projection_triple, ← rot_triple (projection z), ← rot_triple γ]
      simp [triple,e,stripGap,rotate]; ring
    simp only [stripGap,rotate,Pi.add_apply, Int.cast_add, Z, gap, add_sub_cancel_left]
    rw [show projection ((Real.goldenRatio : ℂ)*z+u) (i+f.axis+l) =
        projection ((Real.goldenRatio : ℂ)*z) (i+(f.axis+l)) + projection u (i+f.axis+l) by
          simp [projection, add_mul, add_assoc], hu l]
    change _ = v j - _
    dsimp only [v]; rw [identity]; dsimp only [j]; rw [add_assoc i f.axis l]; ring
  refine ⟨?_, Z, ?_, ?_, ?_⟩
  · simp only [sum_rotate, Pi.add_apply, Finset.sum_add_distrib, sum_triple, heightK]
    linarith [(sample_bounds thin upper second f hf).1]
  · rw [evalGap,add_zero]; simp [gap,(interp_wall f.thin _ _).1]
  · rw [evalGap]; simp [gap,(interp_wall f.thin _ _).2]
  · intro l h₁ h₂
    rw [evalGap]
    have e_eq : e = _ := funext comb
    rw [e_eq]
    exact fine_gap hf w hw pos (by simpa using h₁) (by simpa using h₂)

end Gardner.Penrose.Inflation
