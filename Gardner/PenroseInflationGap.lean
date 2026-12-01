module
public import Gardner.PenroseInflationCertificate
import Mathlib.Tactic.Linarith

/-! Extension of the finite crossing tests from simplex vertices to every
regular crossing, by affine interpolation in the three free strip gaps. -/
@[expose] public section
noncomputable section
namespace Gardner.Penrose.Inflation
open Gardner.Robinson

private theorem interp_sum (r : ℝ) (t : Bool) (j : Index) {ι : Type*} [Fintype ι]
    (w a b : ι → ℝ) :
    interpolate r t (∑ k, w k * a k) (∑ k, w k * b k) j =
      ∑ k, w k * interpolate r t (a k) (b k) j := by
  cases t <;> fin_cases j <;>
    simp [interpolate, mul_add, mul_sub, Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, mul_left_comm, mul_comm] <;> ring

private theorem interp_mix (t : Bool) (j : Index) (lo hi a b p q : ℝ) (h : p+q=1) :
    interpolate (p*lo+q*hi) t a b j =
    p * interpolate lo t a b j + q * interpolate hi t a b j := by
  have eq : q = 1-p := by linarith
  subst q
  cases t <;> fin_cases j <;> simp [interpolate] <;> ring

private theorem gap_sum {ι : Type*} [Fintype ι] (f : Face) (r : ℝ) (j : Index)
    (w : ι → ℝ) (e : ι → Index → ℝ) (hw : ∑ k, w k = 1) :
    gap f r (fun l => ∑ k, w k * e k l) j = ∑ k, w k * gap f r (e k) j := by
  have collect (l : Index) :
      (f.offset l : ℝ) + triple (fun l => ∑ k, w k * e k l) l =
        ∑ k, w k * ((f.offset l : ℝ) + triple (e k) l) := by
    simp [triple, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw, add_assoc]
  simp only [gap, collect, interp_sum, mul_sub, Finset.sum_sub_distrib]

private theorem sample_cast (f : Face) (thin upper : Bool) (n : Fin 3) (b : Bool) (j : Index) :
    (sample f thin upper n b j : ℝ) =
      gap f (endpoint b : ℝ) (fun l => extreme thin upper n l) j := by
  unfold sample gap
  generalize (j-f.axis) = l
  cases h : f.thin <;> fin_cases l <;> simp [interpolate, triple]

/-- The measured gaps at a coarse crossing determine the fine gaps at a
specified child. Every unselected line is strictly between strip walls. -/
theorem fine_gap {thin upper second : Bool} {f : Face} (hf : f ∈ faces thin upper second)
    (w : Fin 3 → ℝ) (hw : ∑ k, w k = 1) (positive : ∀ k, 0 < w k)
    {j : Index} (hi : j ≠ f.axis) (hj : j ≠ f.axis + step f.thin) :
    let e l := ∑ k, w k * (extreme thin upper k l : ℝ)
    0 < gap f ratio e j ∧ gap f ratio e j < 1 := by
  obtain ⟨_, bounds⟩ := sample_bounds thin upper second f hf
  obtain ⟨closed, strictly⟩ := bounds j
  obtain ⟨⟨i, lower⟩, ⟨k, higher⟩⟩ := strictly ⟨hi,hj⟩
  let p := 10 - 15*ratio
  let q := 15*ratio - 9
  have hp : 0 < p := by
    dsimp [p]
    by_contra! h
    have hp' : 0 ≤ ratio-2/3 := by linarith
    nlinarith [ratio_sq, mul_nonneg hp' (show 0 ≤ ratio+2/3 by linarith [ratio_pos])]
  have hq : 0 < q := by
    dsimp [q]
    by_contra! h
    have hq' : 0 ≤ 3/5-ratio := by linarith
    nlinarith [ratio_sq, mul_nonneg hq' (show 0 ≤ ratio+3/5 by linarith [ratio_pos])]
  have sum : p+q = 1 := by dsimp [p,q]; ring
  have mix : ratio = p*(endpoint false : ℝ)+q*(endpoint true : ℝ) := by
    norm_num [endpoint,p,q]; ring
  let s (n : Fin 3) (b : Bool) : ℝ := sample f thin upper n b j
  have combine (n) : gap f ratio (fun l => extreme thin upper n l) j =
      p*s n false + q*s n true := by
    simp only [s, sample_cast, gap]
    rw [mix, interp_mix _ _ _ _ _ _ _ _ sum]
    linear_combination (f.offset j + triple (fun l => (extreme thin upper n l : ℝ)) j) * sum.symm
  have hb (n b) : 0 ≤ s n b ∧ s n b ≤ 1 := by
    dsimp [s]; exact_mod_cast closed n b
  have hlo : 0 < s i false := by dsimp [s]; exact_mod_cast lower
  have hlt : s k false < 1 := by dsimp [s]; exact_mod_cast higher
  let g n := p*s n false + q*s n true
  have gn n : 0 ≤ g n := add_nonneg (mul_nonneg hp.le (hb n false).1) (mul_nonneg hq.le (hb n true).1)
  have gu n : g n ≤ 1 := by
    dsimp [g]; nlinarith [mul_nonneg hp.le (sub_nonneg.mpr (hb n false).2),
      mul_nonneg hq.le (sub_nonneg.mpr (hb n true).2)]
  have gi : 0 < g i := add_pos_of_pos_of_nonneg (mul_pos hp hlo) (mul_nonneg hq.le (hb i true).1)
  have gk : g k < 1 := by
    dsimp [g]; nlinarith [mul_pos hp (sub_pos.mpr hlt), mul_nonneg hq.le (sub_nonneg.mpr (hb k true).2)]
  dsimp only
  rw [gap_sum _ _ _ _ _ hw]
  simp_rw [combine]
  exact ⟨Finset.sum_pos' (fun n _ => mul_nonneg (positive n).le (gn n)) ⟨i, by simp, mul_pos (positive i) gi⟩,
    (Finset.sum_lt_sum (g := w) (fun n _ => by simpa using mul_le_mul_of_nonneg_left (gu n) (positive n).le)
      ⟨k, by simp, by simpa using mul_lt_mul_of_pos_left gk (positive k)⟩).trans_eq hw⟩

end Gardner.Penrose.Inflation
