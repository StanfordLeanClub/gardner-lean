module
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The vertex set of de Bruijn's rhombic Penrose tilings

Five families of parallel lines have unit normals given by the fifth roots
of unity. The five ceiling indices locate a mesh of the pentagrid. Its dual
vertex has complex coordinate ∑ kⱼ ζʲ. A change in one strip index therefore
gives a unit edge. At a regular crossing two indices change, giving a rhomb.

The aperiodicity argument uses the second embedding ζ ↦ ζ². Its image of
all vertices stays within a fixed disk, whereas successive translations by
a nonzero module element would have unbounded image under this embedding.
See N. G. de Bruijn, *Algebraic theory of Penrose's non-periodic tilings
of the plane*, I (1981), §§3–5. -/

@[expose] public section
namespace Gardner.Penrose
noncomputable section
open Polynomial Complex
open scoped BigOperators ComplexConjugate

def root : ℂ := exp (2 * Real.pi * I / 5)

theorem primitive : IsPrimitiveRoot root 5 := Complex.isPrimitiveRoot_exp 5 (by decide)

private theorem unit_root : ‖root‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one primitive.pow_eq_one (by decide)

/-- The two evaluations of an integer polynomial agree on all relations.
In particular the internal coordinate is well-defined even though the
five-index representation of a vertex need not be unique. -/
theorem same_relations (p q : ℤ[X]) :
    aeval root p = aeval root q ↔ aeval (root^2) p = aeval (root^2) q := by
  have h₂ := primitive.pow_of_coprime 2 (by decide)
  calc
    _ ↔ aeval root (p-q) = 0 := by rw [map_sub, sub_eq_zero]
    _ ↔ aeval (root^2) (p-q) = 0 := by
      rw [minpoly.isIntegrallyClosed_dvd_iff (primitive.isIntegral (by decide)),
        minpoly.isIntegrallyClosed_dvd_iff (h₂.isIntegral (by decide)),
        ← cyclotomic_eq_minpoly primitive (by decide), ← cyclotomic_eq_minpoly h₂ (by decide)]
    _ ↔ _ := by rw [map_sub, sub_eq_zero]

abbrev Index := Fin 5
def direction (j : Index) : ℂ := root ^ j.val
def projection (z : ℂ) (j : Index) : ℝ := (z * conj (direction j)).re

def address (γ : Index → ℝ) (z : ℂ) (j : Index) : ℤ := ⌈projection z j + γ j⌉
def code (k : Index → ℤ) : ℤ[X] := ∑ j, C (k j) * X ^ j.val
def dualVertex (γ : Index → ℝ) (z : ℂ) : ℂ := aeval root (code (address γ z))

/-- A point is in the closure of a strip when its index lies in this
closed interval. At a grid line both neighboring indices are allowed. -/
def MeshAt (γ : Index → ℝ) (z : ℂ) (k : Index → ℤ) : Prop :=
  ∀ j, projection z j + γ j ≤ k j ∧ (k j : ℝ) ≤ projection z j + γ j + 1

private theorem ceil_mesh (γ : Index → ℝ) (z : ℂ) : MeshAt γ z (address γ z) :=
  fun _ => ⟨Int.le_ceil _, (Int.ceil_lt_add_one _).le⟩

def vertices (γ : Index → ℝ) : Set ℂ :=
  {x | ∃ z k, MeshAt γ z k ∧ aeval root (code k) = x}

private theorem zero_mode (n : ℕ) (h : n.Coprime 5) :
    ∑ j : Index, (root^n)^j.val = 0 := by
  rw [Fin.sum_univ_eq_sum_range]
  exact (primitive.pow_of_coprime n h).geom_sum_eq_zero (by decide)

private theorem conj_direction (j : Index) : conj (direction j) = (root^4)^j.val := by
  have h : conj root = root^4 := by
    apply mul_right_cancel₀ (primitive.ne_zero (by decide))
    rw [Complex.conj_mul', unit_root, ← pow_succ]
    simp [primitive.pow_eq_one]
  simp [direction, h]

/-- The internal Fourier mode vanishes on the cutting plane. -/
private theorem internal_projection_zero (z : ℂ) :
    ∑ j : Index, (projection z j : ℂ) * (root^2)^j.val = 0 := by
  have h₆ : Nat.Coprime 6 5 := by decide
  have h₃ : Nat.Coprime 3 5 := by decide
  have step (j : Index) :
      2 * ((projection z j : ℂ) * (root^2)^j.val) =
        z * (root^6)^j.val + conj z * (root^3)^j.val := by
    have hx := Complex.add_conj (z * conj (direction j))
    simp only [map_mul, conj_conj] at hx
    push_cast at hx
    rw [projection, ← mul_assoc, ← hx, add_mul, mul_assoc, mul_assoc, conj_direction,
      ← mul_pow, direction, ← mul_pow]
    ring
  have ht : 2 * (∑ j : Index, (projection z j : ℂ) * (root^2)^j.val) = 0 := by
    simp_rw [Finset.mul_sum, step, Finset.sum_add_distrib, ← Finset.mul_sum,
      zero_mode 6 h₆, zero_mode 3 h₃, mul_zero, add_zero]
  exact (mul_eq_zero.mp ht).resolve_left (by norm_num)

private def center (γ : Index → ℝ) : ℂ := ∑ j, (γ j : ℂ) * (root^2)^j.val

private theorem star_bound {γ : Index → ℝ} {z : ℂ} {k : Index → ℤ} (hk : MeshAt γ z k) :
    ‖aeval (root^2) (code k) - center γ‖ ≤ 5 := by
  have expand : aeval (root^2) (code k) - center γ =
      ∑ j : Index, ((k j : ℂ) - ((projection z j + γ j : ℝ) : ℂ)) *
        (root^2)^j.val := by
    simp only [code, map_sum, map_mul, map_intCast, map_pow, aeval_X, center,
      Complex.ofReal_add, add_mul, sub_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      internal_projection_zero, zero_add, eq_intCast]
  rw [expand]
  calc
    _ ≤ ∑ j : Index, ‖((k j : ℂ) - ((projection z j + γ j : ℝ) : ℂ)) *
          (root^2)^j.val‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Index, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul, norm_pow, norm_pow, unit_root, one_pow, one_pow, mul_one]
      rw [← Complex.ofReal_intCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr (hk j).1)]
      linarith [(hk j).2]
    _ = 5 := by simp

/-- Every two vertices can be placed together in a pentagrid by a translation.
The offset and the translation may both depend on the pair. This weaker
consequence of finite-patch occurrence suffices for the period obstruction. -/
def PairwisePentagrid (V : Set ℂ) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, ∃ (γ : Index → ℝ) (u : ℂ),
    x + u ∈ vertices γ ∧ y + u ∈ vertices γ

private theorem internal_difference {γ : Index → ℝ} {x y : ℂ}
    (hx : x ∈ vertices γ) (hy : y ∈ vertices γ) :
    ∃ d : ℤ[X], aeval root d = y - x ∧ ‖aeval (root^2) d‖ ≤ 10 := by
  obtain ⟨_, k, hk, rfl⟩ := hx
  obtain ⟨_, l, hl, rfl⟩ := hy
  refine ⟨code l - code k, map_sub .., ?_⟩
  rw [map_sub]
  have h := norm_sub_le (aeval (root^2) (code l) - center γ)
    (aeval (root^2) (code k) - center γ)
  rw [sub_sub_sub_cancel_right] at h
  linarith [star_bound hl, star_bound hk]

/-- Uniform boundedness of the internal differences rules out a period even
when each finite patch is witnessed by a different pentagrid. -/
theorem pairwisePentagrid_aperiodic {V : Set ℂ} (nonempty : V.Nonempty)
    (occurs : PairwisePentagrid V) (t : ℂ)
    (period : ∀ x ∈ V, x + t ∈ V) : t = 0 := by
  obtain ⟨x, hx⟩ := nonempty
  have diff (y : ℂ) (hy : y ∈ V) :
      ∃ d : ℤ[X], aeval root d = y - x ∧ ‖aeval (root^2) d‖ ≤ 10 := by
    obtain ⟨γ, u, a, b⟩ := occurs x hx y hy
    simpa only [add_sub_add_right_eq_sub] using internal_difference a b
  obtain ⟨d, hd, _⟩ := diff _ (period x hx)
  rw [add_sub_cancel_left] at hd
  have orbit (n : ℕ) : x + n • t ∈ V := by
    induction n with
    | zero => simpa using hx
    | succ n ih => simpa only [succ_nsmul, ← add_assoc] using period _ ih
  have bound (n : ℕ) : (n : ℝ) * ‖aeval (root^2) d‖ ≤ 10 := by
    obtain ⟨p, hp, hb⟩ := diff _ (orbit n)
    have he : aeval root p = aeval root (n • d) := by
      simpa only [map_nsmul, hd, add_sub_cancel_left] using hp
    rw [(same_relations _ _).mp he, map_nsmul, nsmul_eq_mul, norm_mul,
      Complex.norm_natCast] at hb
    exact hb
  by_contra ht
  have hstar : aeval (root^2) d ≠ 0 := by
    intro h
    exact ht (hd ▸ (by simpa using (same_relations d 0).mpr (by simpa using h)))
  obtain ⟨n, hn⟩ := exists_nat_gt (10 / ‖aeval (root^2) d‖)
  exact (not_lt_of_ge (bound n)) ((div_lt_iff₀ (norm_pos_iff.mpr hstar)).mp hn)

/-- Even a one-sided translation inclusion forces the translation to vanish.
For nonsingular offsets of sum zero these are the mesh vertices of P3. -/
theorem no_translation_period (γ : Index → ℝ) (t : ℂ)
    (period : ∀ x ∈ vertices γ, x + t ∈ vertices γ) : t = 0 := by
  apply pairwisePentagrid_aperiodic _ _ t period
  · exact ⟨_, 0, _, ceil_mesh γ 0, rfl⟩
  · intro x hx y hy
    exact ⟨γ, 0, by simpa using hx, by simpa using hy⟩

/-- A mesh vertex can acquire a unit edge in direction j precisely at a
boundary of the j-th strip. -/
def OnLine (γ : Index → ℝ) (z : ℂ) (j : Index) : Prop :=
  projection z j + γ j = (address γ z j : ℝ)

def bump (k : Index → ℤ) (j : Index) : Index → ℤ :=
  fun l => k l + if l = j then 1 else 0

theorem code_bump (k : Index → ℤ) (j : Index) :
    code (bump k j) = code k + X ^ j.val := by
  calc
    _ = ∑ l, (C (k l) * X ^ l.val + if l = j then X ^ j.val else 0) := by
      apply Finset.sum_congr rfl
      intro l _
      by_cases h : l = j <;> simp [bump, h, add_mul]
    _ = _ := by simp [code, Finset.sum_add_distrib]

theorem bump_mesh {γ : Index → ℝ} {z : ℂ} {k : Index → ℤ} {j : Index}
    (h : MeshAt γ z k) (line : projection z j + γ j = k j) :
    MeshAt γ z (bump k j) := by
  intro i
  by_cases e : i = j
  · subst i
    simp [bump, line]
  · simpa [bump, e] using h i

/-- The four corners dual to a crossing are actual vertices of the
infinite projection set. The two incident edges have unit length. -/
theorem crossing_rhomb {γ : Index → ℝ} {z : ℂ} {i j : Index} (hne : i ≠ j)
    (hi : OnLine γ z i) (hj : OnLine γ z j) :
    let v := dualVertex γ z
    v ∈ vertices γ ∧ v + direction i ∈ vertices γ ∧
    v + direction j ∈ vertices γ ∧ v + direction i + direction j ∈ vertices γ ∧
    ‖direction i‖ = 1 ∧ ‖direction j‖ = 1 ∧ direction i ≠ direction j ∧
    direction i ≠ -direction j := by
  let k := address γ z
  have base := ceil_mesh γ z
  have first := bump_mesh base hi
  have second := bump_mesh base hj
  have both := bump_mesh first (show projection z j + γ j = bump k i j by
    simpa [bump, hne.symm, k, OnLine] using hj)
  have evalBump (l : Index → ℤ) (d : Index) :
      aeval root (code (bump l d)) = aeval root (code l) + direction d := by
    simp [code_bump, direction]
  refine ⟨⟨z,k,base,rfl⟩, ⟨z,_,first,evalBump k i⟩, ⟨z,_,second,evalBump k j⟩,
    ⟨z,_,both,by simp only [evalBump]; rfl⟩, by simp [direction, unit_root],
    by simp [direction, unit_root], fun h => hne (Fin.ext (primitive.pow_inj i.isLt j.isLt h)), ?_⟩
  have fifth (d : Index) : direction d ^ 5 = 1 := by
    rw [direction, pow_right_comm, primitive.pow_eq_one, one_pow]
  intro opposite
  have eq := congrArg (· ^ 5) opposite
  simp only [Odd.neg_pow (by decide : Odd 5), fifth] at eq
  norm_num at eq

end
end Gardner.Penrose
