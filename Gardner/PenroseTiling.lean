module
public import Gardner.PenroseCover
public import Gardner.PenroseCrossing
public import Gardner.PenroseRegular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The rhombs dual to the crossings of one explicit nonsingular pentagrid. -/

@[expose] public section
noncomputable section
namespace Gardner.Penrose
open Set Polynomial

/-- A tile is specified by its unordered set of corners in the plane. -/
def RhombAt (γ : Index → ℝ) (s : Set ℂ) : Prop :=
  ∃ z i j, i ≠ j ∧ OnLine γ z i ∧ OnLine γ z j ∧ s = corners γ z

/-- A regular pentagrid has no crossing of three distinct line families. -/
def Regular (γ : Index → ℝ) : Prop :=
  ∀ z i j k, i ≠ j → j ≠ k → k ≠ i → ¬(OnLine γ z i ∧ OnLine γ z j ∧ OnLine γ z k)

abbrev Rhomb := RhombAt regularOffset

def fourCorners (v a b : ℂ) : Set ℂ := {v, v+a, v+b, v+a+b}

theorem sum_projection (z : ℂ) : ∑ j, projection z j = 0 := by
  have h : ∑ j : Index, direction j = 0 := by
    unfold direction
    rw [Fin.sum_univ_eq_sum_range]
    exact primitive.geom_sum_eq_zero (by decide)
  simp only [projection, ← Complex.re_sum, ← Finset.mul_sum, ← map_sum, h, map_zero,
    mul_zero, Complex.zero_re]

/-- At a regular crossing of a balanced pentagrid, the lower corner has
height one or two. The other three corners increase its height by 1, 1, 2. -/
theorem crossing_height {γ : Index → ℝ} (regular : Regular γ) (balanced : ∑ l, γ l = 0)
    {z : ℂ} {i j : Index} (ne : i ≠ j) (hi : OnLine γ z i) (hj : OnLine γ z j) :
    (∑ l, address γ z l) = 1 ∨ (∑ l, address γ z l) = 2 := by
  let gap (l : Index) : ℝ := address γ z l - (projection z l + γ l)
  have g0 (l) : 0 ≤ gap l := sub_nonneg.mpr (Int.le_ceil _)
  have g1 (l) : gap l < 1 := sub_lt_iff_lt_add'.mpr (Int.ceil_lt_add_one _)
  have gi : gap i = 0 := sub_eq_zero.mpr hi.symm
  have gj : gap j = 0 := sub_eq_zero.mpr hj.symm
  have exists_third : ∀ a b : Index, ∃ c, c ≠ a ∧ c ≠ b := by decide
  obtain ⟨c, hci, hcj⟩ := exists_third i j
  have gc : 0 < gap c := lt_of_le_of_ne (g0 c) (fun e =>
    regular z i j c ne hcj.symm hci ⟨hi, hj, (sub_eq_zero.mp e.symm).symm⟩)
  let cap (l : Index) : ℝ := if l = i ∨ l = j then 0 else 1
  have hc : gap c < cap c := by simpa [cap,hci,hcj] using g1 c
  have bound (l) : gap l ≤ cap l := by
    by_cases h : l = i ∨ l = j
    · rcases h with rfl|rfl <;> simp [cap, *]
    · simpa [cap, h] using (g1 l).le
  have card : ∑ l, cap l = 3 := by
    have count : ∀ a b : Index, a ≠ b →
        (∑ l : Index, if l = a ∨ l = b then 0 else 1 : ℕ) = 3 := by decide
    have eq := congrArg (Nat.cast (R := ℝ)) (count i j ne)
    simpa [cap, Nat.cast_ite] using eq
  have sumGap : ∑ l, gap l = ((∑ l, address γ z l : ℤ) : ℝ) := by
    simp [gap, Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_projection, balanced]
  have below := Finset.sum_lt_sum (s := Finset.univ) (fun l _ => bound l) ⟨c, by simp, hc⟩
  have above := Finset.sum_pos' (s := Finset.univ) (fun l _ => g0 l) ⟨c, by simp, gc⟩
  rw [sumGap, card] at below
  rw [sumGap] at above
  have lo : 0 < ∑ l, address γ z l := by exact_mod_cast above
  have high : (∑ l, address γ z l) < 3 := by exact_mod_cast below
  omega

theorem crossing_shape {γ : Index → ℝ} (regular : Regular γ) {z : ℂ} {i j : Index} (ne : i ≠ j)
    (hi : OnLine γ z i) (hj : OnLine γ z j) :
    corners γ z =
      fourCorners (dualVertex γ z) (direction i) (direction j) := by
  have only (l : Index) (hl : OnLine γ z l) : l = i ∨ l = j := by
    by_contra! h
    exact regular _ _ _ _ ne h.2.symm h.1 ⟨hi,hj,hl⟩
  let a := address γ z
  ext p
  change (∃ k, MeshAt γ z k ∧ aeval root (code k) = p) ↔ _
  simp_rw [crossing_labels ne hi hj only]
  simp [fourCorners, dualVertex, direction, code_bump, or_and_right, exists_or,
    eq_comm]

/-- The two crossing directions in cyclic order, based at the lower-index corner. -/
theorem crossing_prototiles {γ : Index → ℝ} (regular : Regular γ) {z : ℂ} {i j : Index}
    (hij : i ≠ j) (hi : OnLine γ z i) (hj : OnLine γ z j) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∃ d ∈ [1, 2], u + u * root^(d : ℕ) = direction i + direction j ∧
      corners γ z = fourCorners (dualVertex γ z) u (u * root^d) := by
  have step (a b : Index) (d : ℕ) (hd : d < 5) (e : b = a + ⟨d, hd⟩) :
      direction b = direction a * root^d := by
    subst b
    simp only [direction, Fin.val_add, ← pow_add]
    exact (pow_eq_pow_mod _ primitive.pow_eq_one).symm
  have cases5 : ∀ i j : Index, i ≠ j →
      j = i + 1 ∨ j = i + 2 ∨ i = j + 1 ∨ i = j + 2 := by decide
  have unit (k : Index) : ‖direction k‖ = 1 := by
    simp [direction, primitive.norm'_eq_one (by decide)]
  rcases cases5 i j hij with e|e|e|e
  · exact ⟨_,unit i,1,by decide,by rw [step i j 1 (by decide) e],
      by rw [crossing_shape regular hij hi hj,step i j 1 (by decide) e]⟩
  · exact ⟨_,unit i,2,by decide,by rw [step i j 2 (by decide) e],
      by rw [crossing_shape regular hij hi hj,step i j 2 (by decide) e]⟩
  · exact ⟨_,unit j,1,by decide,by rw [← step j i 1 (by decide) e, add_comm],
      by rw [crossing_shape regular hij.symm hj hi,step j i 1 (by decide) e]⟩
  · exact ⟨_,unit j,2,by decide,by rw [← step j i 2 (by decide) e, add_comm],
      by rw [crossing_shape regular hij.symm hj hi,step j i 2 (by decide) e]⟩

/-- Up to rotation and translation there are two shapes. The edge vectors
of the prototypes are (1, ζ) and (1, ζ²), giving the thick and thin rhombs. -/
theorem prototiles_of_regular {γ : Index → ℝ} (regular : Regular γ) {s : Set ℂ} (h : RhombAt γ s) :
    ∃ v u : ℂ, ‖u‖ = 1 ∧ ∃ d ∈ [1, 2], s = fourCorners v u (u * root^(d : ℕ)) := by
  obtain ⟨z,i,j,hij,hi,hj,rfl⟩ := h
  obtain ⟨u,hu,d,hd,_,he⟩ := crossing_prototiles regular hij hi hj
  exact ⟨_,u,hu,d,hd,he⟩

theorem rhomb_prototiles {s : Set ℂ} (h : Rhomb s) :
    ∃ v u : ℂ, ‖u‖ = 1 ∧ ∃ d ∈ [1, 2], s = fourCorners v u (u * root^(d : ℕ)) :=
  prototiles_of_regular regularOffset_no_triple h

/-- Both prototypes actually occur, with their first edge horizontal. -/
theorem both_prototiles_occur (d : ℕ) (hd : d = 1 ∨ d = 2) :
    ∃ v, Rhomb (fourCorners v 1 (root^d)) := by
  have from_crossing (j : Index) (ne : (0 : Index) ≠ j)
      (cross : ∃ z, OnLine regularOffset z 0 ∧ OnLine regularOffset z j) :
      ∃ v, Rhomb (fourCorners v 1 (direction j)) := by
    obtain ⟨z, h₀, hj⟩ := cross
    refine ⟨dualVertex regularOffset z, z, 0, j, ne, h₀, hj, ?_⟩
    rw [crossing_shape regularOffset_no_triple ne h₀ hj]
    simp [direction]
  rcases hd with rfl | rfl
  · exact from_crossing 1 (by decide) regularOffset_crossing
  · apply from_crossing (2 : Index) (by decide)
    let w := direction 2
    have hw : IsPrimitiveRoot w 5 := primitive.pow_of_coprime 2 (by decide)
    have him : w.im ≠ 0 := by
      intro h
      have he : star w = w := by apply Complex.ext <;> simp [h]
      have hn := Complex.norm_eq_one_of_pow_eq_one hw.pow_eq_one (by decide)
      have hsq : w^2 = 1 := by
        calc w^2 = star w * w := by rw [he, sq]
             _ = 1 := by simp [Complex.conj_mul', hn]
      exact (by decide : 2 ≠ 0) (hw.pow_inj (by decide) (by decide) (hsq.trans (pow_zero w).symm))
    -- Intersect the lines of index zero with normals 1 and w.
    let z : ℂ := ⟨-1/5, (w.re-1)/(5*w.im)⟩
    have onzero (j : Index) (hz : projection z j + regularOffset j = 0) :
        OnLine regularOffset z j := by simp [OnLine, address, hz]
    refine ⟨z, onzero 0 ?_, onzero 2 ?_⟩
    · norm_num [projection, direction, regularOffset, z]
    · have off : regularOffset 2 = 1/5 := by norm_num [regularOffset]
      rw [off, projection, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      change (-1/5) * w.re - ((w.re-1)/(5*w.im)) * (-w.im) + 1/5 = 0
      field_simp
      ring

private theorem extend_corners (γ : Index → ℝ) (z : ℂ) :
    ∃ s, RhombAt γ s ∧ corners γ z ⊆ s := by
  obtain ⟨c, i, j, ne, hi, hj, keep⟩ := crossing_extension γ z
  refine ⟨_, ⟨c,i,j,ne,hi,hj,rfl⟩, ?_⟩
  exact image_mono (fun _ hk => keep _ hk)

theorem rhombsAt_cover (γ : Index → ℝ) (x : ℂ) : ∃ s, RhombAt γ s ∧ x ∈ convexHull ℝ s := by
  obtain ⟨z,hz⟩ := cells_cover γ x
  obtain ⟨s,hs,inc⟩ := extend_corners γ z
  exact ⟨s,hs,convexHull_mono inc hz⟩

theorem rhombsAt_disjoint {γ : Index → ℝ} {s t : Set ℂ} (hs : RhombAt γ s) (ht : RhombAt γ t) (hne : s ≠ t) :
    Disjoint (interior (convexHull ℝ s)) (interior (convexHull ℝ t)) := by
  obtain ⟨z,_,_,_,_,_,rfl⟩ := hs
  obtain ⟨w,_,_,_,_,_,rfl⟩ := ht
  exact cells_separate _ (fun eq => hne (congrArg (corners γ) eq))

theorem is_vertex_iff_cornerAt (γ : Index → ℝ) (x : ℂ) : x ∈ vertices γ ↔ ∃ s, RhombAt γ s ∧ x ∈ s := by
  constructor
  · rintro ⟨z,k,hk,rfl⟩
    obtain ⟨s,hs,inc⟩ := extend_corners γ z
    exact ⟨s,hs,inc ⟨k,hk,rfl⟩⟩
  · rintro ⟨s,⟨z,_,_,_,_,_,rfl⟩,k,hk,rfl⟩
    exact ⟨z,k,hk,rfl⟩

theorem rhombs_cover (x : ℂ) : ∃ s, Rhomb s ∧ x ∈ convexHull ℝ s := rhombsAt_cover regularOffset x

theorem rhombs_disjoint {s t : Set ℂ} (hs : Rhomb s) (ht : Rhomb t) (hne : s ≠ t) :
    Disjoint (interior (convexHull ℝ s)) (interior (convexHull ℝ t)) :=
  rhombsAt_disjoint hs ht hne

theorem is_vertex_iff_corner (x : ℂ) : x ∈ vertices regularOffset ↔ ∃ s, Rhomb s ∧ x ∈ s :=
  is_vertex_iff_cornerAt regularOffset x

/-- A translation preserving the unlabelled rhombs must be zero. -/
theorem rhombsAt_aperiodic (γ : Index → ℝ) (t : ℂ)
    (preserves : ∀ s, RhombAt γ s → RhombAt γ ((· + t) '' s)) : t = 0 := by
  apply no_translation_period γ
  intro x hx
  obtain ⟨s,hs,hxs⟩ := (is_vertex_iff_cornerAt γ x).mp hx
  exact (is_vertex_iff_cornerAt γ _).mpr ⟨_, preserves s hs, mem_image_of_mem _ hxs⟩

theorem rhombs_aperiodic (t : ℂ) (preserves : ∀ s, Rhomb s → Rhomb ((· + t) '' s)) : t = 0 :=
  rhombsAt_aperiodic regularOffset t preserves

end Gardner.Penrose
