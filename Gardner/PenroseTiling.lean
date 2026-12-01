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
def Rhomb (s : Set ℂ) : Prop :=
  ∃ z i j, i ≠ j ∧ OnLine regularOffset z i ∧ OnLine regularOffset z j ∧
    s = corners regularOffset z

def fourCorners (v a b : ℂ) : Set ℂ := {v, v+a, v+b, v+a+b}

private theorem crossing_shape {z : ℂ} {i j : Index} (ne : i ≠ j)
    (hi : OnLine regularOffset z i) (hj : OnLine regularOffset z j) :
    corners regularOffset z =
      fourCorners (dualVertex regularOffset z) (direction i) (direction j) := by
  have only (l : Index) (hl : OnLine regularOffset z l) : l = i ∨ l = j := by
    by_contra! h
    exact regularOffset_no_triple _ _ _ _ ne h.2.symm h.1 ⟨hi,hj,hl⟩
  let a := address regularOffset z
  ext p
  change (∃ k, MeshAt regularOffset z k ∧ aeval root (code k) = p) ↔ _
  simp_rw [crossing_labels ne hi hj only]
  simp [fourCorners, dualVertex, direction, code_bump, or_and_right, exists_or,
    eq_comm]

/-- Up to rotation and translation there are two shapes. The edge vectors
of the prototypes are (1, ζ) and (1, ζ²), giving the thick and thin rhombs. -/
theorem rhomb_prototiles {s : Set ℂ} (h : Rhomb s) :
    ∃ v u : ℂ, ‖u‖ = 1 ∧ ∃ d ∈ [1, 2], s = fourCorners v u (u * root^(d : ℕ)) := by
  obtain ⟨z,i,j,hij,hi,hj,rfl⟩ := h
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
  · exact ⟨dualVertex regularOffset z,_,unit i,1,by decide,by rw [crossing_shape hij hi hj,step i j 1 (by decide) e]⟩
  · exact ⟨dualVertex regularOffset z,_,unit i,2,by decide,by rw [crossing_shape hij hi hj,step i j 2 (by decide) e]⟩
  · exact ⟨dualVertex regularOffset z,_,unit j,1,by decide,by rw [crossing_shape hij.symm hj hi,step j i 1 (by decide) e]⟩
  · exact ⟨dualVertex regularOffset z,_,unit j,2,by decide,by rw [crossing_shape hij.symm hj hi,step j i 2 (by decide) e]⟩

/-- Both prototypes actually occur, with their first edge horizontal. -/
theorem both_prototiles_occur (d : ℕ) (hd : d = 1 ∨ d = 2) :
    ∃ v, Rhomb (fourCorners v 1 (root^d)) := by
  have from_crossing (j : Index) (ne : (0 : Index) ≠ j)
      (cross : ∃ z, OnLine regularOffset z 0 ∧ OnLine regularOffset z j) :
      ∃ v, Rhomb (fourCorners v 1 (direction j)) := by
    obtain ⟨z, h₀, hj⟩ := cross
    refine ⟨dualVertex regularOffset z, z, 0, j, ne, h₀, hj, ?_⟩
    rw [crossing_shape ne h₀ hj]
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

private theorem extend_corners (z : ℂ) :
    ∃ s, Rhomb s ∧ corners regularOffset z ⊆ s := by
  obtain ⟨c, i, j, ne, hi, hj, keep⟩ := crossing_extension regularOffset z
  refine ⟨_, ⟨c,i,j,ne,hi,hj,rfl⟩, ?_⟩
  exact image_mono (fun _ hk => keep _ hk)

theorem rhombs_cover (x : ℂ) : ∃ s, Rhomb s ∧ x ∈ convexHull ℝ s := by
  obtain ⟨z,hz⟩ := cells_cover regularOffset x
  obtain ⟨s,hs,inc⟩ := extend_corners z
  exact ⟨s,hs,convexHull_mono inc hz⟩

theorem rhombs_disjoint {s t : Set ℂ} (hs : Rhomb s) (ht : Rhomb t) (hne : s ≠ t) :
    Disjoint (interior (convexHull ℝ s)) (interior (convexHull ℝ t)) := by
  obtain ⟨z,_,_,_,_,_,rfl⟩ := hs
  obtain ⟨w,_,_,_,_,_,rfl⟩ := ht
  exact cells_separate _ (fun eq => hne (congrArg (corners regularOffset) eq))

theorem is_vertex_iff_corner (x : ℂ) : x ∈ vertices regularOffset ↔ ∃ s, Rhomb s ∧ x ∈ s := by
  constructor
  · rintro ⟨z,k,hk,rfl⟩
    obtain ⟨s,hs,inc⟩ := extend_corners z
    exact ⟨s,hs,inc ⟨k,hk,rfl⟩⟩
  · rintro ⟨s,⟨z,_,_,_,_,_,rfl⟩,k,hk,rfl⟩
    exact ⟨z,k,hk,rfl⟩

/-- A translation preserving the unlabelled rhombs must be zero. -/
theorem rhombs_aperiodic (t : ℂ) (preserves : ∀ s, Rhomb s → Rhomb ((· + t) '' s)) : t = 0 := by
  apply regularOffset_aperiodic
  intro x hx
  obtain ⟨s,hs,hxs⟩ := (is_vertex_iff_corner x).mp hx
  exact (is_vertex_iff_corner _).mpr ⟨_, preserves s hs, mem_image_of_mem _ hxs⟩

end Gardner.Penrose
