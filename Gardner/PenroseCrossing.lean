module
public import Gardner.Penrose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A point of a pentagrid can move to a crossing without losing any
incident mesh. At a double crossing exactly four mesh labels are possible. -/
@[expose] public section
namespace Gardner.Penrose
noncomputable section
open Complex
open scoped ComplexConjugate

theorem mesh_coordinate_iff {s : ℝ} {k : ℤ} :
    (s ≤ k ∧ (k:ℝ) ≤ s+1) ↔ k = ⌈s⌉ ∨ (s = (⌈s⌉:ℤ) ∧ k = ⌈s⌉+1) := by
  have low := Int.le_ceil s
  have high := Int.ceil_lt_add_one s
  constructor
  · rintro ⟨h,g⟩
    have h₁ : ⌈s⌉ ≤ k := Int.ceil_le.mpr h
    have h₂ : k ≤ ⌈s⌉ + 1 := by exact_mod_cast (by linarith : (k:ℝ) ≤ (⌈s⌉:ℤ) + (1:ℝ))
    rcases (show k = ⌈s⌉ ∨ k = ⌈s⌉+1 by omega) with e|e
    · exact Or.inl e
    · subst k; push_cast at g; exact Or.inr ⟨by linarith, rfl⟩
  · rintro (rfl|⟨hs,rfl⟩)
    · exact ⟨low,high.le⟩
    · push_cast; constructor <;> linarith

private theorem affine_projection (z v : ℂ) (t : ℝ) (j : Index) :
    projection (z + t • v) j = projection z j + t * projection v j := by
  simp [projection,add_mul]
  ring

/-- Parameter of the first boundary in this strip along a signed velocity.
Only coordinates with nonzero velocity are used to choose a step. -/
private def hitTime (s v : ℝ) : ℝ :=
  if 0 < v then ((⌈s⌉:ℤ)-s)/v else ((⌈s⌉:ℤ)-1-s)/v

private theorem hit_pos {s v : ℝ} (hne : s ≠ (⌈s⌉:ℤ)) (hv : v ≠ 0) :
    0 < hitTime s v := by
  have low := Int.le_ceil s
  have high := Int.ceil_lt_add_one s
  unfold hitTime
  split
  · exact div_pos (sub_pos.mpr (lt_of_le_of_ne low hne)) (by assumption)
  · exact div_pos_of_neg_of_neg (by linarith) (by rcases lt_or_gt_of_ne hv with h|h <;> tauto)

private theorem hit_boundary (s v : ℝ) (hv : v ≠ 0) :
    ∃ k : ℤ, s + hitTime s v * v = k := by
  unfold hitTime
  split
  · exact ⟨⌈s⌉, by rw [div_mul_cancel₀ _ hv]; ring⟩
  · exact ⟨⌈s⌉-1, by push_cast; rw [div_mul_cancel₀ _ hv]; ring⟩

private theorem before_hit {s v t : ℝ} (ht : 0 ≤ t) (upper : t ≤ hitTime s v) :
    s+t*v ≤ (⌈s⌉:ℤ) ∧ (⌈s⌉:ℝ) ≤ s+t*v+1 := by
  have low := Int.le_ceil s
  have high := Int.ceil_lt_add_one s
  unfold hitTime at upper
  split at upper
  next hp =>
    have h := (le_div_iff₀ hp).mp upper
    exact ⟨by linarith, by linarith [mul_nonneg ht hp.le]⟩
  next hp =>
    rcases lt_or_eq_of_le (le_of_not_gt hp) with hn|rfl
    · have h := (le_div_iff_of_neg hn).mp upper
      exact ⟨by linarith [mul_nonpos_of_nonneg_of_nonpos ht hn.le], by linarith⟩
    · simpa using And.intro low high.le

private theorem slide {γ : Index → ℝ} (z v : ℂ)
    (active : ∃ j, projection v j ≠ 0)
    (parallel : ∀ j, OnLine γ z j → projection v j = 0) :
    ∃ t : ℝ, ∃ j : Index, projection v j ≠ 0 ∧ OnLine γ (z+t•v) j ∧
      ∀ k, MeshAt γ z k → MeshAt γ (z+t•v) k := by
  classical
  let s j := projection z j + γ j
  let vel := projection v
  let time j := hitTime (s j) (vel j)
  let moving : Finset Index := Finset.univ.filter (fun j => vel j ≠ 0)
  have nonempty : moving.Nonempty := by simpa [moving,vel,Finset.Nonempty] using active
  obtain ⟨j,hj,minimum⟩ := Finset.exists_min_image moving time nonempty
  have vj : vel j ≠ 0 := (Finset.mem_filter.mp hj).2
  have neq (i : Index) (hi : vel i ≠ 0) : s i ≠ (⌈s i⌉:ℤ) := fun h => hi (parallel i h)
  have ht := hit_pos (neq j vj) vj
  refine ⟨time j,j,vj,?_,?_⟩
  · obtain ⟨k,hk⟩ := hit_boundary (s j) (vel j) vj
    have eq : projection (z + time j • v) j + γ j = k := by
      rw [affine_projection]; change (projection z j + time j * vel j) + γ j = _
      simpa [s, time, add_right_comm] using hk
    unfold OnLine address
    rw [eq,Int.ceil_intCast]
  · intro k hk i
    have coord := hk i
    rw [affine_projection]
    by_cases stop : vel i = 0
    · change projection v i = 0 at stop
      simpa [stop] using coord
    · have mi : i ∈ moving := Finset.mem_filter.mpr ⟨Finset.mem_univ _,stop⟩
      have h := before_hit ht.le (minimum i mi)
      have fixed : k i = ⌈s i⌉ := (mesh_coordinate_iff.mp coord).resolve_right
        (fun hs => neq i stop hs.1)
      rw [fixed]
      simpa [s,vel,add_right_comm] using h

private theorem root_im_ne : root.im ≠ 0 := by
  intro h
  have e : conj root = root := by apply Complex.ext <;> simp [h]
  have hn := Complex.norm_eq_one_of_pow_eq_one primitive.pow_eq_one (by decide)
  have h₂ : root^2 = root^0 := calc
    _ = conj root * root := by rw [e,sq]
    _ = _ := by simp [Complex.conj_mul',hn]
  exact (by decide : 2 ≠ 0) (primitive.pow_inj (by decide) (by decide) h₂)

private theorem moving_coordinate {v : ℂ} (hv : v ≠ 0) : ∃ j, projection v j ≠ 0 := by
  by_contra! h
  have x := h 0
  have y := h 1
  simp [projection,direction] at x
  simp [projection,direction,Complex.mul_re,x] at y
  exact hv (Complex.ext (by simpa using x) (by simpa using y.resolve_right root_im_ne))

/-- Moving to the boundary of a mesh, then along a line to its next
crossing, preserves all the mesh labels incident with the original point. -/
theorem crossing_extension (γ : Index → ℝ) (z : ℂ) :
    ∃ c i j, i ≠ j ∧ OnLine γ c i ∧ OnLine γ c j ∧
      ∀ k, MeshAt γ z k → MeshAt γ c k := by
  classical
  have stage : ∃ w i, OnLine γ w i ∧ ∀ k, MeshAt γ z k → MeshAt γ w k := by
    by_cases line : ∃ i, OnLine γ z i
    · obtain ⟨i,hi⟩ := line; exact ⟨z,i,hi,fun _ h => h⟩
    · obtain ⟨t,i,_,hi,h⟩ := slide z 1 (moving_coordinate one_ne_zero)
        (fun j hj => (line ⟨j,hj⟩).elim)
      exact ⟨_,i,hi,h⟩
  obtain ⟨w,i,hi,first⟩ := stage
  by_cases other : ∃ j, i ≠ j ∧ OnLine γ w j
  · obtain ⟨j,ne,hj⟩ := other
    exact ⟨w,i,j,ne,hi,hj,first⟩
  let v := I * direction i
  have vn : v ≠ 0 := mul_ne_zero I_ne_zero (pow_ne_zero _ (primitive.ne_zero (by decide)))
  have vi : projection v i = 0 := by
    simp [projection,v,mul_assoc,Complex.mul_conj]
  obtain ⟨t,j,hj,on,second⟩ := slide w v (moving_coordinate vn) (by
    intro l hl
    by_cases eq : i=l
    · simpa [← eq] using vi
    · exact (other ⟨l,eq,hl⟩).elim)
  refine ⟨_,i,j,fun e => hj (e ▸ vi),?_,on,fun k hk => second k (first k hk)⟩
  unfold OnLine address at hi ⊢
  rw [affine_projection,vi,mul_zero,add_zero]
  exact hi

/-- At a regular double crossing the only freedom is to raise either
incident strip index independently by one. -/
theorem crossing_labels {γ : Index → ℝ} {z : ℂ} {i j : Index} (ne : i ≠ j)
    (hi : OnLine γ z i) (hj : OnLine γ z j)
    (only : ∀ l, OnLine γ z l → l = i ∨ l = j) (k : Index → ℤ) :
    let a := address γ z
    MeshAt γ z k ↔ k = a ∨ k = bump a i ∨ k = bump a j ∨ k = bump (bump a i) j := by
  dsimp only
  let a := address γ z
  constructor
  · intro hk
    have coord (l : Index) : k l = a l ∨ (OnLine γ z l ∧ k l = a l + 1) :=
      mesh_coordinate_iff.mp (hk l)
    have away (l : Index) (ei : l ≠ i) (ej : l ≠ j) : k l = a l :=
      (coord l).resolve_right (fun h => (only l h.1).elim ei ej)
    have oneI := (coord i).imp_right And.right
    have oneJ := (coord j).imp_right And.right
    change k = a ∨ k = bump a i ∨ k = bump a j ∨ k = bump (bump a i) j
    rcases oneI with e|e <;> rcases oneJ with f|f
    · left; funext l
      by_cases h : l=i <;> by_cases g : l=j <;> simp_all
    · right; right; left; funext l
      by_cases h : l=i <;> by_cases g : l=j <;> simp_all [bump]
    · right; left; funext l
      by_cases h : l=i <;> by_cases g : l=j <;> simp_all [bump]
    · right; right; right; funext l
      by_cases h : l=i <;> by_cases g : l=j <;> simp_all [bump]
  · have base : MeshAt γ z a := fun l => mesh_coordinate_iff.mpr (Or.inl rfl)
    have raised := bump_mesh base hi
    rintro (rfl|rfl|rfl|rfl)
    · exact base
    · exact raised
    · exact bump_mesh base hj
    · exact bump_mesh raised (show projection z j + γ j = bump a i j by
        simpa [bump, ne.symm, a, OnLine] using hj)

end
end Gardner.Penrose
