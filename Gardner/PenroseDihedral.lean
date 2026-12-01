module
public import Gardner.PenroseReindex

/-! The ten directions of the P3 edges and both choices of handedness. -/
@[expose] public section
noncomputable section
namespace Gardner.Penrose.Inflation
open Gardner.Robinson Bridge Set Filter Topology
open scoped ComplexConjugate

structure AxisFrame where
  turn : Index
  mirror : Bool
  neg : Bool
  deriving DecidableEq, Fintype

namespace AxisFrame

def sign {A : Type*} [Neg A] (b : Bool) (x : A) := if b then -x else x
def axis (f : AxisFrame) (i : Index) := f.turn + sign f.mirror i
def back (f : AxisFrame) (j : Index) := sign f.mirror (j-f.turn)
@[simp] theorem back_axis (f : AxisFrame) (i : Index) : f.back (f.axis i) = i := by
  cases f with | mk d h n => cases h <;> simp [axis,back,sign]
@[simp] theorem axis_back (f : AxisFrame) (j : Index) : f.axis (f.back j) = j := by
  cases f with | mk d h n => cases h <;> simp [axis,back,sign]
def perm (f : AxisFrame) : Index ≃ Index := ⟨f.axis,f.back,f.back_axis,f.axis_back⟩
def factor (f : AxisFrame) := sign f.neg (direction f.turn)
def lin (f : AxisFrame) (z : ℂ) := f.factor * reflect f.mirror z

theorem dir_unit (i : Index) : ‖direction i‖=1 := by
  simp [direction,norm_pow,primitive.norm'_eq_one (by decide)]
theorem factor_unit (f : AxisFrame) : ‖f.factor‖=1 := by
  cases f with | mk d h n => cases n <;> simp [factor,sign,dir_unit]
def iso (f : AxisFrame) : Similarity := ⟨f.mirror,f.factor,by intro e; simpa [e] using f.factor_unit,0⟩

theorem dir_add (i j : Index) : direction (i+j) = direction i * direction j := by
  simp only [direction,Fin.val_add,← pow_add]
  exact (pow_eq_pow_mod _ primitive.pow_eq_one).symm

theorem dir_neg (i : Index) : direction (-i) = conj (direction i) := by
  have nz : direction i ≠ 0 := pow_ne_zero _ (primitive.ne_zero (by decide))
  apply mul_right_cancel₀ nz
  rw [← dir_add,neg_add_cancel,Complex.conj_mul',dir_unit]
  simp [direction]

theorem lin_dir (f : AxisFrame) (i : Index) : f.lin (direction i) = sign f.neg (direction (f.axis i)) := by
  cases f with | mk d h n => cases h <;> cases n <;> simp [lin,reflect,factor,axis,sign,dir_add,dir_neg]

theorem lin_add (f : AxisFrame) (x y : ℂ) : f.lin (x+y) = f.lin x + f.lin y := by
  cases e : f.mirror <;> simp [lin,reflect,e,mul_add]

theorem proj_lin (f : AxisFrame) (z : ℂ) (j : Index) :
    projection (f.lin z) (f.axis j) = sign f.neg (projection z j) := by
  have unit : direction f.turn * conj (direction f.turn) = 1 := by
    rw [Complex.mul_conj']; simp [dir_unit]
  cases f with | mk d h n =>
    cases h <;> cases n <;>
      simp only [projection,lin,axis,factor,sign,reflect,ite_true,Bool.false_eq_true,ite_false,dir_add,
        dir_neg,map_mul,neg_mul,Complex.neg_re] at * <;>
      rw [mul_mul_mul_comm,unit,one_mul] <;> simp [Complex.mul_re]

def offsets (f : AxisFrame) (γ : Index → ℝ) (j : Index) := sign f.neg (γ (f.back j))
@[simp] theorem offsets_axis (f : AxisFrame) (γ : Index → ℝ) (j : Index) :
    f.offsets γ (f.axis j) = sign f.neg (γ j) := by simp [offsets]

def base (f : AxisFrame) (i : Index) (t : Bool) := f.axis (if f.mirror then i+step t else i)
def rel (f : AxisFrame) (t : Bool) (l : Index) := if f.mirror then step t-l else l
theorem local_axis (f : AxisFrame) (i : Index) (t : Bool) (l : Index) :
    f.base i t + f.rel t l = f.axis (i+l) := by
  cases f with | mk d h n => cases h <;> simp [base,rel,axis,sign] <;> abel
@[simp] theorem rel_rel (f : AxisFrame) (t : Bool) (l : Index) : f.rel t (f.rel t l) = l := by
  cases h : f.mirror <;> simp [rel,h]
private def localPerm (f : AxisFrame) (t : Bool) : Index ≃ Index :=
  ⟨f.rel t,f.rel t,f.rel_rel t,f.rel_rel t⟩

def free (t : Bool) (l : Index) : ℤ := if l = 0 ∨ l = step t then 0 else 1
def labels (f : AxisFrame) (t : Bool) (k : Labels) (l : Index) :=
  if f.neg then free t l - k (f.rel t l) else k (f.rel t l)
def upper (f : AxisFrame) (u : Bool) := u.xor f.neg
def second (f : AxisFrame) (s : Bool) := (s.xor f.mirror).xor f.neg

private theorem free_rel (f : AxisFrame) (t : Bool) (l : Index) : free t (f.rel t l) = free t l := by
  cases hh : f.mirror <;> simp only [rel,hh,ite_true,ite_false,Bool.false_eq_true]; cases t <;> fin_cases l <;> decide

theorem transformed_height (f : AxisFrame) (k : Labels) (t u : Bool) (h : ∑ l, k l = height u) :
    ∑ l, f.labels t k l = height (f.upper u) := by
  have e : ∑ l, k (f.rel t l) = ∑ l, k l := (f.localPerm t).sum_comp k
  have cnt : ∑ l, free t l = 3 := by cases t <;> decide
  cases hn : f.neg <;> cases u <;> simp [labels,upper,hn,Finset.sum_sub_distrib,e,cnt,h,height]

theorem transform_cross {γ i k t u} (f : AxisFrame) (h : Crosses γ i k t u) :
    Crosses (f.offsets γ) (f.base i t) (f.labels t k) t (f.upper u) := by
  obtain ⟨hk,z,ha,hb,hfree⟩ := h
  let g := stripGap γ i k z
  let G := stripGap (f.offsets γ) (f.base i t) (f.labels t k) (f.lin z)
  have gap (l : Index) : G (f.rel t l) = if f.neg then (free t l : ℝ)-g l else g l := by
    dsimp only [G,g,stripGap]
    rw [local_axis,offsets_axis,proj_lin]
    cases hn : f.neg <;> simp [labels,hn,sign,free_rel]; ring
  have all (l : Index) : (l=0 ∨ l=step t → G l=0) ∧
      (l≠0 → l≠step t → 0<G l ∧ G l<1) := by
    have eq := gap (f.rel t l)
    rw [rel_rel,free_rel] at eq
    have axis : f.rel t l = 0 ∨ f.rel t l = step t ↔ l=0 ∨ l=step t := by
      cases hh : f.mirror <;> simp only [rel,hh,Bool.false_eq_true,ite_false,ite_true]; cases t <;> fin_cases l <;> decide
    constructor
    · intro wall
      have a : g (f.rel t l)=0 := (axis.mpr wall).elim (fun e => e ▸ ha) (fun e => e ▸ hb)
      simp [free,wall,a] at eq; exact eq
    · intro ha' hb'
      have nf := mt axis.mp (not_or.mpr ⟨ha',hb'⟩)
      have s := hfree _ (not_or.mp nf).1 (not_or.mp nf).2
      change 0 < g _ ∧ g _ < 1 at s
      rw [eq]; cases f.neg <;> simp [free,ha',hb'] <;> constructor <;> linarith [s.1,s.2]
  exact ⟨f.transformed_height k t u hk, f.lin z,(all 0).1 (Or.inl rfl),
    (all _).1 (Or.inr rfl),fun l => (all l).2⟩

theorem transform_resolved {γ η i k t u} (f : AxisFrame) (h : ResolvedCrosses γ η i k t u) :
    ResolvedCrosses (f.offsets γ) (f.offsets η) (f.base i t) (f.labels t k) t (f.upper u) := by
  have mix (ε : ℝ) : f.offsets (fun j => γ j+ε*η j) =
      fun j => f.offsets γ j+ε*f.offsets η j := by
    funext j; cases hn : f.neg <;> simp [offsets,sign,hn,add_comm]
  obtain ⟨ε,a,b⟩ := ((crosses_along_ray γ η i k t u).and
    (crosses_along_ray (f.offsets γ) (f.offsets η) (f.base i t) (f.labels t k) t (f.upper u))).exists
  exact b.mp (mix ε ▸ f.transform_cross (a.mpr h))

private theorem eval_free (b : Index) (t : Bool) :
    evalLabel b (free t) = -direction b-direction (b+step t) := by
  have h := dirs_sum b
  cases t <;> simp [evalLabel,free,step,Fin.sum_univ_succ] at h ⊢ <;> linear_combination h

theorem eval_labels (f : AxisFrame) (i : Index) (k : Labels) (t : Bool) :
    evalLabel (f.base i t) (f.labels t k) =
      f.lin (evalLabel i k) + (if f.neg then -direction (f.base i t)-direction (f.base i t+step t) else 0) := by
  let b := f.base i t
  have lin_sum : f.lin (evalLabel i k) = ∑ l, (k l : ℂ)*f.lin (direction (i+l)) := by
    cases hh : f.mirror <;> simp [lin,reflect,hh,evalLabel,Finset.mul_sum,mul_left_comm]
  have ev : evalLabel b (fun l => k (f.rel t l)) =
      ∑ l, (k l : ℂ)*direction (f.axis (i+l)) := by
    unfold evalLabel
    rw [← (f.localPerm t).sum_comp (fun l => (k (f.rel t l) : ℂ)*direction (b+l))]
    simp only [localPerm,Equiv.coe_fn_mk,rel_rel,b,local_axis]
  simp only [lin_dir] at lin_sum
  cases hn : f.neg
  · have e : f.labels t k = (fun l => k (f.rel t l)) := by funext l; simp [labels,hn]
    rw [e,ev,lin_sum]; simp [sign,hn]
  · have e : f.labels t k = free t - (fun l => k (f.rel t l)) := by funext l; simp [labels,hn]
    rw [e,evalLabel_sub,eval_free,ev,lin_sum]
    simp [sign,hn,Finset.sum_neg_distrib]; ring

theorem map_tile (f : AxisFrame) (i : Index) (k : Labels) (t u s : Bool) :
    mapTriangle f.iso.map (crossingTile i k t u s) =
      crossingTile (f.base i t) (f.labels t k) t (f.upper u) (f.second s) := by
  have edge₀ := f.lin_dir i
  have edge₁ := f.lin_dir (i+step t)
  have ea := f.local_axis i t 0
  have eb := f.local_axis i t (step t)
  simp only [add_zero] at ea
  have act (x : ℂ) : f.iso.map (point x) = point (f.lin x) := by simp [iso,Similarity.map,lin]
  simp only [canonical_tile,mapTriangle,act,eval_labels]
  cases hm : f.mirror <;> cases hn : f.neg <;> cases u <;> cases s <;>
    simp [rel,hm,hn,upper,second,sign] at ea eb edge₀ edge₁ ⊢ <;>
    simp [lin_add,edge₀,edge₁,← ea,← eb,add_assoc,add_left_comm,add_comm] <;>
    (repeat' constructor) <;> apply congrArg point <;> ring

def inverse (f : AxisFrame) : AxisFrame := ⟨sign f.mirror (-f.turn),f.mirror,f.neg⟩
@[simp] theorem inverse_inverse (f : AxisFrame) : f.inverse.inverse = f := by
  cases f with | mk d h n => cases h <;> simp [inverse,sign]
@[simp] theorem inverse_axis (f : AxisFrame) (j : Index) : f.inverse.axis j = f.back j := by
  cases f with | mk d h n => cases h <;> simp [inverse,axis,back,sign] <;> abel
@[simp] theorem inverse_back (f : AxisFrame) (j : Index) : f.inverse.back j = f.axis j := by
  simpa using (inverse_axis f.inverse j).symm

theorem inverse_lin (f : AxisFrame) (z : ℂ) : f.inverse.lin (f.lin z) = z := by
  have unit : conj (direction f.turn)*direction f.turn = 1 := by rw [Complex.conj_mul']; simp [dir_unit]
  cases f with | mk d h n =>
    cases h <;> cases n <;> simp [lin,factor,inverse,sign,reflect,dir_neg,mul_left_comm,
      ← mul_assoc,unit,mul_comm (direction d) (conj (direction d))] at *

theorem inverse_offsets (f : AxisFrame) (γ : Index → ℝ) : f.inverse.offsets (f.offsets γ) = γ := by
  funext j; simp only [offsets,inverse_back,back_axis]; cases hn : f.neg <;> simp [inverse,sign,hn]

def parameter (f : AxisFrame) (p : GridParameter) : GridParameter where
  offset := f.offsets p.offset
  endpoint := f.offsets p.endpoint
  balanced := by
    rw [← f.perm.sum_comp]; change ∑ j, f.offsets p.offset (f.axis j) = 0
    cases hn : f.neg <;> simp [hn,sign,p.balanced]
  endpoint_balanced := by
    rw [← f.perm.sum_comp]; change ∑ j, f.offsets p.endpoint (f.axis j) = 0
    cases hn : f.neg <;> simp [hn,sign,p.endpoint_balanced]
  regular := by
    intro z i j k ij jk ki ⟨a,b,c⟩
    have backOn (l : Index) (on : OnLine (f.offsets p.endpoint) z l) :
        OnLine p.endpoint (f.inverse.lin z) (f.back l) := by
      have h := f.inverse.proj_lin z l
      rw [inverse_axis] at h
      have value := (show projection z l + f.offsets p.endpoint l = _ from on)
      let n := address (f.offsets p.endpoint) z l
      change projection z l + f.offsets p.endpoint l = n at value
      have e : projection (f.inverse.lin z) (f.back l) + p.endpoint (f.back l) =
          ((sign f.neg n : ℤ) : ℝ) := by
        rw [h]; cases hn : f.neg <;> simp [inverse,offsets,sign,hn] at value ⊢ <;> linarith
      simp [OnLine,address,e]
    exact p.regular _ _ _ _ (fun e => ij (f.perm.symm.injective e))
      (fun e => jk (f.perm.symm.injective e)) (fun e => ki (f.perm.symm.injective e))
      ⟨backOn i a,backOn j b,backOn k c⟩

theorem parameter_velocity (f : AxisFrame) (p : GridParameter) :
    (f.parameter p).velocity = f.offsets p.velocity := by
  funext j; cases hn : f.neg <;> simp [GridParameter.velocity,parameter,offsets,sign,hn]; ring

theorem inverse_parameter (f : AxisFrame) (p : GridParameter) : f.inverse.parameter (f.parameter p) = p := by
  cases p; simp [parameter,inverse_offsets]

end AxisFrame
end Gardner.Penrose.Inflation
