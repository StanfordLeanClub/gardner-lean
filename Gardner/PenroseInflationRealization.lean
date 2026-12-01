module
public import Gardner.PenroseInflationCrossing
public import Gardner.PenroseInflationGeometry
public import Gardner.PenroseBridgeUnique
import Mathlib.Tactic.FinCases

/-! Crossing certificates and the height-ordered triangles of the geometric tiling. -/
@[expose] public section
noncomputable section
namespace Gardner.Penrose.Inflation
open Gardner.Robinson Gardner.Penrose.Bridge Set Polynomial

def crossingTile (i : Index) (k : Labels) (thin upper second : Bool) :=
  realizeCorners i k ((⟨0,thin,upper,second,0⟩ : Face).corners)

private theorem eval_rotate (base axis : Index) (k : Labels) :
    evalLabel (base+axis) (rotate k axis) = evalLabel base k := by
  unfold evalLabel
  simpa [rotate, add_assoc] using sum_rotate (fun l => (k l : ℂ)*direction (base+l)) axis

theorem eval_address (γ : Index → ℝ) (base : Index) (z : ℂ) :
    evalLabel base (rotate (address γ z) base) = dualVertex γ z := by
  unfold evalLabel dualVertex code
  rw [map_sum]
  simp only [map_mul,eq_intCast,map_intCast,map_pow,aeval_X]
  simpa [rotate,direction] using sum_rotate (fun l => (address γ z l : ℂ)*direction l) base

theorem cross_iff {γ : Index → ℝ} (regular : Regular γ) (i : Index) (k : Labels)
    (thin upper : Bool) :
    Crosses γ i k thin upper ↔ (∑ l, k l) = height upper ∧ ∃ z,
      k = rotate (address γ z) i ∧ OnLine γ z i ∧ OnLine γ z (i+step thin) := by
  have step_ne : step thin ≠ 0 := by cases thin <;> decide
  constructor
  · rintro ⟨sum,z,h0,hs,hfree⟩
    have range (l : Index) : 0 ≤ stripGap γ i k z l ∧ stripGap γ i k z l < 1 := by
      by_cases a : l = 0
      · simp [a,h0]
      by_cases b : l = step thin
      · simp [b,hs]
      exact ⟨(hfree _ a b).1.le,(hfree _ a b).2⟩
    have kr : k = rotate (address γ z) i := by
      funext l; dsimp [rotate,address]
      symm; apply Int.ceil_eq_iff.mpr
      have h := range l; dsimp [stripGap] at h; constructor <;> linarith [h.1,h.2]
    have wall (l : Index) (hl : stripGap γ i k z l = 0) : OnLine γ z (i+l) := by
      rw [stripGap,kr] at hl
      exact (sub_eq_zero.mp hl).symm
    exact ⟨sum,z,kr,by simpa using wall 0 h0,wall _ hs⟩
  · rintro ⟨sum,z,rfl,h0,hs⟩
    have line0 : OnLine γ z (i+0) := by simpa using h0
    refine ⟨sum,z,?_,?_,?_⟩
    · simp [stripGap,rotate,show projection z i + γ i = _ from h0]
    · simp [stripGap,rotate,show projection z (i+step thin) + γ (i+step thin) = _ from hs]
    · intro l hn hns
      let y := projection z (i+l) + γ (i+l)
      have no : ¬OnLine γ z (i+l) := fun on => regular z i (i+step thin) (i+l)
        (by simpa [eq_comm] using step_ne) (by simpa [eq_comm] using hns)
        (by simpa using hn) ⟨h0,hs,on⟩
      change 0 < (⌈y⌉ : ℝ) - y ∧ (⌈y⌉ : ℝ) - y < 1
      change y ≠ (⌈y⌉ : ℝ) at no
      exact ⟨sub_pos.mpr (lt_of_le_of_ne (Int.le_ceil y) no),by linarith [Int.ceil_lt_add_one y]⟩

private theorem canonical_tile (i : Index) (k : Labels) (thin upper second : Bool) :
    crossingTile i k thin upper second =
      let v := evalLabel i k
      let u := direction i
      let w := direction (i+step thin)
      let top := v+u+w
      ⟨⟨point (v + (if second then w else u)), point (if upper then v else top),
        point (if upper then top else v)⟩, if thin then .thin else .thick⟩ := by
  cases upper <;> cases second <;>
    simp [crossingTile,realizeCorners,Face.corners,evalLabel_add,evalLabel_basis,add_assoc]

private theorem face_to_crossing (base : Index) (k : Labels) (f : Face) :
    realizeCorners base k f.corners = crossingTile (base+f.axis)
      (rotate (k+f.offset) f.axis) f.thin f.upper f.second := by
  rw [canonical_tile,eval_rotate]
  obtain ⟨i,thin,upper,second,off⟩ := f
  cases upper <;> cases second <;>
    simp [realizeCorners,Face.corners,evalLabel_add,evalLabel_basis,add_assoc]

private theorem direction_step (base : Index) (thin : Bool) :
    direction (base + step thin) = direction base * root^(if thin then 2 else 1 : ℕ) := by
  cases thin <;> simp only [step, Bool.false_eq_true,ite_false,ite_true, direction, Fin.val_add, ← pow_add]
  all_goals exact (pow_eq_pow_mod _ primitive.pow_eq_one).symm

/-- For a normalized crossing, give a frame and identify both of its ordered halves. -/
private theorem halves_at_crossing {γ : Index → ℝ} (regular : Regular γ) {base k thin upper}
    (h : Crosses γ base k thin upper) :
    ∃ s, ∃ f : Bridge.Frame s, s = fourCorners (evalLabel base k) (direction base) (direction (base+step thin)) ∧ HeightOrdered (γ := γ) f ∧
      ∀ second, crossingTile base k thin upper second = f.half (if upper then second else !second) := by
  obtain ⟨hs,z,rfl,hi,hj⟩ := (cross_iff regular ..).mp h
  let k := rotate (address γ z) base
  let low := dualVertex γ z
  let u := direction base
  let w := direction (base+step thin)
  let d : ℕ := if thin then 2 else 1
  have hw : w = u*root^d := direction_step _ _
  have hu : ‖u‖ = 1 := by simp [u,direction,norm_pow,primitive.norm'_eq_one (by decide)]
  have ne : base ≠ base + step thin := by cases thin <;> simp [step]
  have he : corners γ z = fourCorners low u w := crossing_shape regular ne hi hj
  have hd : d = 1 ∨ d = 2 := by cases thin <;> simp [d]
  have dir1 : direction (base+1) = direction base * root := by simpa [step] using direction_step base false
  have dir2 : direction (base+2) = direction base * root^2 := by simpa [step] using direction_step base true
  rw [sum_rotate] at hs
  cases upper
  · let f : Bridge.Frame (corners γ z) :=
      ⟨low+u+w,-u,by simpa using hu,d,hd,by
        rw [he,neg_mul,← hw]
        ext x
        simp only [fourCorners,mem_insert_iff,mem_singleton_iff]
        simp only [show low+u+w+-u = low+w by ring, show low+u+w+-w = low+u by ring,
          show low+w+-w = low by ring]
        tauto⟩
    refine ⟨_,f,by rw [eval_address]; exact he,⟨z,base,_,ne,hi,hj,rfl,?_⟩,?_⟩
    · simp only [height] at hs
      simp only [hs]
      change low+u+w = low+(u+w) ∧ low+u+w+-u+(-u)*root^d = low
      rw [neg_mul,← hw]
      constructor <;> ring
    · intro second; cases second <;> cases thin <;>
        simp [canonical_tile,Frame.half,Bridge.Frame.w,f,d,eval_address,low,u,w,step,neg_mul,
          dir1,dir2,add_left_comm,add_comm] <;> (try constructor) <;> apply congrArg point <;> ring
  · let f : Bridge.Frame (corners γ z) := ⟨low,u,hu,d,hd,by rwa [← hw]⟩
    refine ⟨_,f,by rw [eval_address]; exact he,⟨z,base,_,ne,hi,hj,rfl,?_⟩,?_⟩
    · simp only [height] at hs
      simp only [hs]
      exact ⟨rfl,by change low+u+u*root^d = low+(u+w); rw [← hw,add_assoc]⟩
    · intro second; cases second <;> cases thin <;>
        simp [canonical_tile,Frame.half,Bridge.Frame.w,f,d,eval_address,low,u,step,dir1,dir2]

theorem crossing_mem {γ : Index → ℝ} (regular : Regular γ) {base k thin upper}
    (h : Crosses γ base k thin upper) (second : Bool) :
    InTriangulation regular (crossingTile base k thin upper second) := by
  obtain ⟨s,f,_,hf,hs⟩ := halves_at_crossing regular h
  rw [hs]
  exact ordered_mem regular hf _

theorem mem_iff_crossing {γ : Index → ℝ} (regular : Regular γ) (balanced : ∑ j, γ j = 0) (t : Tile) :
    InTriangulation regular t ↔ ∃ i k thin upper second, Crosses γ i k thin upper ∧
      t = crossingTile i k thin upper second := by
  constructor
  · rintro ⟨s,hs,hand,rfl⟩
    obtain ⟨z,a,b,ab,ha,hb,he⟩ := (show RhombAt γ s from hs)
    have axes : ∀ a b : Index, a ≠ b → ∃ (i : Index) (thin : Bool),
        (a = i ∧ b = i+step thin) ∨ (b = i ∧ a = i+step thin) := by decide
    obtain ⟨i,thin,h⟩ := axes a b ab
    have on : OnLine γ z i ∧ OnLine γ z (i+step thin) := by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> tauto
    have ne : i ≠ i+step thin := by cases thin <;> simp [step]
    obtain ⟨upper,hheight⟩ : ∃ u : Bool, (∑ l, address γ z l) = height u := by
      rcases crossing_height regular balanced ne on.1 on.2 with h|h
      · exact ⟨false,h⟩
      · exact ⟨true,h⟩
    let k := rotate (address γ z) i
    have ck : Crosses γ i k thin upper := (cross_iff regular ..).mpr
      ⟨(sum_rotate ..).trans hheight,z,rfl,on⟩
    obtain ⟨r,f,hr,order,halves⟩ := halves_at_crossing regular ck
    have same : s = r := he.trans (by rw [hr,eval_address]; exact crossing_shape regular ne on.1 on.2)
    cases same
    obtain ⟨j,hj⟩ := ordered_halves regular (frameAt_ordered regular hs) order hand
    refine ⟨i,k,thin,upper,if upper then j else !j,ck,?_⟩
    rw [halves]; cases upper <;> simpa using hj
  · rintro ⟨i,k,thin,upper,second,h,rfl⟩
    exact crossing_mem regular h second

/-- Any child of an actual coarse-grid triangle lies in the fine-grid
triangulation after magnification. -/
theorem child_mem_triple {γ : Index → ℝ} (regular : Regular γ) (balanced : ∑ j, γ j = 0)
    (fine : Regular (triple γ)) {t u : Tile} (ht : InTriangulation regular t) (hu : u ∈ children t) :
    InTriangulation fine (expandTile u) := by
  obtain ⟨i,k,thin,upper,second,ck,rfl⟩ := (mem_iff_crossing regular balanced _).mp ht
  have hm := List.mem_map_of_mem (f := expandTile) hu
  change expandTile u ∈ (children (realizeCorners i k _)).map expandTile at hm
  rw [← realize_faces] at hm
  obtain ⟨f,hf,he⟩ := List.mem_map.mp hm
  rw [← he,face_to_crossing]
  exact crossing_mem fine (child_crosses balanced ck hf) f.second


end Gardner.Penrose.Inflation
