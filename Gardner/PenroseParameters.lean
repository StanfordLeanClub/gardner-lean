module
public import Gardner.PenroseConverse
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-! Recovery of a balanced phase and its singular wall choices from the marked rhombs. -/
@[expose] public section
noncomputable section
namespace Gardner.Penrose.Inflation
open Gardner.Robinson Bridge Filter Topology Set

/-- A balanced offset together with a regular endpoint selecting the side of each singular wall. -/
structure GridParameter where
  offset : Index → ℝ
  endpoint : Index → ℝ
  balanced : ∑ j, offset j = 0
  endpoint_balanced : ∑ j, endpoint j = 0
  regular : Regular endpoint

def GridParameter.velocity (p : GridParameter) := p.endpoint - p.offset
def GridParameter.rhombs (p : GridParameter) := resolvedRhombs p.offset p.velocity

/-- Coordinate on family `i+l` at the intersection of lines numbered `a,b`. -/
def lineValue (γ : Index → ℝ) (i : Index) (thin : Bool) (a b : ℤ) (l : Index) :=
  γ (i+l) + interpolate ratio thin (a-γ i) (b-γ (i+step thin)) l

theorem gap_eq_label_sub (γ : Index → ℝ) (i : Index) (k : Labels) (thin : Bool) (l : Index) :
    crossingGap γ i k thin l = k l - lineValue γ i thin (k 0) (k (step thin)) l := by
  unfold crossingGap lineValue; ring

private theorem velocity_eq (p : GridParameter) (i : Index) (thin : Bool) (a b : ℤ) (l : Index) :
    gapVelocity p.velocity i thin l =
      lineValue p.offset i thin a b l - lineValue p.endpoint i thin a b l := by
  cases thin <;> fin_cases l <;> simp [GridParameter.velocity,lineValue,gapVelocity,interpolate] <;> ring

private theorem value_sum (γ : Index → ℝ) (bal : ∑ j, γ j = 0) (i : Index)
    (thin : Bool) (a b : ℤ) : ∑ l, lineValue γ i thin a b l = 0 := by
  unfold lineValue
  rw [Finset.sum_add_distrib,show ∑ l, γ (i+l) = 0 from (sum_rotate γ i).trans bal,zero_add]
  cases thin <;> simp [interpolate,Fin.sum_univ_succ] <;> ring

private theorem value_walls (γ : Index → ℝ) (i : Index) (thin : Bool) (a b : ℤ) :
    lineValue γ i thin a b 0 = a ∧ lineValue γ i thin a b (step thin) = b := by
  simp [lineValue,(interp_wall thin _ _).1,(interp_wall thin _ _).2]

theorem endpoint_nonintegral (p : GridParameter) (i : Index) (thin : Bool) (a b : ℤ)
    {l : Index} (h₀ : l ≠ 0) (hs : l ≠ step thin) (m : ℤ) :
    lineValue p.endpoint i thin a b l ≠ m := by
  let k : Labels := fun j => if j = 0 then a else b
  have ne : step thin ≠ 0 := by cases thin <;> decide
  have h := regular_gap_ne p.regular i k thin h₀ hs (k l-m)
  simp only [gap_eq_label_sub, Int.cast_sub] at h
  simpa [k,ne] using h

private theorem pick_strip (x d : ℝ) (nz : ∀ n : ℤ, x = n → d ≠ 0) :
    ∃ k : ℤ, InsideStrip (k-x) d := by
  by_cases e : x = (⌈x⌉ : ℝ)
  · rcases lt_or_gt_of_ne (nz _ e) with h|h
    · refine ⟨⌈x⌉+1,?_⟩; simp [InsideStrip,← e,h]
    · exact ⟨⌈x⌉,by simp [InsideStrip,← e,h]⟩
  · exact ⟨⌈x⌉,Or.inl (sub_pos.mpr (lt_of_le_of_ne (Int.le_ceil x) e)),
      Or.inl (by linarith [Int.ceil_lt_add_one x])⟩

private theorem three_strips {x y z u v w : ℝ} (a : InsideStrip x u) (b : InsideStrip y v)
    (c : InsideStrip z w) (d : u+v+w=0) : 0 < x+y+z ∧ x+y+z < 3 := by
  unfold InsideStrip at *
  constructor
  · rcases a.1 with h|⟨h,h'⟩ <;> rcases b.1 with k|⟨k,k'⟩ <;>
      rcases c.1 with l|⟨l,l'⟩ <;> linarith
  · rcases a.2 with h|⟨h,h'⟩ <;> rcases b.2 with k|⟨k,k'⟩ <;>
      rcases c.2 with l|⟨l,l'⟩ <;> linarith

/-- Every pair of numbered lines has a resolved rhomb, including at multiple intersections. -/
theorem crossing_at_lines (p : GridParameter) (i : Index) (thin : Bool) (a b : ℤ) :
    ∃ (k : Labels) (u : Bool), k 0 = a ∧ k (step thin) = b ∧
      ResolvedCrosses p.offset p.velocity i k thin u := by
  classical
  let x := lineValue p.offset i thin a b
  let d := gapVelocity p.velocity i thin
  have pick (l : Index) (h₀ : l ≠ 0) (hs : l ≠ step thin) :
      ∃ n : ℤ, InsideStrip (n-x l) (d l) := by
    apply pick_strip
    intro n e zero
    exact endpoint_nonintegral p i thin a b h₀ hs n (by
      have h := velocity_eq p i thin a b l; change gapVelocity _ _ _ _ = 0 at zero
      dsimp [x] at e; linarith)
  let k : Labels := fun l => if h : l=0 then a else if h' : l=step thin then b else (pick l h h').choose
  have sne : step thin ≠ 0 := by cases thin <;> decide
  have k₀ : k 0 = a := by simp [k]
  have ks : k (step thin) = b := by simp [k,sne]
  let g (l : Index) := (k l : ℝ)-x l
  have inside (l : Index) (h₀ : l ≠ 0) (hs : l ≠ step thin) : InsideStrip (g l) (d l) := by
    simpa only [g,k,dite_eq_right h₀,dite_eq_right hs] using (pick l h₀ hs).choose_spec
  have sumg : ∑ l, g l = ((∑ l, k l : ℤ) : ℝ) := by
    simp [g,x,Finset.sum_sub_distrib,value_sum _ p.balanced]
  have sumd : ∑ l, d l = 0 := by
    simp only [d,velocity_eq p i thin a b,Finset.sum_sub_distrib,value_sum _ p.balanced,
      value_sum _ p.endpoint_balanced,sub_self]
  have wall := value_walls p.offset i thin a b
  have wall' := value_walls p.endpoint i thin a b
  have g₀ : g 0 = 0 := by simp [g,x,k₀,wall.1]
  have gs : g (step thin) = 0 := by simp [g,x,ks,wall.2]
  have d₀ : d 0 = 0 := by simp [d,velocity_eq p i thin a b,wall.1,wall'.1]
  have ds : d (step thin) = 0 := by simp [d,velocity_eq p i thin a b,wall.2,wall'.2]
  have bounds : 0 < ∑ l, g l ∧ ∑ l, g l < 3 := by
    cases thin
    · have h := three_strips (inside 2 (by decide) (by decide)) (inside 3 (by decide) (by decide))
        (inside 4 (by decide) (by decide))
      simp [Fin.sum_univ_succ,step,g₀,show g 1 = 0 from gs,add_assoc] at *
      apply h; linarith [show d 1 = 0 from ds]
    · have h := three_strips (inside 1 (by decide) (by decide)) (inside 3 (by decide) (by decide))
        (inside 4 (by decide) (by decide))
      simp [Fin.sum_univ_succ,step,g₀,show g 2 = 0 from gs,add_assoc] at *
      apply h; linarith [show d 2 = 0 from ds]
  rw [sumg] at bounds
  have bound : (0 : ℤ) < ∑ l, k l ∧ ∑ l, k l < 3 := by exact_mod_cast bounds
  obtain ⟨u,hu⟩ : ∃ u : Bool, ∑ l, k l = height u := by
    rcases (show ∑ l, k l = 1 ∨ ∑ l, k l = 2 by omega) with e|e
    · exact ⟨false,e⟩
    · exact ⟨true,e⟩
  exact ⟨k,u,k₀,ks,hu,fun l hn hs => by
    simpa only [gap_eq_label_sub,k₀,ks,g,x,d] using inside l hn hs⟩

/-- The ordered halves of the resolved rhombs recover exactly the resolved triangles. -/
theorem parameter_halves (p : GridParameter) :
    range (Matching.Half.triangle (T := p.rhombs)) = {t | ResolvedTriangle p.offset p.velocity t} := by
  apply Matching.assembled_halves
  · rintro _ ⟨i,k,t,u,s,h,rfl⟩
    obtain ⟨ε,conv,reg⟩ := regular_phase_sequence p.balanced p.endpoint_balanced p.regular
    obtain ⟨n,hn⟩ := (conv.eventually (crosses_along_ray p.offset p.velocity i k t u)).exists
    exact triangle_shape (reg n).2.2 (crossing_mem (reg n).2.2 (hn.mpr h) s)
  · rintro _ ⟨i,k,t,u,s,h,rfl⟩
    refine ⟨i,k,t,u,!s,h,?_⟩
    cases u <;> cases s <;>
      simp [Plane.Marking.partner,canonical_tile,point,Prod.ext_iff] <;>
      constructor <;> ring

def signedDir (u : Bool) (i : Index) : ℂ := if u then direction i else -direction i

private theorem signedDir_inj {u v : Bool} {i j : Index} (h : signedDir u i = signedDir v j) :
    u = v ∧ i = j := by
  have fifth (k : Index) : direction k ^ 5 = 1 := by
    rw [direction,← pow_mul,Nat.mul_comm,pow_mul,primitive.pow_eq_one,one_pow]
  have inj {a b : Index} (e : direction a = direction b) := Fin.ext (primitive.pow_inj a.isLt b.isLt e)
  cases u <;> cases v <;> simp [signedDir] at h ⊢
  · exact inj h
  · have e := congrArg (· ^ 5) h; rw [show (-direction i)^5 = -(direction i^5) by ring,fifth,fifth] at e; norm_num at e
  · have e := congrArg (· ^ 5) h; rw [show (-direction j)^5 = -(direction j^5) by ring,fifth,fifth] at e; norm_num at e
  · exact inj h

theorem code_edges (i : Index) (k : Labels) (t u s : Bool) :
    let r := crossingTile i k t u s
    (coord r.a - coord r.b,coord r.c - coord r.a) =
      if s == u then (signedDir u (i+step t),signedDir u i)
      else (signedDir u i,signedDir u (i+step t)) := by
  cases s <;> cases u <;> simp [canonical_tile,signedDir]

def edgePair (b : Tile) := (coord b.a-coord b.b,coord b.c-coord b.a)

theorem crossing_axes_inj {i j : Index} {k m : Labels} {t v u w s r : Bool}
    (eq : edgePair (crossingTile i k t u s) = edgePair (crossingTile j m v w r)) :
    i=j ∧ t=v ∧ u=w ∧ s=r := by
  let order (i : Index) (t u s : Bool) := if s == u then (i+step t,i) else (i,i+step t)
  have encode : ∀ (i j : Index) (t v u s r : Bool), order i t u s = order j v u r →
      i=j ∧ t=v ∧ s=r := by decide +kernel
  have e := eq
  change (_,_) = (_,_) at e
  rw [code_edges,code_edges] at e
  have axes : (signedDir u (order i t u s).1,signedDir u (order i t u s).2) =
      (signedDir w (order j v w r).1,signedDir w (order j v w r).2) := by
    dsimp only [order]; split at e <;> rename_i ha <;> split at e <;> rename_i hb <;> simpa [ha,hb] using e
  obtain ⟨rfl,one⟩ := signedDir_inj (Prod.mk.inj axes).1
  have two := (signedDir_inj (Prod.mk.inj axes).2).2
  obtain ⟨rfl,rfl,rfl⟩ := encode _ _ _ _ _ _ _ (Prod.ext one two)
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem crossing_code_inj {i j : Index} {k m : Labels} {t v u w s r : Bool}
    (eq : crossingTile i k t u s = crossingTile j m v w r)
    (hk : ∑ l, k l = height u) (hm : ∑ l, m l = height w) :
    i=j ∧ t=v ∧ u=w ∧ s=r ∧ k=m := by
  obtain ⟨rfl,rfl,rfl,rfl⟩ := crossing_axes_inj (congrArg edgePair eq)
  exact ⟨rfl,rfl,rfl,rfl,same_crossing_label _ _ _ _ eq (hk.trans hm.symm)⟩

theorem crosses_iff_triangle (p : GridParameter) (i : Index) (k : Labels) (t u : Bool)
    (hk : ∑ l, k l = height u) :
    ResolvedCrosses p.offset p.velocity i k t u ↔
      ResolvedTriangle p.offset p.velocity (crossingTile i k t u false) := by
  constructor
  · exact fun h => ⟨_,_,_,_,_,h,rfl⟩
  · rintro ⟨j,m,v,w,s,h,eq⟩
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := crossing_code_inj eq hk h.1
    exact h

theorem same_crossings_iff (p q : GridParameter) : p.rhombs = q.rhombs ↔
    ∀ i k t u, ResolvedCrosses p.offset p.velocity i k t u ↔
      ResolvedCrosses q.offset q.velocity i k t u := by
  constructor
  · intro e i k t u
    have tri := (parameter_halves p).symm.trans ((congrArg (fun T => range (Matching.Half.triangle (T := T))) e).trans (parameter_halves q))
    by_cases h : ∑ l, k l = height u
    · rw [crosses_iff_triangle p _ _ _ _ h,crosses_iff_triangle q _ _ _ _ h]
      exact Set.ext_iff.mp tri _
    · simp [ResolvedCrosses,h]
  · intro h
    ext r
    change (∃ b, ResolvedTriangle _ _ _) ↔ ∃ b, ResolvedTriangle _ _ _
    simp only [ResolvedTriangle,h]

theorem dense_golden_integers : Dense {x : ℝ | ∃ a b : ℤ, x = a + ratio*b} := by
  let H : AddSubgroup ℝ := {
    carrier := {x | ∃ a b : ℤ, x = a + ratio*b}
    zero_mem' := ⟨0,0,by simp⟩
    add_mem' := by rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩; exact ⟨a+c,b+d,by push_cast; ring⟩
    neg_mem' := by rintro _ ⟨a,b,rfl⟩; exact ⟨-a,-b,by push_cast; ring⟩ }
  have irr : Irrational (ratio / 1) := by simpa [ratio] using Real.goldenRatio_irrational.sub_ratCast 1
  change Dense (H : Set ℝ)
  apply ((dense_addSubgroupClosure_pair_iff.mpr irr)).mono
  change AddSubgroup.closure {ratio,1} ≤ H
  rw [AddSubgroup.closure_le]
  exact pair_subset_iff.mpr ⟨⟨0,1,by simp⟩,⟨1,0,by simp⟩⟩

private theorem recover_discrepancy (p q : GridParameter) (eq : p.rhombs = q.rhombs) (j : Index) :
    discrepancy p.offset j = discrepancy q.offset j := by
  suffices le : ∀ (p q : GridParameter), p.rhombs = q.rhombs → discrepancy p.offset j ≤ discrepancy q.offset j from
    le_antisymm (le p q eq) (le q p eq.symm)
  intro p q eq
  by_contra! h
  obtain ⟨_,⟨lo,hi⟩,m,n,rfl⟩ := dense_golden_integers.inter_open_nonempty
    _ isOpen_Ioo (Set.nonempty_Ioo.mpr h)
  let i := j-1
  obtain ⟨k,u,ka,kb,hp⟩ := crossing_at_lines p i false 0 (-n)
  have hq := ((same_crossings_iff p q).mp eq i k false u).mp hp
  have calcGap (f : Index → ℝ) : crossingGap f i k false 2 =
      (k 2 : ℝ) + ratio*n - discrepancy f j := by
    have a : i+2=j+1 := by dsimp [i]; abel
    have b : i+1=j := by simp [i]
    simp [crossingGap,step,interpolate,ka,show k 1 = -n from kb,a,b,discrepancy,i]
    ring
  have hp' := hp.2 2 (by decide) (by decide)
  have hq' := hq.2 2 (by decide) (by decide)
  rw [calcGap] at hp' hq'
  have lower : (m : ℝ) < k 2 := by rcases hp'.1 with h|⟨h,_⟩ <;> linarith
  have upper : (k 2 : ℝ) < m+1 := by rcases hq'.2 with h|⟨h,_⟩ <;> linarith
  have : k 2 < m+1 := by exact_mod_cast upper
  have : m < k 2 := by exact_mod_cast lower
  omega

theorem projection_of_discrepancy {γ δ : Index → ℝ} (h : ∀ j, discrepancy γ j = discrepancy δ j) :
    ∃ z : ℂ, ∀ j, δ j = γ j + projection z j := by
  obtain ⟨z,hz⟩ := Frame.realize 0 (δ 0-γ 0) (δ 1-γ 1)
  have a : projection z 0 = δ 0-γ 0 := hz 0
  have b : projection z 1 = δ 1-γ 1 := hz 1
  let e j := δ j-γ j-projection z j
  have recu (j : Index) : e (j-1)+e (j+1) = ratio*e j := by
    have d := h j; unfold discrepancy at d
    dsimp [e]; linear_combination -d - Frame.proj_step z j
  have h₀ : e 0=0 := by simp [e,a]
  have h₁ : e 1=0 := by simp [e,b]
  have h₂ : e 2=0 := by simpa [h₀,h₁] using (show e 0+e 2=ratio*e 1 from recu 1)
  have h₃ : e 3=0 := by simpa [h₁,h₂] using (show e 1+e 3=ratio*e 2 from recu 2)
  have h₄ : e 4=0 := by simpa [h₂,h₃] using (show e 2+e 4=ratio*e 3 from recu 3)
  refine ⟨z,fun j => ?_⟩
  have hj : e j=0 := by fin_cases j <;> assumption
  dsimp [e] at hj; linarith

theorem lineValue_gauge {γ δ : Index → ℝ} {z : ℂ} (hz : ∀ j, δ j = γ j + projection z j)
    (i : Index) (t : Bool) (a b : ℤ) (l : Index) :
    lineValue δ i t a b l = lineValue γ i t a b l := by
  unfold lineValue
  simp only [hz,projection_interp z i t l]
  cases t <;> fin_cases l <;> simp [interpolate] <;> ring

/-- At an integral triple crossing, record which side is selected. Off the
wall, the direction of approach has no effect. -/
def SameWallSides (p q : GridParameter) : Prop :=
  ∀ i t (a b : ℤ) l, l ≠ 0 → l ≠ step t → ∀ n : ℤ, lineValue p.offset i t a b l = n →
    (0 < gapVelocity p.velocity i t l ↔ 0 < gapVelocity q.velocity i t l)

/-- Uniqueness in a fixed physical frame. Moving the origin of the auxiliary
grid is the entire continuous ambiguity. At a singular offset the incident
wall sides are also determined by the actual decorated tiles. -/
theorem rhombs_eq_iff (p q : GridParameter) : p.rhombs = q.rhombs ↔
    (∃ z : ℂ, ∀ j, q.offset j = p.offset j + projection z j) ∧ SameWallSides p q := by
  constructor
  · intro eq
    obtain ⟨z,hz⟩ := projection_of_discrepancy (recover_discrepancy p q eq)
    refine ⟨⟨z,hz⟩,?_⟩
    intro i t a b l h₀ hs n wall
    obtain ⟨k,u,ha,hb,hp⟩ := crossing_at_lines p i t a b
    have hq := ((same_crossings_iff p q).mp eq ..).mp hp
    have s := hp.2 l h₀ hs
    have r := hq.2 l h₀ hs
    simp only [gap_eq_label_sub,ha,hb,lineValue_gauge hz,wall,InsideStrip] at s r
    have gap : k l = n ∨ k l = n+1 := by
      have low : (n : ℝ) ≤ k l := by rcases s.1 with h|⟨h,_⟩ <;> linarith
      have high : (k l : ℝ) ≤ n+1 := by rcases s.2 with h|⟨h,_⟩ <;> linarith
      have : n ≤ k l := by exact_mod_cast low
      have : k l ≤ n+1 := by exact_mod_cast high
      omega
    rcases gap with e|e <;> simp [e] at s r <;> grind
  · rintro ⟨⟨z,hz⟩,side⟩
    apply (same_crossings_iff p q).mpr
    intro i k t u
    unfold ResolvedCrosses
    refine and_congr_right fun _ => forall_congr' fun l => imp_congr_right fun h₀ =>
      imp_congr_right fun hs => ?_
    simp only [gap_eq_label_sub,lineValue_gauge hz]
    let x := lineValue p.offset i t (k 0) (k (step t)) l
    change InsideStrip (k l-x) _ ↔ InsideStrip (k l-x) _
    have atWall (n : ℤ) (e : x = n) :
        (0 < gapVelocity p.velocity i t l ↔ 0 < gapVelocity q.velocity i t l) ∧
        (gapVelocity p.velocity i t l < 0 ↔ gapVelocity q.velocity i t l < 0) := by
      have neq (r : GridParameter) (he : lineValue r.offset i t (k 0) (k (step t)) l = n) :
          gapVelocity r.velocity i t l ≠ 0 := by
        rw [velocity_eq r i t (k 0) (k (step t)),he,sub_ne_zero]
        exact (endpoint_nonintegral r i t _ _ h₀ hs n).symm
      have a := neq p e
      have b := neq q ((lineValue_gauge hz ..).trans e)
      have h := side i t _ _ l h₀ hs n e
      exact ⟨h,by grind⟩
    by_cases a : (k l : ℝ)-x=0
    · simp [InsideStrip,a,(atWall (k l) (by linarith)).1]
    by_cases b : (k l : ℝ)-x=1
    · simp [InsideStrip,b,(atWall (k l-1) (by push_cast; linarith)).2]
    simp [InsideStrip,a,b]

end Gardner.Penrose.Inflation
