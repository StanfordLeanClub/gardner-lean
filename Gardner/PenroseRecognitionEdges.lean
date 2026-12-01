module
public import Gardner.PenrosePlane
import Mathlib.Tactic.LinearCombination

/-! Boundary substitution for marked Robinson triangles. Both equal sides
carry directed P3 marks. The unequal side is the oriented diagonal where
two triangles of the same kind assemble to form a rhomb. -/
@[expose] public section
namespace Gardner.Robinson.Plane
namespace Marking
noncomputable section

inductive Mark | single | double | thinBase | thickBase deriving DecidableEq
structure Edge where
  mark : Mark
  src : Point
  dst : Point
  deriving DecidableEq

def determinant (t : Tile) := side 1 t.a t.b t.c

def sign (x : ℝ) : ℤ := if 0 < x then 1 else if x < 0 then -1 else 0

private theorem sign_scale {x s : ℝ} (hs : 0 < s) : sign (s*x) = sign x := by
  rcases lt_trichotomy 0 x with h|h|h
  · simp [sign,h,mul_pos hs h]
  · simp [← h,sign]
  · simp [sign,h,h.not_gt,mul_neg_of_pos_of_neg hs h,(mul_neg_of_pos_of_neg hs h).not_gt]

private theorem sign_neg (x : ℝ) : sign (-x) = - sign x := by
  rcases lt_trichotomy 0 x with h|h|h
  · simp [sign,h,h.not_gt]
  · simp [← h,sign]
  · simp [sign,h,h.not_gt]

def sides (t : Tile) : Edge × Edge × Edge :=
  match t.kind with
  | .thin => (⟨.single,t.a,t.b⟩, ⟨.double,t.a,t.c⟩, ⟨.thinBase,t.b,t.c⟩)
  | .thick => (⟨.single,t.b,t.a⟩, ⟨.double,t.a,t.c⟩, ⟨.thickBase,t.b,t.c⟩)

/-- Integrate a test function along the positively oriented boundary.
The directed markings fix a common sign convention for adjoining tiles. -/
def boundary (t : Tile) (w : Edge → ℤ) : ℤ :=
  let (s,d,b) := sides t
  sign (determinant t) * ((if t.kind = .thin then w s else -w s) - w d + w b)

/-- The ordered marked boundary pieces on refining one edge. -/
def refineEdge (w : Edge → ℤ) (e : Edge) : ℤ :=
  let p := cut e.src e.dst
  match e.mark with
  | .single => - w ⟨.double,p,e.src⟩ + w ⟨.thinBase,p,e.dst⟩
  | .double => - w ⟨.thickBase,e.dst,e.src⟩
  | .thinBase => - w ⟨.double,e.dst,e.src⟩
  | .thickBase => - w ⟨.thickBase,p,e.src⟩ - w ⟨.single,e.dst,p⟩

private def tri (a b c : Point) (k : Kind) : Tile := ⟨⟨a,b,c⟩,k⟩

/-- Internal edges cancel with their neighbors, and each boundary edge
subdivides solely according to its mark and marked direction. -/
theorem children_boundary (t : Tile) (w : Edge → ℤ) :
    ((children t).map (boundary · w)).sum = boundary t (refineEdge w) := by
  obtain ⟨⟨a,b,c⟩,k⟩ := t
  let D := side 1 a b c
  have h₁ : determinant (tri c (cut a b) b .thin) = (1-ratio)*D := by
    simp only [tri,determinant,cut,side,D]; ring
  have h₂ : determinant (tri (cut a b) c a .thick) = ratio*D := by
    simp only [tri,determinant,cut,side,D]; ring
  let r := cut b c
  let q := cut b a
  have h₃ : determinant (tri r c a .thick) = (1-ratio)*D := by
    simp only [r,tri,determinant,cut,side,D]; ring
  have h₄ : determinant (tri q r b .thick) = -(ratio^2*D) := by
    simp only [r,q,tri,determinant,cut,side,D]; ring
  have h₅ : determinant (tri r q a .thin) = -(ratio*(1-ratio)*D) := by
    simp only [r,q,tri,determinant,cut,side,D]; ring
  have h₀ (k : Kind) : determinant (tri a b c k) = D := rfl
  simp only [tri,r,q] at h₀ h₁ h₂ h₃ h₄ h₅
  have lo := ratio_pos
  have hi := sub_pos.mpr ratio_lt_one
  cases k with
  | thin =>
    change boundary (tri c (cut a b) b .thin) w + (boundary (tri (cut a b) c a .thick) w + 0)
      = boundary (tri a b c .thin) (refineEdge w)
    simp only [boundary,h₁,h₂,h₀,sign_scale hi,sign_scale lo,sides,tri,refineEdge,
      ite_true,reduceCtorEq,ite_false]
    ring
  | thick =>
    change boundary (tri r c a .thick) w + (boundary (tri q r b .thick) w +
      (boundary (tri r q a .thin) w + 0)) = boundary (tri a b c .thick) (refineEdge w)
    simp only [boundary,h₃,h₄,h₅,h₀,sign_neg,sign_scale hi,sign_scale (sq_pos_of_pos lo),
      sign_scale (mul_pos lo hi),sides,tri,refineEdge,ite_true,reduceCtorEq,ite_false,r,q]
    ring

theorem patch_boundary (p : List Tile) (n : ℕ) (w : Edge → ℤ) :
    ((iterations p n).map (boundary · w)).sum =
      (p.map (boundary · (refineEdge^[n] w))).sum := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ← ih]
    change (((iterations p n).flatMap children).map (boundary · w)).sum = _
    generalize iterations p n = ts
    induction ts with
    | nil => rfl
    | cons t tail ih =>
      simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,
        List.sum_cons,children_boundary,ih]

private theorem inherited_inside {p : Tile} {n u x}
    (hu : u ∈ iterations [p] n) (hx : Inside u.toTriangle x) : Inside p.toTriangle x := by
  induction n generalizing u with
  | zero => simpa only [iterations,List.mem_singleton] using (List.mem_singleton.mp hu ▸ hx : Inside p.toTriangle x)
  | succ n ih =>
    obtain ⟨t, ht, hu⟩ := List.mem_flatMap.mp hu
    exact ih ht (children_inside t u hu x hx)

private theorem inside_mono {n m x} (h : n ≤ m) (hx : Inside (supertile n).toTriangle x) :
    Inside (supertile m).toTriangle x := by
  induction h with
  | refl => exact hx
  | step _ ih => exact inherited_inside (supertile_child _) ih

private theorem patch_mono {n m} (h : n ≤ m) : patch n ⊆ patch m := by
  induction h with
  | refl => exact List.Subset.refl _
  | step _ ih => exact List.Subset.trans ih (patch_nested _)

/-- Test for occurrence of a particular directed marked edge. -/
def probe (e f : Edge) : ℤ := if f = e then 1 else 0

private theorem cut_on (a b p q : Point)
    (hp : side 1 a b p = 0) (hq : side 1 a b q = 0) : side 1 a b (cut p q) = 0 := by
  calc
    _ = (1-ratio)*side 1 a b p + ratio*side 1 a b q := by unfold side cut; ring
    _ = _ := by rw [hp,hq]; ring

private theorem misses_line (e : Edge) (a b : Point) (he : side 1 a b e.src ≠ 0)
    (n : ℕ) (f : Edge) (h₁ : side 1 a b f.src = 0) (h₂ : side 1 a b f.dst = 0) :
    (refineEdge^[n] (probe e)) f = 0 := by
  induction n generalizing f with
  | zero =>
    change probe e f = 0
    have ne : f ≠ e := fun h => he (h ▸ h₁)
    simp [probe,ne]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨k,p,q⟩ := f
    change side 1 a b p = 0 at h₁
    change side 1 a b q = 0 at h₂
    have hc := cut_on a b p q h₁ h₂
    cases k with
    | single => simp only [refineEdge,ih ⟨.double,cut p q,p⟩ hc h₁,ih ⟨.thinBase,cut p q,q⟩ hc h₂,neg_zero,add_zero]
    | double => simp only [refineEdge,ih ⟨.thickBase,q,p⟩ h₂ h₁,neg_zero]
    | thinBase => simp only [refineEdge,ih ⟨.double,q,p⟩ h₂ h₁,neg_zero]
    | thickBase => simp only [refineEdge,ih ⟨.thickBase,cut p q,p⟩ hc h₁,ih ⟨.single,q,cut p q⟩ h₂ hc,neg_zero,sub_zero]

private theorem boundary_misses (p : Tile) (e : Edge) (hx : Inside p.toTriangle e.src) (n : ℕ) :
    boundary p (refineEdge^[n] (probe e)) = 0 := by
  have nz (a b : Point) (h : 0 < side 1 a b e.src ∨ 0 < side (-1) a b e.src) :
      side 1 a b e.src ≠ 0 := by rcases h with h|h <;> unfold side at * <;> linarith
  have H (a b : Point) (h : side 1 a b e.src ≠ 0) (k : Mark) :
      (refineEdge^[n] (probe e)) ⟨k,a,b⟩ = 0 ∧ (refineEdge^[n] (probe e)) ⟨k,b,a⟩ = 0 := by
    constructor <;> apply misses_line e a b h <;> simp [side,mul_comm]
  have ab := H p.a p.b (nz _ _ (hx.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))) .single
  have bc := H p.b p.c (nz _ _ (hx.elim (fun h => Or.inl h.2.1) (fun h => Or.inr h.2.1)))
  have ca := H p.c p.a (nz _ _ (hx.elim (fun h => Or.inl h.2.2) (fun h => Or.inr h.2.2))) .double
  cases h : p.kind <;> simp [boundary,sides,h,ab,bc,ca]

/-- Every marked edge has net signed incidence zero in a finite patch
containing any specified base tile and lying around the edge's source. -/
theorem balanced_patch (e : Edge) {t : Tile} (ht : InTiling t) :
    ∃ n, t ∈ patch n ∧ ((patch n).map (boundary · (probe e))).sum = 0 := by
  obtain ⟨n,ht⟩ := ht
  obtain ⟨m,hm⟩ := supertiles_exhaust e.src
  let k := max n m
  refine ⟨k, patch_mono (Nat.le_max_left ..) ht, ?_⟩
  rw [patch, patch_boundary]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  exact boundary_misses _ _ (inside_mono (Nat.le_max_right ..) hm) _

private theorem tile_nondegenerate {t : Tile} (ht : InTiling t) : determinant t ≠ 0 := by
  obtain ⟨hs,hab,hac,hbc⟩ := tile_shape ht
  have identity : 4*(determinant t)^2 =
      4*distanceSq t.a t.b*distanceSq t.a t.c -
      (distanceSq t.a t.b + distanceSq t.a t.c - distanceSq t.b t.c)^2 := by
    unfold determinant side distanceSq
    ring
  rw [hab,hac] at identity
  have rr := ratio_pos
  have rl := ratio_lt_one
  have lengths : 0 < distanceSq t.b t.c ∧ distanceSq t.b t.c < 4*unitSq := by
    rw [hbc]
    cases t.kind with
    | thin =>
      exact ⟨mul_pos (sq_pos_of_pos rr) hs, mul_lt_mul_of_pos_right (by nlinarith [ratio_sq]) hs⟩
    | thick =>
      exact ⟨mul_pos (by positivity) hs, mul_lt_mul_of_pos_right (by nlinarith [ratio_sq]) hs⟩
  intro zero
  rw [zero] at identity
  nlinarith [mul_pos lengths.1 (sub_pos.mpr lengths.2)]

private theorem sign_ne {x : ℝ} (h : x ≠ 0) : sign x ≠ 0 := by
  rcases lt_or_gt_of_ne h with h|h <;> simp [sign,h,h.asymm]

/-- Each signed incidence is paired across the very same directed marked
segment by a different tile of the infinite Robinson plane. -/
theorem edge_mate {t : Tile} (ht : InTiling t) (e : Edge)
    (he : e = (sides t).1 ∨ e = (sides t).2.1 ∨ e = (sides t).2.2) :
    ∃ u, InTiling u ∧ u ≠ t ∧ boundary t (probe e)*boundary u (probe e) < 0 := by
  have ne : boundary t (probe e) ≠ 0 := by
    have hn := sign_ne (tile_nondegenerate ht)
    rcases he with rfl|rfl|rfl <;> cases h : t.kind <;>
      simp [boundary,probe,sides,h,hn]
  obtain ⟨n,hn,total⟩ := balanced_patch e ht
  let f (u : Tile) := boundary u (probe e)
  have zero : ((patch n).map f).sum = 0 := total
  have opposite : ∃ u ∈ patch n, f t * f u < 0 := by
    by_contra! all
    change f t ≠ 0 at ne
    rcases lt_or_gt_of_ne ne with h|h
    · have H := List.sum_lt_sum f (fun _ => (0:ℤ)) (l := patch n)
          (fun u hu => le_of_not_gt fun h' => (all u hu).not_gt (mul_neg_of_neg_of_pos h h'))
          ⟨t,hn,h⟩
      simp [zero] at H
    · have H := List.sum_lt_sum (fun _ => (0:ℤ)) f (l := patch n)
          (fun u hu => le_of_not_gt fun h' => (all u hu).not_gt (mul_neg_of_pos_of_neg h h'))
          ⟨t,hn,h⟩
      simp [zero] at H
  obtain ⟨u,hu,op⟩ := opposite
  exact ⟨u,⟨n,hu⟩,fun eqn => by rw [eqn] at op; nlinarith [sq_nonneg (f t)],op⟩

/-- The base of every triangle is the shared diagonal of two distinct
same-kind triangles with identically ordered endpoints. -/
theorem diagonal_mate {t : Tile} (ht : InTiling t) :
    ∃ u, InTiling u ∧ u ≠ t ∧ u.kind = t.kind ∧ u.b = t.b ∧ u.c = t.c := by
  obtain ⟨u,hu,ne,op⟩ := edge_mate ht (sides t).2.2 (Or.inr (Or.inr rfl))
  refine ⟨u,hu,ne,?_⟩
  have hn : boundary u (probe (sides t).2.2) ≠ 0 := by intro hh; rw [hh,mul_zero] at op; omega
  cases hk : t.kind <;> cases hj : u.kind <;>
    simp [boundary,sides,hk,hj,probe] at hn ⊢ <;>
    exact ⟨hn.1,hn.2.1⟩

private def dot (p q : Point) := p.1*q.1+p.2*q.2

private theorem dot_pos {p : Point} (hn : p ≠ 0) : 0 < dot p p := by
  unfold dot
  by_cases hx : p.1 = 0
  · have hy : p.2 ≠ 0 := fun hy => hn (Prod.ext hx hy)
    nlinarith only [hx,sq_pos_of_ne_zero hy]
  · nlinarith only [sq_pos_of_ne_zero hx,sq_nonneg p.2]

private theorem opposite_apex {a z b c : Point} (haz : z ≠ a) (hbc : c ≠ b)
    (hab : distanceSq a b = distanceSq a c) (hzb : distanceSq z b = distanceSq a b)
    (hzc : distanceSq z c = distanceSq a b) : z = b+c-a := by
  let u := z-a
  let v := c-b
  let d := a+z-(b+c)
  have uv : dot u v = 0 := by
    simp only [dot,u,v,Prod.fst_sub,Prod.snd_sub,distanceSq] at *
    linear_combination (hzb - hzc - hab)/2
  have ud : dot u d = 0 := by
    simp only [dot,u,d,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,distanceSq] at *
    linear_combination (hzb + hzc + hab)/2
  have vd : dot v d = 0 := by
    simp only [dot,v,d,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,distanceSq] at *
    linear_combination (hzb - hzc + hab)/2
  let det := u.1*v.2-u.2*v.1
  have detne : det ≠ 0 := by
    have idn : det^2+(dot u v)^2 = dot u u * dot v v := by unfold det dot; ring
    have pos := mul_pos (dot_pos (sub_ne_zero.mpr haz)) (dot_pos (sub_ne_zero.mpr hbc))
    change 0 < dot u u * dot v v at pos
    intro zero
    rw [zero,uv] at idn
    linarith
  have coord (k : ℝ) (h : det*k=0) : k=0 := (mul_eq_zero.mp h).resolve_left detne
  have d₁ : d.1 = 0 := by
    apply coord
    unfold det dot at *
    linear_combination v.2*ud-u.2*vd
  have d₂ : d.2 = 0 := by
    apply coord
    unfold det dot at *
    linear_combination u.1*vd-v.1*ud
  have eqn : a+z = b+c := sub_eq_zero.mp (Prod.ext d₁ d₂ : d=0)
  exact eq_sub_of_add_eq (by simpa [add_comm z a] using eqn)

/-- Reflect an isosceles triangle across its base. Both halves retain
the same directed diagonal, so this operation preserves its markings. -/
def partner (t : Tile) : Tile := ⟨⟨t.b+t.c-t.a,t.b,t.c⟩,t.kind⟩

theorem partner_involutive (t : Tile) : partner (partner t) = t := by
  obtain ⟨⟨a,b,c⟩,k⟩ := t
  simp [partner]

/-- Closing each triangle to a rhomb by reflecting across its diagonal
pairs actual tiles of the substitution plane. -/
theorem rhomb_partner {t : Tile} (ht : InTiling t) : InTiling (partner t) ∧ partner t ≠ t := by
  obtain ⟨u,hu,ne,kindEq,bEq,cEq⟩ := diagonal_mate ht
  have ext (z t : Tile) (h₁ : z.a=t.a) (h₂ : z.b=t.b) (h₃ : z.c=t.c) (h₄ : z.kind=t.kind) : z=t := by
    cases z; cases t; congr 1
    rename_i tri k tri' k'
    cases tri; cases tri'
    congr
  have az : u.a ≠ t.a := fun eqn => ne (ext _ _ eqn bEq cEq kindEq)
  have bc : t.c ≠ t.b := by
    intro eqn
    exact tile_nondegenerate ht (by simp [determinant,side,eqn,mul_comm])
  obtain ⟨_,ab,ac,_⟩ := tile_shape ht
  obtain ⟨_,zb,zc,_⟩ := tile_shape hu
  rw [bEq] at zb
  rw [cEq] at zc
  have apex := opposite_apex az bc (ab.trans ac.symm) (zb.trans ab.symm) (zc.trans ab.symm)
  have eqn : u=partner t := ext _ _ apex bEq cEq kindEq
  simpa [← eqn] using And.intro hu ne

end
end Marking
end Gardner.Robinson.Plane
