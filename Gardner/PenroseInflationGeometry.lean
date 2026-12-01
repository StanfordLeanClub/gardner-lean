module
public import Gardner.PenroseInflationCertificate
public import Gardner.PenroseFrame
import Mathlib.Tactic.Module

/-! Euclidean realization of the integer-label subdivision certificates. -/
@[expose] public section
noncomputable section
namespace Gardner.Penrose.Inflation
open Gardner.Robinson Gardner.Penrose.Bridge

def evalLabel (base : Index) (k : Labels) : ℂ :=
  ∑ j, (k j : ℂ) * direction (base+j)

theorem evalLabel_add (base : Index) (k m : Labels) :
    evalLabel base (k+m) = evalLabel base k + evalLabel base m := by
  simp [evalLabel, add_mul, Finset.sum_add_distrib]

theorem evalLabel_sub (base : Index) (k m : Labels) :
    evalLabel base (k-m) = evalLabel base k - evalLabel base m := by
  simp [evalLabel, sub_mul, Finset.sum_sub_distrib]

theorem evalLabel_basis (base i : Index) : evalLabel base (basis i) = direction (base+i) := by
  simp [evalLabel,basis,ite_mul]

theorem evalLabel_zero (base : Index) : evalLabel base 0 = 0 := by simp [evalLabel]

private theorem dirs_sum (base : Index) : ∑ j : Index, direction (base+j) = 0 := by
  have shift (j : Index) : direction (base+j) = direction base * direction j := by
    simp only [direction, Fin.val_add, ← pow_add]
    exact (pow_eq_pow_mod _ primitive.pow_eq_one).symm
  simp_rw [shift, ← Finset.mul_sum]
  have h : ∑ j : Index, direction j = 0 := by
    unfold direction
    rw [Fin.sum_univ_eq_sum_range]; exact primitive.geom_sum_eq_zero (by decide)
  rw [h, mul_zero]

theorem evalLabel_triple (base : Index) (k : Labels) :
    evalLabel base (triple k) = (Real.goldenRatio : ℂ) * evalLabel base k := by
  let D := fun j : Index => direction (base+j)
  have cycle : ∑ j, ((triple k j : ℤ) : ℂ) * D j =
      ∑ j, (k j : ℂ) * (D (j-1) + D j + D (j+1)) := by
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
      triple, Int.cast_add]
    change ((k 4:ℂ)+k 0+k 1)*D 0 + (((k 0:ℂ)+k 1+k 2)*D 1 +
      (((k 1:ℂ)+k 2+k 3)*D 2 + (((k 2:ℂ)+k 3+k 4)*D 3 + ((k 3:ℂ)+k 4+k 0)*D 4))) =
      (k 0:ℂ)*(D 4+D 0+D 1) + ((k 1:ℂ)*(D 0+D 1+D 2) + ((k 2:ℂ)*(D 1+D 2+D 3) +
        ((k 3:ℂ)*(D 2+D 3+D 4) + (k 4:ℂ)*(D 3+D 4+D 0))))
    ring
  have step' (j : Index) :
      D (j-1)+D j+D (j+1) = (Real.goldenRatio : ℂ) * D j := by
    simpa only [D,add_assoc,add_sub_assoc] using Frame.triple_direction (base+j)
  unfold evalLabel
  change _ = _
  rw [cycle, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [step']; ring

private theorem evalLabel_normal (base : Index) (k : Labels) :
    evalLabel base (fun j => k j - k 4) = evalLabel base k := by
  change evalLabel base (k - fun _ => k 4) = _
  rw [evalLabel_sub]
  simp [evalLabel, ← Finset.mul_sum, dirs_sum]

def realizeCorners (base : Index) (origin : Labels) (t : Corners) : Tile :=
  let p (k : Labels) := point (evalLabel base (origin+k))
  ⟨⟨p t.a,p t.b,p t.c⟩,if t.thin then .thin else .thick⟩

def expandTile (t : Tile) : Tile :=
  ⟨⟨Real.goldenRatio • t.a,Real.goldenRatio • t.b,Real.goldenRatio • t.c⟩,t.kind⟩

private theorem realize_normal (base : Index) (k : Labels) (t u : Corners)
    (h : t.normal = u.normal) : realizeCorners base k t = realizeCorners base k u := by
  obtain ⟨ha,hb,hc,hd⟩ := (by simpa only [Corners.normal,Prod.mk.injEq] using h :
    (fun j => t.a j - t.a 4) = (fun j => u.a j - u.a 4) ∧
    (fun j => t.b j - t.b 4) = (fun j => u.b j - u.b 4) ∧
    (fun j => t.c j - t.c 4) = (fun j => u.c j - u.c 4) ∧ t.thin = u.thin)
  have same {v w : Labels} (e : (fun j => v j - v 4) = (fun j => w j - w 4)) :
      evalLabel base v = evalLabel base w := by
    rw [← evalLabel_normal base v, e, evalLabel_normal]
  simp [realizeCorners, evalLabel_add, same ha, same hb, same hc, hd]

private theorem expand_point (base : Index) (k a : Labels) :
    point (evalLabel base (triple k + triple a)) = Real.goldenRatio • point (evalLabel base (k+a)) := by
  simp [evalLabel_add,evalLabel_triple,point,mul_add]

private theorem cut_point (base : Index) (k a b : Labels) :
    point (evalLabel base (triple k + goldenCut a b)) = Real.goldenRatio •
      cut (point (evalLabel base (k+a))) (point (evalLabel base (k+b))) := by
  have hr := ratio_mul_golden
  simp only [evalLabel_add, goldenCut, evalLabel_sub, evalLabel_triple,point,cut,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.mul_im,
    add_zero,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Prod.smul_mk, smul_eq_mul,Prod.mk.injEq]
  constructor
  · linear_combination ((evalLabel base a).re - (evalLabel base b).re) * hr
  · linear_combination ((evalLabel base a).im - (evalLabel base b).im) * hr

private theorem realize_expanded (base : Index) (k : Labels) (t : Corners) :
    (expandedChildren t).map (realizeCorners base (triple k)) =
      (children (realizeCorners base k t)).map expandTile := by
  obtain ⟨a,b,c,kind⟩ := t
  cases kind <;> simp [expandedChildren, realizeCorners, children, expandTile, expand_point, cut_point]

/-- The fine-grid certificate produces exactly the ordered Robinson
children after magnification by the golden ratio. -/
theorem realize_faces (base : Index) (k : Labels) (thin upper second : Bool) :
    (faces thin upper second).map (fun f => realizeCorners base (triple k) f.corners) =
    (children (realizeCorners base k ((⟨0,thin,upper,second,0⟩ : Face).corners))).map expandTile := by
  rw [← realize_expanded]
  have h := certificate_corners thin upper second
  let left := (faces thin upper second).map Face.corners
  let right := expandedChildren ((⟨0,thin,upper,second,0⟩ : Face).corners)
  have transport (l r : List Corners) (hn : l.map Corners.normal = r.map Corners.normal) :
      l.map (realizeCorners base (triple k)) = r.map (realizeCorners base (triple k)) := by
    induction l generalizing r with
    | nil => cases r <;> simp_all
    | cons a as ih =>
      cases r with
      | nil => simp at hn
      | cons b bs =>
        simp only [List.map_cons, List.cons.injEq] at hn ⊢
        exact ⟨realize_normal _ _ _ _ hn.1, ih bs hn.2⟩
  apply Eq.trans _ (transport left right (by simpa [left,right,List.map_map,Function.comp_def] using h))
  simp [left,List.map_map,Function.comp_def]

end Gardner.Penrose.Inflation
