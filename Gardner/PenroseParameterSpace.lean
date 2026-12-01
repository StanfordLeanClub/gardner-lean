module
public import Gardner.PenroseCongruence
public import Gardner.PenroseParameterDensity
import Mathlib.Analysis.Real.Cardinality

/-! The space of marked P3 tilings modulo Euclidean congruence. -/
@[expose] public section
noncomputable section
namespace Gardner.Penrose.Inflation
open Gardner.Robinson Bridge Set

private theorem translation_identity (S : Set Tile) : (translation 0).onTiles S = S := by
  have e (t : Tile) : mapTriangle (translation 0).map t = t := by
    rw [translation_tile]; change Plane.shifted t 0 = t
    cases t with | mk tri kind => cases tri; simp [Plane.shifted]
  simp [Similarity.onTiles,e]

theorem congruent_refl (T : Set Matching.Tile) : Congruent T T :=
  ⟨translation 0,by simp [translation],translation_identity _⟩

theorem Congruent.symm {T U : Set Matching.Tile} (h : Congruent T U) : Congruent U T := by
  obtain ⟨g,n,e⟩ := h
  refine ⟨g.inverse,?_,by rw [← e,Similarity.onTiles_inverse]⟩
  cases m : g.mirror <;> simp [Similarity.inverse,reflect,m,n]

theorem Congruent.trans {T U V : Set Matching.Tile} (a : Congruent T U) (b : Congruent U V) :
    Congruent T V := by
  obtain ⟨g,n,e⟩ := a
  obtain ⟨h,m,d⟩ := b
  refine ⟨h.compose g,?_,by rw [Similarity.onTiles_compose,e,d]⟩
  cases s : h.mirror <;> simp [Similarity.compose,reflect,s,m,n]

def parameterSetoid : Setoid GridParameter where
  r := EquivalentParameters
  iseqv := ⟨fun _ => (congruent_iff_parameters ..).mp (congruent_refl _),
    fun {_ _} e => (congruent_iff_parameters ..).mp ((congruent_iff_parameters ..).mpr e).symm,
    fun {_ _ _} h e => (congruent_iff_parameters ..).mp (((congruent_iff_parameters ..).mpr h).trans
      ((congruent_iff_parameters ..).mpr e))⟩

abbrev P3Tiling := {T : Set Matching.Tile // Matching.IsTiling T}
def tilingSetoid : Setoid P3Tiling where
  r T U := Congruent T.val U.val
  iseqv := ⟨fun _ => congruent_refl _,fun h => h.symm,fun h e => h.trans e⟩

abbrev ParameterSpace := Quotient parameterSetoid
abbrev TilingSpace := Quotient tilingSetoid

def GridParameter.tiling (p : GridParameter) : P3Tiling :=
  ⟨p.rhombs,resolvedRhombs_valid p.balanced p.endpoint_balanced p.regular⟩

/-- The parameter quotient is in bijection with the actual arrow-matched
tilings of the plane modulo all rigid motions, including reflections. -/
def parameterSpaceEquiv : ParameterSpace ≃ TilingSpace := by
  let F := Quotient.map GridParameter.tiling (sa := parameterSetoid) (sb := tilingSetoid)
    (fun {a b} h => (congruent_iff_parameters a b).mpr h)
  apply Equiv.ofBijective F
  constructor
  · intro a b
    induction a using Quotient.inductionOn with | _ p =>
      induction b using Quotient.inductionOn with | _ q =>
        exact fun h => Quotient.sound ((congruent_iff_parameters p q).mp (Quotient.exact h))
  · intro t
    induction t using Quotient.inductionOn with | _ T =>
      obtain ⟨u,z,un,γ,θ,hγ,hθ,reg,e⟩ := Matching.de_bruijn_converse T.property
      let p : GridParameter := ⟨γ,θ,hγ,hθ,reg⟩
      refine ⟨Quotient.mk _ p,Quotient.sound (Congruent.symm ?_)⟩
      change Congruent T.val p.rhombs
      refine ⟨⟨false,u,by intro h; simp [h] at un,z⟩,un,?_⟩
      rw [← place_halves T.val u z un]; exact congrArg halves e

private def realFamily (x : ℝ) : GridParameter where
  offset := ![0,0,x,-x,0]
  endpoint := regularOffset
  balanced := by simp [Fin.sum_univ_succ]
  endpoint_balanced := regularOffset_sum
  regular := regularOffset_no_triple

/-- A real discrepancy ranges over the whole real line. Each congruence class
admits only countably many such values, even after changing the grid origin. -/
theorem uncountably_many_P3_tilings : Uncountable TilingSpace := by
  apply (uncountable_iff_not_countable _).mpr
  intro count
  let : Countable TilingSpace := count
  let : Countable ParameterSpace := parameterSpaceEquiv.injective.countable
  let D (w : ParameterSpace × AxisFrame × Labels) :=
    discrepancy (fun j => (w.2.1.parameter w.1.out).offset j + (w.2.2 j : ℝ)) 1
  have onto : Function.Surjective D := by
    intro x
    let a : ParameterSpace := Quotient.mk _ (realFamily x)
    obtain ⟨f,m,hm,⟨z,hz⟩,_⟩ := (show EquivalentParameters a.out (realFamily x) from Quotient.exact (Quotient.out_eq a))
    refine ⟨(a,f,m),?_⟩
    have h : discrepancy (realFamily x).offset 1 = D (a,f,m) := by
      dsimp only [D,discrepancy]
      simp only [hz,GridParameter.shift]
      linear_combination Frame.proj_step z 1
    simpa [realFamily,discrepancy] using h.symm
  exact (not_countable (α := ℝ)) onto.countable

end Gardner.Penrose.Inflation
