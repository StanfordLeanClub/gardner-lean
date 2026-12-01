module
public import Gardner.PenroseCongruence
public import Gardner.PenroseParameterDensity
public import Mathlib.Analysis.Real.Cardinality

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

open Cardinal

/-- The discrepancy covers the real line when we range over congruence
classes and the countably many frame and label choices for each class. -/
private theorem continuum_le_parameterSpace : 𝔠 ≤ #ParameterSpace := by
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
  have cover := mk_le_of_surjective onto
  rw [mk_real, ← mul_def] at cover
  by_contra! smaller
  exact (not_lt_of_ge cover) (mul_lt_of_lt aleph0_le_continuum smaller
    (mk_le_aleph0.trans_lt aleph0_lt_continuum))

/-- There are exactly continuum many whole-plane arrow-matched P3 tilings
up to Euclidean congruence, including reflections. -/
theorem cardinal_P3_tilings : #TilingSpace = 𝔠 := by
  rw [← parameterSpaceEquiv.cardinal_eq]
  refine le_antisymm (mk_quotient_le.trans ?_) continuum_le_parameterSpace
  let coordinates (p : GridParameter) := (p.offset, p.endpoint)
  have inj : Function.Injective coordinates := by
    rintro ⟨γ,θ,hγ,hθ,rθ⟩ ⟨δ,τ,hδ,hτ,rτ⟩ h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rfl
  apply (mk_le_of_injective inj).trans
  have five : #(Index → ℝ) = 𝔠 := by
    rw [← power_def, mk_real, mk_fin, power_natCast]
    exact power_nat_eq aleph0_le_continuum (by decide)
  change #((Index → ℝ) × (Index → ℝ)) ≤ 𝔠
  rw [← mul_def, five, continuum_mul_self]

theorem uncountably_many_P3_tilings : Uncountable TilingSpace := by
  rw [← aleph0_lt_mk_iff, cardinal_P3_tilings]
  exact aleph0_lt_continuum

end Gardner.Penrose.Inflation
