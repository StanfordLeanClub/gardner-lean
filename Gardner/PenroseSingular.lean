module
public import Gardner.PenroseInflationRealization
public import Mathlib.Topology.Sequences

/-! Pairwise grid crossings at singular offsets. The same infinitesimal
perturbation of the five offsets resolves all multiple intersections. -/
@[expose] public section
noncomputable section
namespace Gardner.Penrose.Inflation
open Gardner.Robinson Filter Topology

/-- Gap to the upper strip wall, evaluated where the two specified lines meet.
The labels are in cyclic order starting with family `i`. -/
def crossingGap (γ : Index → ℝ) (i : Index) (k : Labels) (thin : Bool) (l : Index) : ℝ :=
  k l - γ (i+l) - interpolate ratio thin (k 0 - γ i)
    (k (step thin) - γ (i+step thin)) l

/-- Derivative of the strip gap when the grid offsets move with velocity η. -/
def gapVelocity (η : Index → ℝ) (i : Index) (thin : Bool) (l : Index) : ℝ :=
  interpolate ratio thin (η i) (η (i+step thin)) l - η (i+l)

private theorem projection_interp (z : ℂ) (i : Index) (thin : Bool) (l : Index) :
    projection z (i+l) =
      interpolate ratio thin (projection z i) (projection z (i+step thin)) l := by
  rw [Frame.projection_eq z i l]
  cases thin
  · rfl
  · change _ = interpolate ratio true _ (projection z (i+2)) l
    rw [Frame.projection_eq z i 2]
    fin_cases l <;> simp [Frame.coordinates,interpolate] <;>
      first | (solve | ring) | linear_combination (projection z (i+1)) * ratio_sq |
        linear_combination -(projection z (i+1)) * ratio_sq

theorem crosses_iff_gaps (γ : Index → ℝ) (i : Index) (k : Labels) (thin upper : Bool) :
    Crosses γ i k thin upper ↔ (∑ l, k l) = height upper ∧
      ∀ l, l ≠ 0 → l ≠ step thin → 0 < crossingGap γ i k thin l ∧ crossingGap γ i k thin l < 1 := by
  let a : ℝ := k 0 - γ i
  let b : ℝ := k (step thin) - γ (i+step thin)
  have gaps (z : ℂ) (h : ∀ l, projection z (i+l) = interpolate ratio thin a b l) (l : Index) :
      stripGap γ i k z l = crossingGap γ i k thin l := by
    unfold stripGap crossingGap
    rw [h]; dsimp [a,b]; ring
  constructor
  · rintro ⟨hk,z,h₀,hs,h⟩
    have pa : projection z i = a := by dsimp [a]; simp [stripGap] at h₀; linarith
    have pb : projection z (i+step thin) = b := by dsimp [b]; unfold stripGap at hs; linarith
    have hp (l : Index) := projection_interp z i thin l
    simp only [pa,pb] at hp
    exact ⟨hk,by simpa only [gaps z hp] using h⟩
  · rintro ⟨hk,h⟩
    obtain ⟨z,hz⟩ := realize_interp i thin a b
    refine ⟨hk,z,?_,?_,by simpa only [gaps z hz] using h⟩
    · rw [stripGap,hz,(interp_wall thin a b).1,add_zero]; dsimp [a]; ring
    · rw [stripGap,hz,(interp_wall thin a b).2]; dsimp [b]; ring

theorem crossingGap_add (γ η : Index → ℝ) (ε : ℝ) (i : Index) (k : Labels) (thin : Bool)
    (l : Index) : crossingGap (fun j => γ j + ε * η j) i k thin l =
      crossingGap γ i k thin l + ε * gapVelocity η i thin l := by
  cases thin <;> fin_cases l <;> simp [crossingGap,gapVelocity,interpolate] <;> ring

/-- Membership of x + εd in the open unit interval for all sufficiently
small positive ε. The signs matter only at the two endpoints. -/
def InsideStrip (x d : ℝ) : Prop :=
  (0 < x ∨ x = 0 ∧ 0 < d) ∧ (x < 1 ∨ x = 1 ∧ d < 0)

def ResolvedCrosses (γ η : Index → ℝ) (i : Index) (k : Labels) (thin upper : Bool) : Prop :=
  (∑ l, k l) = height upper ∧ ∀ l, l ≠ 0 → l ≠ step thin →
    InsideStrip (crossingGap γ i k thin l) (gapVelocity η i thin l)

/-- The resolved dual, with the same height and ordering convention as for
ordinary pentagrids. -/
def ResolvedTriangle (γ η : Index → ℝ) (t : Tile) : Prop :=
  ∃ i k thin upper second, ResolvedCrosses γ η i k thin upper ∧ t = crossingTile i k thin upper second

private theorem regular_gap_ne {γ : Index → ℝ} (reg : Regular γ) (i : Index) (k : Labels)
    (thin : Bool) {l : Index} (h₀ : l ≠ 0) (hs : l ≠ step thin) (m : ℤ) :
    crossingGap γ i k thin l ≠ m := by
  let s := step thin
  obtain ⟨z,hz⟩ := realize_interp i thin (k 0 - γ i) (k s - γ (i+s))
  have on {j : Index} {n : ℤ} (h : projection z j + γ j = n) : OnLine γ z j := by
    simp [OnLine,address,h]
  have first := hz 0
  rw [add_zero,(interp_wall ..).1] at first
  have second := hz s
  rw [(interp_wall thin ..).2] at second
  intro equal
  unfold crossingGap at equal
  rw [← hz l] at equal
  have sne : s ≠ 0 := by cases thin <;> decide
  apply reg z i (i+s) (i+l) (by simpa using sne) (by simpa using hs.symm)
    (by simpa using h₀)
  exact ⟨on (n := k 0) (by linarith),on (n := k s) (by linarith),
    on (n := k l - m) (by push_cast; linarith)⟩

theorem resolvedCrosses_regular {γ : Index → ℝ} (reg : Regular γ) (η : Index → ℝ)
    (i : Index) (k : Labels) (thin upper : Bool) :
    ResolvedCrosses γ η i k thin upper ↔ Crosses γ i k thin upper := by
  rw [crosses_iff_gaps]
  apply and_congr_right
  intro _
  refine forall_congr' fun l => imp_congr_right fun h₀ => imp_congr_right fun hs => ?_
  have n₀ := regular_gap_ne reg i k thin h₀ hs 0
  have n₁ := regular_gap_ne reg i k thin h₀ hs 1
  norm_num at n₀ n₁
  simp [InsideStrip,n₀,n₁]

theorem resolvedTriangle_regular {γ : Index → ℝ} (reg : Regular γ) (bal : ∑ i, γ i = 0)
    (η : Index → ℝ) (t : Tile) : ResolvedTriangle γ η t ↔ Bridge.InTriangulation reg t := by
  simp only [ResolvedTriangle,mem_iff_crossing reg bal,resolvedCrosses_regular reg]

private theorem eventually_positive {α : Type*} {F : Filter α} {f : α → ℝ} {x d : ℝ}
    (hf : Tendsto f F (𝓝 x)) (side : ∀ᶠ n in F, x < f n ↔ 0 < d) :
    ∀ᶠ n in F, 0 < f n ↔ 0 < x ∨ x = 0 ∧ 0 < d := by
  rcases lt_trichotomy x 0 with neg | rfl | pos
  · filter_upwards [hf.eventually_lt_const neg] with n hn
    simp [not_lt_of_gt hn,not_lt_of_gt neg,neg.ne]
  · simpa using side
  · filter_upwards [hf.eventually_const_lt pos] with n hn
    simp [hn,pos]

private theorem eventually_inside {α : Type*} {F : Filter α} {f : α → ℝ} {x d : ℝ}
    (hf : Tendsto f F (𝓝 x)) (lo : ∀ᶠ n in F, x < f n ↔ 0 < d)
    (hi : ∀ᶠ n in F, f n < x ↔ d < 0) :
    ∀ᶠ n in F, (0 < f n ∧ f n < 1) ↔ InsideStrip x d := by
  have hu := eventually_positive (tendsto_const_nhds.sub hf (a := (1:ℝ))) (d := -d)
    (by simpa only [Pi.sub_apply,sub_lt_sub_iff_left,neg_pos] using hi)
  filter_upwards [eventually_positive hf lo,hu] with n hn hm
  simpa only [InsideStrip,Pi.sub_apply,sub_pos,sub_eq_zero,eq_comm (a := (1:ℝ)),neg_pos]
    using and_congr hn hm

private theorem eventually_crosses_iff {α : Type*} {F : Filter α} {δ : α → Index → ℝ}
    {γ η : Index → ℝ} (conv : Tendsto δ F (𝓝 γ)) (i : Index) (k : Labels) (thin upper : Bool)
    (sides : ∀ l, ∀ᶠ n in F,
      (0 < gapVelocity (δ n - γ) i thin l ↔ 0 < gapVelocity η i thin l) ∧
      (gapVelocity (δ n - γ) i thin l < 0 ↔ gapVelocity η i thin l < 0)) :
    ∀ᶠ n in F, Crosses (δ n) i k thin upper ↔ ResolvedCrosses γ η i k thin upper := by
  have h (l : Index) : ∀ᶠ n in F,
      (0 < crossingGap (δ n) i k thin l ∧ crossingGap (δ n) i k thin l < 1) ↔
      InsideStrip (crossingGap γ i k thin l) (gapVelocity η i thin l) := by
    have cont : Continuous (fun θ : Index → ℝ => crossingGap θ i k thin l) := by
      cases thin <;> fin_cases l <;> simp [crossingGap,interpolate] <;> fun_prop
    have eqn (n : α) := crossingGap_add γ (δ n - γ) 1 i k thin l
    simp only [one_mul,Pi.sub_apply,add_sub_cancel] at eqn
    apply eventually_inside (cont.continuousAt.tendsto.comp conv)
    · filter_upwards [sides l] with n hn
      simpa only [Function.comp_apply,eqn,lt_add_iff_pos_right] using hn.1
    · filter_upwards [sides l] with n hn
      simp only [Function.comp_apply,eqn]
      exact Iff.trans (by constructor <;> intro h <;> linarith) hn.2
  filter_upwards [eventually_all.mpr h] with n hn
  simp only [crosses_iff_gaps,ResolvedCrosses,hn]

/-- Along a ray, each candidate rhomb is eventually present exactly when
the infinitesimal strip test accepts it. This is pointwise in the label:
the permitted perturbation size can shrink as one looks farther away. -/
theorem crosses_along_ray (γ η : Index → ℝ) (i : Index) (k : Labels) (thin upper : Bool) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Crosses (fun j => γ j + ε * η j) i k thin upper ↔ ResolvedCrosses γ η i k thin upper := by
  have limit : Tendsto (fun ε : ℝ => fun j => γ j + ε * η j) (𝓝[>] 0) (𝓝 γ) := by
    apply tendsto_pi_nhds.mpr
    intro j
    have he : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds.add (he.mul (tendsto_const_nhds (x := η j))) (a := γ j))
  apply eventually_crosses_iff limit
  intro l
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have scale : gapVelocity ((fun j => γ j + ε * η j) - γ) i thin l =
      ε * gapVelocity η i thin l := by
    cases thin <;> fin_cases l <;> simp [gapVelocity,interpolate] <;> ring
  simp [scale,hε,mul_neg_iff,hε.not_gt]

private def velocitySigns (η : Index → ℝ) (i : Index) (thin : Bool) (l : Index) : Bool × Bool :=
  (decide (0 < gapVelocity η i thin l), decide (gapVelocity η i thin l < 0))

/-- A convergent sequence of offsets has a subsequence on which every
crossing settles. One balanced direction resolves all ties if the input
offsets and the limit are balanced. The direction is a difference between
one offset in the subsequence and its limit. -/
theorem subsequence_resolves {δ : ℕ → Index → ℝ} {γ : Index → ℝ}
    (conv : Tendsto δ atTop (𝓝 γ)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i k thin upper, ∀ᶠ n in atTop,
      Crosses (δ (φ n)) i k thin upper ↔ ResolvedCrosses γ (δ (φ 0) - γ) i k thin upper := by
  classical
  let sign n := velocitySigns (δ n - γ)
  have occurs : ∃ᶠ n : ℕ in atTop, ∃ s, sign n = s := Frequently.of_forall (fun n => ⟨_,rfl⟩)
  obtain ⟨s,hs⟩ := frequently_exists.mp occurs
  obtain ⟨φ,mono,hφ⟩ := extraction_of_frequently_atTop hs
  refine ⟨φ,mono,fun i k thin upper => eventually_crosses_iff
    (conv.comp mono.tendsto_atTop) i k thin upper (fun l => Eventually.of_forall fun n => ?_)⟩
  have eqn := congrArg (fun f => f i thin l) ((hφ n).trans (hφ 0).symm)
  simpa [sign,velocitySigns,Prod.mk.injEq] using eqn

/-- Compactness in a bounded, closed set of offsets. Pointwise convergence
of crossing membership determines an actual resolved pentagrid. -/
theorem limit_is_resolved {K : Set (Index → ℝ)} (compact : IsCompact K)
    {δ : ℕ → Index → ℝ} (bounded : ∀ n, δ n ∈ K)
    {P : Index → Labels → Bool → Bool → Prop}
    (limit : ∀ i k thin upper, ∀ᶠ n in atTop, Crosses (δ n) i k thin upper ↔ P i k thin upper) :
    ∃ γ ∈ K, ∃ θ ∈ K, ∀ i k thin upper, P i k thin upper ↔ ResolvedCrosses γ (θ - γ) i k thin upper := by
  obtain ⟨γ,hγ,σ,ms,hσ⟩ := compact.tendsto_subseq bounded
  obtain ⟨φ,mp,hφ⟩ := subsequence_resolves hσ
  refine ⟨γ,hγ,δ (σ (φ 0)),bounded _,fun i k thin upper => ?_⟩
  have known := (ms.comp mp).tendsto_atTop.eventually (limit i k thin upper)
  obtain ⟨n,actual,resolved⟩ := (known.and (hφ i k thin upper)).exists
  exact actual.symm.trans resolved

end Gardner.Penrose.Inflation
