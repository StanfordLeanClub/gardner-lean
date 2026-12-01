module

public import Gardner.PenroseSubdivision
import Mathlib.Tactic.FieldSimp

/-!
# A Robinson triangle tiling of the whole plane

Begin with a thick triangle and follow child indices 2, 1, 2, 1. The final
triangle has the original hand and orientation, and is a homothetic copy of
its ancestor about a strictly interior point. Taking successive ancestors and
subdividing to the same scale therefore gives compatible patches that exhaust
the plane. The union retains a common supertile for every finite patch.
-/

@[expose] public section

namespace Gardner.Robinson.Plane

noncomputable section

def width : ℝ := (1 + 2 * ratio) * (1 + ratio) / Real.sqrt (4 - (1 + ratio)^2)

private theorem denom_pos : 0 < 4 - (1 + ratio)^2 := by
  nlinarith [ratio_sq, ratio_lt_one]

private theorem width_pos : 0 < width := by
  have := ratio_pos
  unfold width
  positivity [denom_pos]

private theorem width_eq : 4 * width^2 = (1+ratio)^2 * (width^2 + (1+2*ratio)^2) := by
  have h := Real.sq_sqrt denom_pos.le
  have hp := Real.sqrt_pos.mpr denom_pos
  unfold width
  field_simp
  rw [h]
  ring

/-- The common fixed point of the four cuts is the origin. -/
def thickAt (scale : ℝ) : Tile :=
  ⟨⟨(0, 2*ratio*scale), (-width*scale, -scale), (width*scale, -scale)⟩, .thick⟩

/-- Common squared equal-side length of all tiles at level zero. -/
def unitSq := width^2 + (1+2*ratio)^2

private theorem shape_thickAt (s : ℝ) (hs : 0 < s) : HasShape (thickAt s) (s^2 * unitSq) := by
  have : 0 < unitSq := by unfold unitSq; positivity [width_pos]
  refine ⟨mul_pos (sq_pos_of_pos hs) this, ?_, ?_, ?_⟩
  · simp only [thickAt, distanceSq, unitSq]; ring
  · simp only [thickAt, distanceSq, unitSq]; ring
  · simp only [thickAt, distanceSq, unitSq]
    calc
      _ = (4*width^2)*s^2 := by ring
      _ = _ := by rw [width_eq]; ring

def growth : ℝ := (ratio^4)⁻¹

private theorem growth_gt : 1 < growth := by
  apply (one_lt_inv₀ (pow_pos ratio_pos _)).mpr
  exact pow_lt_one₀ ratio_pos.le ratio_lt_one (by decide)

def supertile (n : Nat) : Tile := thickAt (growth ^ n)

private def smallThin (t : Tile) : Tile :=
  ⟨⟨cut t.b t.c, cut t.b t.a, t.a⟩, .thin⟩

private def branch (t : Tile) : Tile :=
  let u := smallThin t
  ⟨⟨cut u.a u.b, u.c, u.a⟩, .thick⟩

private theorem smallThin_mem (t : Tile) (h : t.kind = .thick) : smallThin t ∈ children t := by
  simp [smallThin, children, h]

private theorem branch_mem (t : Tile) : branch t ∈ children (smallThin t) := by
  simp [branch, smallThin, children]

private theorem four_cuts (s : ℝ) :
    branch (branch (thickAt s)) = thickAt (ratio^4*s) := by
  have r₂ := ratio_sq
  have r₃ : ratio^3 = 2*ratio - 1 := by rw [pow_succ, r₂]; nlinarith [r₂]
  have r₄ : ratio^4 = 2-3*ratio := by rw [pow_succ, r₃]; nlinarith [r₂]
  have r₅ : ratio^5 = 5*ratio-3 := by rw [pow_succ, r₄]; nlinarith [r₂]
  simp only [thickAt, branch, smallThin, cut, Tile.mk.injEq, Triangle.mk.injEq,
    Prod.mk.injEq, and_true]
  repeat' constructor
  all_goals (ring_nf; simp only [r₅, r₄, r₃, r₂]; ring)

private theorem next_child {t u : Tile} {patch : List Tile} {n : Nat}
    (ht : t ∈ iterations patch n) (hu : u ∈ children t) : u ∈ iterations patch (n+1) :=
  List.mem_flatMap.mpr ⟨_, ht, hu⟩

theorem supertile_child (n : Nat) : supertile n ∈ iterations [supertile (n+1)] 4 := by
  let t := supertile (n+1)
  have start : t ∈ iterations [t] 0 := by simp [iterations]
  have last := next_child (next_child (next_child (next_child start (smallThin_mem t rfl))
    (branch_mem t)) (smallThin_mem (branch t) rfl)) (branch_mem (branch t))
  have scale : ratio^4 * growth^(n+1) = growth^n := by
    rw [pow_succ growth n, mul_left_comm, show ratio^4 * growth = 1 by
      exact mul_inv_cancel₀ (pow_ne_zero _ ratio_pos.ne')]; simp
  simpa only [t, supertile, four_cuts, scale] using last

private theorem iterations_add (p : List Tile) (m n : Nat) :
    iterations p (m+n) = iterations (iterations p m) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iterations, ih]

private theorem iterations_mono {p q : List Tile} (hpq : p ⊆ q) (n : Nat) :
    iterations p n ⊆ iterations q n := by
  induction n with
  | zero => exact hpq
  | succ n ih =>
    intro t ht
    obtain ⟨u, hu, ht⟩ := List.mem_flatMap.mp ht
    exact List.mem_flatMap.mpr ⟨u, ih hu, ht⟩

/-- Stage `n` of the level-`k` tiling has the edge lengths of `supertile k`. -/
def stage (k n : Nat) : List Tile := iterations [supertile (k+n)] (4*n)

def patch (n : Nat) : List Tile := iterations [supertile n] (4*n)

theorem patch_nested (n : Nat) : patch n ⊆ patch (n+1) := by
  unfold patch
  rw [show 4*(n+1) = 4 + 4*n by omega, iterations_add]
  apply iterations_mono
  simpa using supertile_child n

private theorem stage_nested (k n : Nat) : stage k n ⊆ stage k (n+1) := by
  unfold stage
  rw [show 4*(n+1) = 4 + 4*n by omega, iterations_add]
  apply iterations_mono
  simpa [Nat.add_assoc] using supertile_child (k+n)

private theorem stage_mono (k : Nat) {n m : Nat} (h : n ≤ m) : stage k n ⊆ stage k m := by
  induction h with
  | refl => exact List.Subset.refl _
  | step _ ih => exact List.Subset.trans ih (stage_nested _ _)

theorem supertiles_exhaust (p : Point) : ∃ n, Inside (supertile n).toTriangle p := by
  obtain ⟨x,y⟩ := p
  have wr := width_pos
  have rr := ratio_pos
  have a : 0 < 1 + 2*ratio := by linarith
  have c : 0 < 2*ratio*width := by positivity
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt
    (max (-y) ((width*|y| + (1+2*ratio)*|x|) / (2*ratio*width))) growth_gt
  let L := growth^n
  have lp : 0 < L := pow_pos (by linarith [growth_gt]) _
  have hy : -y < L := lt_of_le_of_lt (le_max_left ..) hn
  have hx := (div_lt_iff₀ c).mp (lt_of_le_of_lt (le_max_right ..) hn)
  have yb := mul_le_mul_of_nonneg_left (le_abs_self y) wr.le
  have xb := mul_le_mul_of_nonneg_left (le_abs_self x) a.le
  have xn := mul_le_mul_of_nonneg_left (neg_le_abs x) a.le
  have left : 0 < L * (2*ratio*width*L - width*y + (1+2*ratio)*x) := by
    apply mul_pos lp
    dsimp [L] at *
    linarith
  have right : 0 < L * (2*ratio*width*L - width*y - (1+2*ratio)*x) := by
    apply mul_pos lp
    dsimp [L] at *
    linarith
  have bottom := mul_pos (mul_pos (by positivity : 0 < 2*width) lp) (by linarith : 0 < y+L)
  refine ⟨n, Or.inl ?_⟩
  change 0 < _ ∧ 0 < _ ∧ 0 < _
  simp only [supertile, thickAt, side]
  dsimp [L] at left right bottom
  constructor
  · linarith only [left]
  constructor
  · linarith only [bottom]
  · linarith only [right]

/-- The infinite set of tiles is the increasing union of the finite patches. -/
def InTiling (t : Tile) : Prop := ∃ n, t ∈ patch n

/-- A finite collection of tiles occurs together in one Robinson supertile. -/
theorem common_supertile (tiles : List Tile) (h : ∀ t ∈ tiles, InTiling t) :
    ∃ n, tiles ⊆ patch n := by
  have mono {m n : Nat} (hm : m ≤ n) : patch m ⊆ patch n := by
    simpa [stage, patch] using stage_mono 0 hm
  induction tiles with
  | nil => exact ⟨0, by simp⟩
  | cons t ts ih =>
    obtain ⟨m, head⟩ := h t (by simp)
    obtain ⟨n, tail⟩ := ih (fun u hu => h u (by simp [hu]))
    refine ⟨max m n, ?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | ht
    · exact mono (Nat.le_max_left ..) head
    · exact mono (Nat.le_max_right ..) (tail ht)

theorem plane_covered (x : Point) : ∃ t, InTiling t ∧ Contains t.toTriangle x := by
  obtain ⟨n, hn⟩ := supertiles_exhaust x
  have closed : Contains (supertile n).toTriangle x := by
    rcases hn with ⟨a,b,c⟩ | ⟨a,b,c⟩
    · exact Or.inl ⟨a.le, b.le, c.le⟩
    · exact Or.inr ⟨a.le, b.le, c.le⟩
  obtain ⟨t, ht, hx⟩ := (iterations_cover [supertile n] (4*n) x).mpr
    ⟨_, List.mem_singleton_self _, closed⟩
  exact ⟨t, ⟨n, ht⟩, hx⟩

/-- Every finite patch misses a tile, witnessed by a point beyond its
containing supertile's base. -/
theorem another_tile (tiles : List Tile) (h : ∀ t ∈ tiles, InTiling t) :
    ∃ u, InTiling u ∧ u ∉ tiles := by
  obtain ⟨n, sub⟩ := common_supertile tiles h
  let L := growth^n
  let x : Point := (0, -L-1)
  have lp : 0 < L := pow_pos (lt_trans zero_lt_one growth_gt) _
  have w := width_pos
  have r := ratio_pos
  have outside : ¬ Contains (supertile n).toTriangle x := by
    rintro (⟨_, base, _⟩ | ⟨left, _, _⟩)
    · change 0 ≤ 1 * ((width*L - -width*L) * ((-L-1) - -L) -
        (-L - -L)*(0 - -width*L)) at base
      nlinarith only [base, mul_pos w lp]
    · change 0 ≤ (-1 : ℝ) * ((-width*L - 0) * ((-L-1) - 2*ratio*L) -
        (-L-2*ratio*L) * (0-0)) at left
      nlinarith only [left, mul_pos w lp, mul_pos w (sq_pos_of_pos lp),
        mul_pos (mul_pos w r) (sq_pos_of_pos lp)]
  obtain ⟨u, hu, covers⟩ := plane_covered x
  refine ⟨u, hu, fun mem => outside ?_⟩
  simpa using (iterations_cover [supertile n] (4*n) x).mp ⟨u, sub mem, covers⟩

/-- An increasing union of finite subdivision patches at the indicated scale. -/
def AtLevel (k : Nat) (t : Tile) : Prop := ∃ n, t ∈ stage k n

private theorem mem_iterations (p : List Tile) (n : Nat) (u : Tile) :
    u ∈ iterations p n ↔ ∃ t ∈ p, u ∈ iterations [t] n := by
  induction n generalizing u with
  | zero => simp [iterations]
  | succ n ih =>
    constructor
    · intro h
      obtain ⟨a, ha, hu⟩ := List.mem_flatMap.mp h
      obtain ⟨t, ht, ha⟩ := (ih a).mp ha
      exact ⟨t, ht, next_child ha hu⟩
    · rintro ⟨t, ht, hu⟩
      obtain ⟨a, ha, hu⟩ := List.mem_flatMap.mp hu
      exact next_child ((ih a).mpr ⟨t, ht, ha⟩) hu

/-- A level consists exactly of the fourfold Robinson subdivisions of the
tiles one level above it. -/
theorem hierarchy_refinement (k : Nat) (t : Tile) :
    AtLevel k t ↔ ∃ parent, AtLevel (k+1) parent ∧ t ∈ iterations [parent] 4 := by
  have bridge (n : Nat) : stage k (n+1) = iterations (stage (k+1) n) 4 := by
    simp only [stage, show k+(n+1) = k+1+n by omega,
      show 4*(n+1) = 4*n+4 by omega, iterations_add]
  constructor
  · rintro ⟨n, hn⟩
    have hs := stage_nested k n hn
    rw [bridge, mem_iterations] at hs
    obtain ⟨parent, hp, ht⟩ := hs
    exact ⟨parent, ⟨n, hp⟩, ht⟩
  · rintro ⟨parent, ⟨n, hp⟩, ht⟩
    exact ⟨n+1, (bridge n).symm ▸ (mem_iterations ..).mpr ⟨parent, hp, ht⟩⟩

theorem level_covers (k : Nat) (x : Point) : ∃ t, AtLevel k t ∧ Contains t.toTriangle x := by
  induction k with
  | zero => simpa [InTiling, AtLevel, stage, patch] using plane_covered x
  | succ k ih =>
    obtain ⟨u, hu, hx⟩ := ih
    obtain ⟨p, hp, hu⟩ := (hierarchy_refinement k u).mp hu
    refine ⟨p, hp, ?_⟩
    simpa using (iterations_cover [p] 4 x).mp ⟨_, hu, hx⟩

theorem level_disjoint {level : Nat} {s t : Tile}
    (hs : AtLevel level s) (ht : AtLevel level t) (hne : s ≠ t) :
    Separate s t := by
  obtain ⟨n, hn⟩ := hs
  obtain ⟨m, hm⟩ := ht
  let k := max n m
  have h₁ : s ∈ stage level k := stage_mono _ (Nat.le_max_left ..) hn
  have h₂ : t ∈ stage level k := stage_mono _ (Nat.le_max_right ..) hm
  have pair : (stage level k).Pairwise Separate := iterations_separate (by simp) _
  have symm : ∀ {a b : Tile}, Separate a b → Separate b a := fun sep x h => sep x h.symm
  generalize stage level k = tiles at pair h₁ h₂
  induction tiles with
  | nil => simp at h₁
  | cons a tail ih =>
    obtain ⟨head, tailwise⟩ := List.pairwise_cons.mp pair
    rcases List.mem_cons.mp h₁ with rfl | hs <;> rcases List.mem_cons.mp h₂ with rfl | ht
    · exact (hne rfl).elim
    · exact head _ ht
    · exact symm (head _ hs)
    · exact ih tailwise hs ht

theorem interiors_disjoint {s t : Tile} (hs : InTiling s) (ht : InTiling t) (hne : s ≠ t) :
    Separate s t := by
  apply level_disjoint (level := 0) _ _ hne
  · simpa [AtLevel, InTiling, stage, patch] using hs
  · simpa [AtLevel, InTiling, stage, patch] using ht

theorem tile_shape {t : Tile} (ht : InTiling t) : HasShape t unitSq := by
  obtain ⟨n, hn⟩ := ht
  have start := shape_thickAt (growth^n) (pow_pos (by linarith [growth_gt]) _)
  have shapes := iterations_shape [supertile n] _ (by simpa [supertile] using start) (4*n)
  have eqn : (ratio^2)^(4*n) * ((growth^n)^2 * unitSq) = unitSq := by
    unfold growth
    rw [pow_mul, show ((ratio^4)⁻¹^n)^2 = (((ratio^4)⁻¹)^2)^n by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm], ← mul_assoc, ← mul_pow]
    have cancel : (ratio^2)^4 * ((ratio^4)⁻¹)^2 = 1 := by field_simp [ne_of_gt ratio_pos]
    rw [cancel, one_pow, one_mul]
  exact eqn ▸ shapes t hn

private theorem origin_inside (n : Nat) : Inside (supertile n).toTriangle (0,0) := by
  have hg : 0 < growth^n := pow_pos (lt_trans zero_lt_one growth_gt) _
  have hw := width_pos
  have hr := ratio_pos
  left
  simp only [supertile, thickAt, openOn, side]
  constructor
  · nlinarith only [mul_pos (mul_pos hw hr) (sq_pos_of_pos hg)]
  constructor
  · nlinarith only [mul_pos hw (sq_pos_of_pos hg)]
  · nlinarith only [mul_pos (mul_pos hw hr) (sq_pos_of_pos hg)]

def shifted (t : Tile) (v : Point) : Tile :=
  ⟨⟨t.a+v, t.b+v, t.c+v⟩, t.kind⟩

private theorem shift_inside {t : Tile} {x : Point} (hx : Inside t.toTriangle x) (v : Point) :
    Inside (shifted t v).toTriangle (x+v) := by
  have move (s : ℝ) (a b : Point) : side s (a+v) (b+v) (x+v) = side s a b x := by
    simp [side]
  simpa only [shifted, Inside, openOn, move] using hx

/-- A period of the hierarchy translates every level-`k` supertile to
another supertile at the same level. -/
def HierarchyPeriod (v : Point) : Prop :=
  ∀ k t, AtLevel k t → AtLevel k (shifted t v)

/-- No nonzero vector translates this entire hierarchy into itself. -/
theorem hierarchy_aperiodic {v : Point} (hv : HierarchyPeriod v) : v = 0 := by
  obtain ⟨n, inside⟩ := supertiles_exhaust v
  have atLevel : AtLevel n (supertile n) := ⟨0, by simp [stage, iterations]⟩
  have translated := hv n _ atLevel
  have overlap : Inside (shifted (supertile n) v).toTriangle v := by
    have h := shift_inside (origin_inside n) v
    change Inside _ ((0 : Point) + v) at h
    simpa using h
  have same : supertile n = shifted (supertile n) v := by
    by_contra ne
    exact level_disjoint atLevel translated ne v ⟨inside, overlap⟩
  have point := congrArg (fun t : Tile => t.a) same
  change (supertile n).a = (supertile n).a + v at point
  exact add_left_cancel (by simpa only [add_zero] using point.symm :
    (supertile n).a + v = (supertile n).a + 0)

end
end Gardner.Robinson.Plane
