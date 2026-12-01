module

public import Gardner.PenroseTriangle

/-!
# Robinson triangles

The first vertex is the apex. The ordering of the two base vertices
records the hand of the tile. The formulas follow Jeff Preshing's
ordered substitution in [Penrose Tiling Explained](https://preshing.com/20110831/penrose-tiling-explained/).
-/
@[expose] public section

namespace Gardner.Robinson

noncomputable section

inductive Kind | thin | thick deriving DecidableEq

structure Tile extends Triangle where
  kind : Kind

def children (t : Tile) : List Tile :=
  let a := t.a
  let b := t.b
  let c := t.c
  match t.kind with
  | .thin =>
    let p := cut a b
    [⟨⟨c,p,b⟩,.thin⟩, ⟨⟨p,c,a⟩,.thick⟩]
  | .thick =>
    let q := cut b a
    let r := cut b c
    [⟨⟨r,c,a⟩,.thick⟩, ⟨⟨q,r,b⟩,.thick⟩, ⟨⟨r,q,a⟩,.thin⟩]

/-- Every point of the parent lies in at least one child and conversely. -/
theorem children_cover (t : Tile) (x : Point) :
    Contains t.toTriangle x ↔ ∃ u ∈ children t, Contains u.toTriangle x := by
  obtain ⟨⟨a,b,c⟩,k⟩ := t
  cases k with
  | thin => simpa [children] using split_cover a b c x
  | thick =>
    simp [children]
    have outer := split_cover b c a x
    have inner := split_cover b a (cut b c) x
    rw [← contains_cycle a b c x] at outer
    rw [contains_cycle a (cut b c) c x, contains_reverse (cut b c) a b x] at outer
    rw [outer, inner]
    exact or_congr Iff.rfl or_comm

theorem children_inside (t u : Tile) (hu : u ∈ children t) (x : Point)
    (hx : Inside u.toTriangle x) : Inside t.toTriangle x := by
  obtain ⟨⟨a,b,c⟩,k⟩ := t
  cases k with
  | thin =>
    simp only [children, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl|rfl
    · exact split_inside a b c x (Or.inl hx)
    · exact split_inside a b c x (Or.inr hx)
  | thick =>
    apply (inside_cycle a b c x).mpr
    apply split_inside b c a x
    simp only [children, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl|rfl|rfl
    · exact Or.inl ((inside_cycle a (cut b c) c x).mpr hx)
    · exact Or.inr ((inside_reverse (cut b c) a b x).mpr
        (split_inside b a (cut b c) x (Or.inr hx)))
    · exact Or.inr ((inside_reverse (cut b c) a b x).mpr
        (split_inside b a (cut b c) x (Or.inl hx)))

def Separate (t u : Tile) := ∀ x, ¬ (Inside t.toTriangle x ∧ Inside u.toTriangle x)

/-- The interiors of distinct child occurrences are disjoint. -/
theorem children_separate (t : Tile) : (children t).Pairwise Separate := by
  obtain ⟨⟨a,b,c⟩,k⟩ := t
  cases k with
  | thin => simpa [children, Separate] using split_disjoint a b c
  | thick =>
    simp [children]
    have outer := split_disjoint b c a
    have inner := split_disjoint b a (cut b c)
    have first (x : Point) := inside_cycle a (cut b c) c x
    have second (x : Point) := inside_reverse (cut b c) a b x
    constructor
    · constructor <;> intro x h
      · exact outer x ⟨(first x).mpr h.1, (second x).mpr (split_inside _ _ _ x (Or.inr h.2))⟩
      · exact outer x ⟨(first x).mpr h.1, (second x).mpr (split_inside _ _ _ x (Or.inl h.2))⟩
    · exact fun x h => inner x ⟨h.2,h.1⟩

/-- Squared Euclidean distance in Cartesian coordinates. -/
def distanceSq (a b : Point) := (a.1-b.1)^2 + (a.2-b.2)^2

private theorem distanceSq_symm (a b : Point) : distanceSq a b = distanceSq b a := by
  unfold distanceSq
  ring

private theorem distanceSq_self (a : Point) : distanceSq a a = 0 := by simp [distanceSq]

private theorem distanceSq_cut (a b c : Point) :
    distanceSq (cut a b) c = (1-ratio)*distanceSq a c + ratio*distanceSq b c -
      ratio*(1-ratio)*distanceSq a b := by unfold distanceSq cut; ring

private theorem distanceSq_cut_right (a b c : Point) :
    distanceSq c (cut a b) = (1-ratio)*distanceSq a c + ratio*distanceSq b c -
      ratio*(1-ratio)*distanceSq a b := by rw [distanceSq_symm, distanceSq_cut]

/-- `s` is the squared length of either equal side. For a thin triangle
the base-to-side ratio is `1/φ`; for a thick triangle it is `φ`. -/
def HasShape (t : Tile) (s : ℝ) :=
  0 < s ∧ distanceSq t.a t.b = s ∧ distanceSq t.a t.c = s ∧
    distanceSq t.b t.c = match t.kind with
      | .thin => ratio^2*s
      | .thick => (1+ratio)^2*s

theorem children_shape (t : Tile) (s : ℝ) (h : HasShape t s) :
    ∀ u ∈ children t, HasShape u (ratio^2*s) := by
  obtain ⟨⟨a,b,c⟩,k⟩ := t
  obtain ⟨hs,hab,hac,hbc⟩ := h
  change distanceSq a b = s at hab
  change distanceSq a c = s at hac
  have hba := (distanceSq_symm b a).trans hab
  have hca := (distanceSq_symm c a).trans hac
  have hscale := mul_pos (sq_pos_of_pos ratio_pos) hs
  have r₃ : ratio^3 = 2*ratio - 1 := by
    rw [pow_succ, ratio_sq]; nlinarith [ratio_sq]
  have r₄ : ratio^4 = 2 - 3*ratio := by
    rw [pow_succ, r₃]; nlinarith [ratio_sq]
  cases k <;>
    simp only at hbc <;>
    have hcb := (distanceSq_symm c b).trans hbc <;>
    simp [children, HasShape, hscale, distanceSq_cut,
      distanceSq_cut_right, distanceSq_self, hab, hac, hba, hca,
      hbc, hcb] <;>
    repeat' constructor
  all_goals ring_nf
  all_goals simp only [r₄, r₃, ratio_sq]
  all_goals ring

/-- Simultaneously subdivide every triangle in a finite patch. -/
def refinePatch (patch : List Tile) := patch.flatMap children

def iterations (patch : List Tile) : Nat → List Tile
  | 0 => patch
  | n+1 => refinePatch (iterations patch n)

theorem iterations_cover (patch : List Tile) (n : Nat) (x : Point) :
    (∃ t ∈ iterations patch n, Contains t.toTriangle x) ↔
      ∃ t ∈ patch, Contains t.toTriangle x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← ih]
    simp only [iterations, refinePatch, List.mem_flatMap]
    constructor
    · rintro ⟨u,⟨t,ht,hu⟩,hx⟩
      exact ⟨t,ht,(children_cover t x).mpr ⟨u,hu,hx⟩⟩
    · rintro ⟨t,ht,hx⟩
      obtain ⟨u,hu,h⟩ := (children_cover t x).mp hx
      exact ⟨u,⟨t,ht,hu⟩,h⟩

theorem iterations_separate {patch : List Tile} (h : patch.Pairwise Separate) (n : Nat) :
    (iterations patch n).Pairwise Separate := by
  induction n with
  | zero => exact h
  | succ n ih =>
    apply List.pairwise_flatMap.mpr
    refine ⟨fun t _ => children_separate t, ih.imp ?_⟩
    intro t u htu c hc d hd x hx
    exact htu x ⟨children_inside t c hc x hx.1, children_inside u d hd x hx.2⟩

theorem iterations_shape (patch : List Tile) (s : ℝ) (h : ∀ t ∈ patch, HasShape t s)
    (n : Nat) : ∀ t ∈ iterations patch n, HasShape t ((ratio^2)^n*s) := by
  induction n with
  | zero => simpa [iterations] using h
  | succ n ih =>
    intro u hu
    obtain ⟨t,ht,hc⟩ := List.mem_flatMap.mp hu
    convert children_shape t _ (ih t ht) u hc using 1
    ring

def countKind (k : Kind) (patch : List Tile) :=
  patch.countP (fun t => decide (t.kind = k))

/-- Each thin parent contributes one child of each kind. Each thick
parent contributes one thin and two thick children. -/
theorem refine_counts (patch : List Tile) :
    countKind .thin (refinePatch patch) = countKind .thin patch + countKind .thick patch ∧
    countKind .thick (refinePatch patch) = countKind .thin patch + 2 * countKind .thick patch := by
  induction patch with
  | nil => decide
  | cons t ts ih =>
    obtain ⟨tri,k⟩ := t
    rcases ih with ⟨ih₁,ih₂⟩
    unfold countKind refinePatch at *
    cases k <;> simp [children, ih₁, ih₂] <;> omega

theorem iterations_counts (patch : List Tile) (n : Nat) :
    let prev := iterations patch n
    countKind .thin (iterations patch (n+1)) = countKind .thin prev + countKind .thick prev ∧
    countKind .thick (iterations patch (n+1)) = countKind .thin prev + 2 * countKind .thick prev :=
  refine_counts _

end
end Gardner.Robinson
