module

public import Gardner.Penrose
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Topology.Algebra.Module.Basic

/-! # Arrowed P3 rhombs

The side markings follow figure 1.2 of N. G. de Bruijn,
[Remarks on Penrose Tilings](https://pure.tue.nl/ws/files/91921737/597628.pdf).
A tile can be placed at any point and rotated by any unit complex number.
Corners and sides run counterclockwise from the lower-left acute corner
of each prototype as drawn in that figure. -/

@[expose] public section
namespace Gardner.Penrose.Matching

inductive Shape | thin | thick deriving DecidableEq, Repr
inductive Corner | sw | se | ne | nw deriving DecidableEq, Repr

def Corner.next : Corner → Corner
  | .sw => .se | .se => .ne | .ne => .nw | .nw => .sw

def Corner.prev : Corner → Corner
  | .sw => .nw | .se => .sw | .ne => .se | .nw => .ne

/-- The sign is positive if the marking points along the counterclockwise
boundary orientation. The absolute value is the number of arrowheads. -/
def Shape.mark : Shape → Corner → Int
  | .thin, .sw => 2  | .thin, .se => -2
  | .thin, .ne => 1  | .thin, .nw => -1
  | .thick, .sw => -2 | .thick, .se => -1
  | .thick, .ne => 1  | .thick, .nw => 2

/-- Counterclockwise angle from the next corner to the previous one,
measured in tenths of a turn about this corner. -/
def Shape.angle : Shape → Corner → Nat
  | .thin, .sw | .thin, .ne => 1
  | .thin, .se | .thin, .nw => 4
  | .thick, .sw | .thick, .ne => 2
  | .thick, .se | .thick, .nw => 3

noncomputable section

/-- The second side makes an angle of 36 or 72 degrees with the first. -/
def Shape.slope : Shape → ℂ
  | .thin => -root^3
  | .thick => root

structure Tile where
  shape : Shape
  origin : ℂ
  heading : ℂ
  unit : ‖heading‖ = 1

def Tile.point (t : Tile) : Corner → ℂ
  | .sw => t.origin
  | .se => t.origin + t.heading
  | .ne => t.origin + t.heading + t.heading * t.shape.slope
  | .nw => t.origin + t.heading * t.shape.slope

def Tile.region (t : Tile) := convexHull ℝ (Set.range t.point)

abbrev Sector := Tile × Corner

/-- The second sector meets the first counterclockwise at the same
vertex, and their shared unit edge carries the same directed arrows. -/
def Follows (s r : Sector) : Prop :=
  s.1.point s.2 = r.1.point r.2 ∧
  s.1.point s.2.prev = r.1.point r.2.next ∧
  -s.1.shape.mark s.2.prev = r.1.shape.mark r.2

/-- The two ends of a shared edge occur in reverse order along the two
counterclockwise tile boundaries. -/
def Pasted (s r : Sector) : Prop :=
  s.1.point s.2 = r.1.point r.2.next ∧ s.1.point s.2.next = r.1.point r.2 ∧
  s.1.shape.mark s.2 = -r.1.shape.mark r.2

theorem Pasted.symm {s r : Sector} (h : Pasted s r) : Pasted r s := by
  exact ⟨h.2.1.symm, h.1.symm, by rw [h.2.2,neg_neg]⟩

@[simp] theorem Corner.next_prev (c : Corner) : c.prev.next = c := by cases c <;> rfl
@[simp] theorem Corner.prev_next (c : Corner) : c.next.prev = c := by cases c <;> rfl

theorem Follows.pasted {s r : Sector} (h : Follows s r) : Pasted (s.1,s.2.prev) r := by
  simpa [Pasted] using And.intro h.2.1 (And.intro h.1 (show s.1.shape.mark s.2.prev = - r.1.shape.mark r.2 by rw [← h.2.2, neg_neg]))


/-- A fan walks once around a vertex. The index counts the angular width
still to fill after the initial sector. -/
inductive Fan (T : Set Tile) (first : Sector) : Sector → Nat → List Sector → Prop
  | close {last} : Follows last first → Fan T first last 0 []
  | add {last next n tail} : next.1 ∈ T → Follows last next →
      Fan T first next n tail →
      Fan T first last (next.1.shape.angle next.2 + n) (next :: tail)

/-- A plane covering by the decorated prototiles with disjoint interiors.
At each corner the incident tiles form an edge-to-edge fan of one full
turn, with agreement of the arrows on every shared edge. -/
structure IsTiling (T : Set Tile) : Prop where
  cover : ∀ x : ℂ, ∃ t ∈ T, x ∈ t.region
  separate : ∀ s ∈ T, ∀ t ∈ T, s ≠ t →
    Disjoint (interior s.region) (interior t.region)
  edge_unique : ∀ s : Sector, s.1 ∈ T → ∀ r u : Sector, r.1 ∈ T → u.1 ∈ T →
    Pasted s r → Pasted s u → r = u
  fans : ∀ t ∈ T, ∀ c : Corner, ∃ rest,
    Fan T (t,c) (t,c) (10 - t.shape.angle c) rest

abbrev Wedge := Shape × Corner

def Sector.wedge (s : Sector) : Wedge := (s.1.shape, s.2)

def wedges : List Wedge :=
  [.thin, .thick].flatMap fun k => [.sw, .se, .ne, .nw].map fun c => (k,c)

private theorem wedges_complete (w : Wedge) : w ∈ wedges := by
  obtain ⟨k,c⟩ := w
  cases k <;> cases c <;> decide

private theorem angle_pos (w : Wedge) : 0 < w.1.angle w.2 := by
  obtain ⟨k,c⟩ := w
  cases k <;> cases c <;> decide

/-- Enumerate all possible marked fans from their remaining angle and
two boundary marks, including locally valid stars that may fail to
extend farther into the plane. -/
def fillings (n : Nat) (incoming closing : Int) : List (List Wedge) :=
  if n = 0 then if incoming = closing then [[]] else []
  else wedges.flatMap fun w =>
    if _h : w.1.angle w.2 ≤ n ∧ w.1.mark w.2 = incoming then
      (fillings (n - w.1.angle w.2) (-w.1.mark w.2.prev) closing).map (w :: ·)
    else []
termination_by n
decreasing_by have := angle_pos w; omega

theorem Fan.mem_fillings {T first last n rest} (h : Fan T first last n rest) :
    rest.map Sector.wedge ∈ fillings n (-last.1.shape.mark last.2.prev)
      (first.1.shape.mark first.2) := by
  induction h with
  | close h => rw [fillings]; simp [h.2.2]
  | @add last next n tail _ adj _ ih =>
    let w := Sector.wedge next
    have pos := angle_pos w
    change 0 < next.1.shape.angle next.2 at pos
    rw [fillings, ite_eq_right (by omega)]
    apply List.mem_flatMap.mpr
    refine ⟨w, wedges_complete _, ?_⟩
    rw [dite_eq_left ⟨Nat.le_add_right _ _, adj.2.2.symm⟩]
    simp only [List.map_cons, List.mem_map]
    refine ⟨_, ?_, rfl⟩
    simpa [w, Sector.wedge] using ih

/-- At the obtuse vertex between the single arrows of a thin rhomb, the
only possible neighbors are the two obtuse corners of thick rhombs. -/
theorem thin_single_arrow_fan (t : Tile) (thin : t.shape = .thin) (T : Set Tile)
    (valid : IsTiling T) (ht : t ∈ T) :
    ∃ s ∈ T, ∃ u ∈ T, s.shape = .thick ∧ u.shape = .thick ∧
      Follows (t,.nw) (s,.se) ∧ Follows (s,.se) (u,.nw) ∧ Follows (u,.nw) (t,.nw) := by
  obtain ⟨rest,h⟩ := valid.fans t ht .nw
  have mem := h.mem_fillings
  simp only [thin] at mem
  have computed : fillings (10 - Shape.thin.angle .nw)
      (-Shape.thin.mark Corner.nw.prev) (Shape.thin.mark .nw) =
      [[(.thick,.se), (.thick,.nw)]] := by decide +kernel
  rw [computed, List.mem_singleton] at mem
  generalize hwidth : (10 - t.shape.angle .nw) = width at h
  cases h with
  | close => simp at mem
  | @add _ s _ _ hs adj₁ h =>
    cases h with
    | close => simp at mem
    | @add _ u _ tail hu adj₂ h =>
      cases h with
      | add => simp at mem
      | close adj₃ =>
        simp [Sector.wedge] at mem
        obtain ⟨⟨sk,sc⟩,uk,uc⟩ := mem
        exact ⟨s.1,hs,u.1,hu,sk,uk,by simpa [← sc] using adj₁,
          by simpa [← sc, ← uc] using adj₂,by simpa [← uc] using adj₃⟩

private theorem Fan.ends {T first last n rest} (h : Fan T first last n rest)
    (hne : rest ≠ []) :
    ∃ s u, s.1 ∈ T ∧ u.1 ∈ T ∧ rest.head? = some s ∧ rest.getLast? = some u ∧
      Follows last s ∧ Follows u first := by
  induction h with
  | close => contradiction
  | @add last next n tail hn adj sub ih =>
    cases tail with
    | nil =>
      cases sub with
      | close close => exact ⟨next,next,hn,hn,rfl,rfl,adj,close⟩
    | cons v vs =>
      obtain ⟨_,u,_,hu,_,e,_,endEq⟩ := ih (by simp)
      exact ⟨next,u,hn,hu,rfl,by simpa using e,adj,endEq⟩

/-- A thick rhomb is bisected along its long diagonal. At the apex of
either resulting triangle, exactly one of the edge neighbors is thin.
This excludes both forbidden triples centered on a thick half in
de Bruijn's Updown generation of Penrose tilings, §2.3. -/
theorem thick_apex_neighbors {T : Set Tile} (valid : IsTiling T)
    {t : Tile} (ht : t ∈ T) (thick : t.shape = .thick) (c : Corner)
    (obtuse : c = .se ∨ c = .nw) :
    ∃ s ∈ T, ∃ u ∈ T, ∃ i j, Follows (t,c) (s,i) ∧ Follows (u,j) (t,c) ∧
      (s.shape = .thin ↔ u.shape = .thick) := by
  obtain ⟨rest,h⟩ := valid.fans t ht c
  have mem := h.mem_fillings
  simp only [thick] at mem
  have check (d : Corner) (hd : d = .se ∨ d = .nw) :
      (fillings (10 - Shape.thick.angle d) (-Shape.thick.mark d.prev)
          (Shape.thick.mark d)).all (fun l =>
            match l.head?, l.getLast? with
            | some a, some b => decide (a.1 = .thin ↔ b.1 = .thick)
            | _, _ => false) = true := by
    rcases hd with rfl | rfl <;> decide +kernel
  have ok := List.all_eq_true.mp (check c obtuse) _ mem
  have hn : rest ≠ [] := by rintro rfl; contradiction
  obtain ⟨⟨s,i⟩,⟨u,j⟩,hs,hu,headEq,endEq,a,b⟩ := h.ends hn
  refine ⟨s,hs,u,hu,i,j,a,b,?_⟩
  simpa [List.head?_map,List.getLast?_map,headEq,endEq,Sector.wedge] using ok

end
end Gardner.Penrose.Matching
