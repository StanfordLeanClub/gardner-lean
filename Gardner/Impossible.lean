module

public import Std

/-!
# The Impossible Puzzle

A world is an unordered pair, recorded in increasing (possibly non-strict)
order. Both players know the prior list of worlds and each public statement.
P observes the product and S observes the sum.
Only the words of the conversation are public announcements. The model
assigns no informational significance to the length of the pauses.
-/

@[expose] public section

namespace Gardner.Impossible

abbrev World := Nat × Nat

def sum (w : World) : Nat := w.1 + w.2
def product (w : World) : Nat := w.1 * w.2

/-- Index the possible worlds by what a player observes. -/
def informationSets (observe : World → Nat) :
    List World → Std.TreeMap Nat (List World)
  | [] => ∅
  | w :: ws =>
    let sets := informationSets observe ws
    sets.insert (observe w) (w :: sets.getD (observe w) [])

private theorem lookup_informationSets (observe : World → Nat) (worlds : List World) (k : Nat) :
    (informationSets observe worlds).getD k [] = worlds.filter (fun w => observe w == k) := by
  induction worlds with
  | nil => simp [informationSets]
  | cons w ws ih =>
    simp only [informationSets, Std.TreeMap.getD_insert, List.filter_cons]
    by_cases h : observe w = k <;> simp_all

/-- Worlds compatible with a truthful public announcement of knowledge. -/
def announceKnowledge {α : Type} [BEq α] (worlds : List World)
    (observe : World → Nat) (answer : World → α) : List World :=
  let sets := informationSets observe worlds
  worlds.filter (fun w => (sets.getD (observe w) []).all (fun u => answer u == answer w))

/-- The indexed computation retains exactly those worlds where every
observationally indistinguishable alternative gives the same answer. -/
theorem mem_announceKnowledge {α : Type} [BEq α] [LawfulBEq α] (worlds : List World)
    (observe : World → Nat) (answer : World → α) (w : World) :
    w ∈ announceKnowledge worlds observe answer ↔
    w ∈ worlds ∧ ∀ u ∈ worlds, observe u = observe w → answer u = answer w := by
  simp [announceKnowledge, lookup_informationSets]
  grind

/-- S could guarantee in advance that P did not know the answer.
For this to hold, *every* original possibility with S's sum must
avoid the worlds where P could initially determine the answer. -/
def knewProductHolderWasIgnorant {α : Type} [BEq α] (worlds : List World)
    (answer : World → α) : List World :=
  let disallowedSums := (announceKnowledge worlds product answer).map sum
  worlds.filter (fun w => !disallowedSums.contains (sum w))

theorem mem_knewProductHolderWasIgnorant {α : Type} [BEq α] [LawfulBEq α]
    (worlds : List World) (answer : World → α) (w : World) :
    w ∈ knewProductHolderWasIgnorant worlds answer ↔ w ∈ worlds ∧
      ∀ u ∈ worlds, sum u = sum w →
        ∃ v ∈ worlds, product v = product u ∧ answer v ≠ answer u := by
  simp [knewProductHolderWasIgnorant, mem_announceKnowledge]
  grind

/-- Canonical representatives of pairs in the stated finite domain. -/
def pairs (limit : Nat) (allowed : Nat → Nat → Bool) : List World :=
  (List.range (limit + 1)).flatMap fun x =>
    ((List.range (limit + 1)).filter (allowed x)).map (fun y => (x, y))

theorem mem_pairs {limit x y : Nat} {allowed : Nat → Nat → Bool} :
    (x, y) ∈ pairs limit allowed ↔ x ≤ limit ∧ y ≤ limit ∧ allowed x y := by
  simp [pairs, List.mem_flatMap, List.mem_map, and_assoc, Nat.lt_succ_iff]
  grind

def standardWorlds := pairs 99 (fun x y => 2 ≤ x && x < y && x + y < 100)
def gardnerWorlds := pairs 20 (fun x y => 2 ≤ x && x ≤ y)

theorem mem_standardWorlds {x y : Nat} :
    (x, y) ∈ standardWorlds ↔ 2 ≤ x ∧ x < y ∧ x + y < 100 := by
  simp only [standardWorlds, mem_pairs, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem mem_gardnerWorlds {x y : Nat} :
    (x, y) ∈ gardnerWorlds ↔ 2 ≤ x ∧ x ≤ y ∧ y ≤ 20 := by
  simp only [gardnerWorlds, mem_pairs, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- P initially cannot identify the pair, S already knew this, then P
identifies the pair and finally S identifies it. S's advance knowledge
entails P's initial ignorance, so the first two statements give a single
update relative to the original prior. -/
def standardDialogue : List World :=
  let afterS := knewProductHolderWasIgnorant standardWorlds id
  let afterP := announceKnowledge afterS product id
  announceKnowledge afterP sum id

/-- Gardner's three calls, from his December 1979 column. S first rules
out P knowing the sum, P then knows the sum, and S then knows the product.
Both players know the upper bound of 20 and that the numbers may coincide. -/
def gardnerDialogue : List World :=
  let afterS := knewProductHolderWasIgnorant gardnerWorlds sum
  let afterP := announceKnowledge afterS product sum
  announceKnowledge afterP sum product

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem standard_unique : standardDialogue = [(4, 13)] := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The first call already identifies S's sum as 11. Each of its four
decompositions is still possible when P reports knowing the sum. -/
theorem gardner_after_first_call :
    knewProductHolderWasIgnorant gardnerWorlds sum = [(2, 9), (3, 8), (4, 7), (5, 6)] := by
  decide +kernel

theorem gardner_inconsistent : gardnerDialogue = [] := by
  unfold gardnerDialogue
  rw [gardner_after_first_call]
  decide +kernel

end Gardner.Impossible
