module
public import Gardner.PenroseSingular
public import Gardner.PenroseMatchingChains
public import Gardner.PenroseMatchingFans

/-! The full vertex stars of a P3 tiling, and witnesses for their
occurrence in the balanced regular pentagrid. -/
@[expose] public section
noncomputable section
namespace Gardner.Penrose.Matching.Star
open Inflation Gardner.Robinson

/-- One rhomb incident with a specified lattice vertex. Its wedge fixes
which corner is at that vertex. -/
structure Address where
  wedge : Wedge
  axis : Index
  upper : Bool
  deriving DecidableEq

def Address.thin (a : Address) := decide (a.wedge.1 = .thin)

/-- Displacement from the lower crossing label to the specified corner.
The two components are along the first and second crossing axes. -/
def Address.cornerOffset (a : Address) : Labels :=
  let (x,y) : Bool × Bool := match a.wedge with
    | (.thick,.sw) | (.thin,.se) => (false,false)
    | (.thick,.se) | (.thin,.ne) => (true,false)
    | (.thick,.ne) | (.thin,.nw) => (true,true)
    | (.thick,.nw) | (.thin,.sw) => (false,true)
  (if x != a.upper then basis a.axis else 0) +
    (if y != a.upper then basis (a.axis+step a.thin) else 0)

def Address.labels (a : Address) (v : Labels) := rotate (v-a.cornerOffset) a.axis

/-- Angle of the outgoing edge at this wedge, in tenths of a turn. -/
def Address.rayIndex (a : Address) : Fin 10 :=
  let heading := 2*a.axis.val + (if a.thin then 4 + (if a.upper then 0 else 5)
    else if a.upper then 5 else 0)
  let slope := if a.thin then 1 else 2
  Fin.ofNat 10 (heading + match a.wedge.2 with | .sw => 0 | .se => slope | .ne => 5 | .nw => 5+slope)

private structure Example where
  vertex : Labels
  sectors : List Address

private def examples : List Example := [
  ⟨![1,0,0,1,1], [⟨(.thin,.sw),1,true⟩,
        ⟨(.thick,.ne),1,false⟩,
        ⟨(.thin,.ne),0,true⟩,
        ⟨(.thin,.sw),3,true⟩,
        ⟨(.thick,.ne),3,false⟩,
        ⟨(.thick,.ne),4,false⟩,
        ⟨(.thin,.ne),3,true⟩]⟩,
    ⟨![0,0,1,1,0], [⟨(.thin,.sw),0,false⟩,
        ⟨(.thick,.ne),0,true⟩,
        ⟨(.thin,.ne),4,false⟩,
        ⟨(.thick,.nw),3,false⟩,
        ⟨(.thick,.se),2,false⟩]⟩,
    ⟨![-1,0,2,2,-1], [⟨(.thin,.sw),3,false⟩,
        ⟨(.thick,.ne),3,true⟩,
        ⟨(.thick,.ne),4,true⟩,
        ⟨(.thick,.ne),0,true⟩,
        ⟨(.thick,.ne),1,true⟩,
        ⟨(.thin,.ne),0,false⟩]⟩,
    ⟨![-2,0,2,2,-1], [⟨(.thin,.se),3,false⟩,
        ⟨(.thin,.se),0,false⟩,
        ⟨(.thick,.sw),2,false⟩]⟩,
    ⟨![0,0,0,1,0], [⟨(.thin,.se),0,false⟩,
        ⟨(.thick,.sw),2,false⟩,
        ⟨(.thick,.sw),3,false⟩,
        ⟨(.thick,.sw),4,false⟩]⟩,
    ⟨![0,0,0,1,1], [⟨(.thin,.nw),3,true⟩,
        ⟨(.thick,.se),4,false⟩,
        ⟨(.thick,.nw),3,false⟩]⟩,
    ⟨![1,-1,-1,1,1], [⟨(.thick,.sw),0,false⟩,
        ⟨(.thick,.sw),1,false⟩,
        ⟨(.thick,.sw),2,false⟩,
        ⟨(.thick,.sw),3,false⟩,
        ⟨(.thick,.sw),4,false⟩]⟩,
    ⟨![-2,0,3,3,-1], [⟨(.thick,.ne),3,false⟩,
        ⟨(.thick,.ne),4,false⟩,
        ⟨(.thick,.ne),0,false⟩,
        ⟨(.thick,.ne),1,false⟩,
        ⟨(.thick,.ne),2,false⟩]⟩]

private def sample (a : Address) (v : Labels) (r : ℚ) (l : Index) : ℚ :=
  let q (j : Index) : ℚ := if j=4 then -4/5 else 1/5
  let x j := ((a.labels v j : ℤ) : ℚ) - q (a.axis+j)
  x l - interpolate r a.thin (x 0) (x (step a.thin)) l

private def bounds (a : Address) (v : Labels) : Bool :=
  decide ((∑ j, a.labels v j) = height a.upper ∧ ∀ l : Index, l ≠ 0 → l ≠ step a.thin →
    ∀ b : Bool, let r : ℚ := if b then 619/1000 else 617/1000
                0 < sample a v r l ∧ sample a v r l < 1)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem examples_checked :
    examples.all (fun e => e.sectors.all (fun a => bounds a e.vertex)) = true := by decide +kernel

private theorem crosses_of_bounds (a : Address) (v : Labels) (h : bounds a v = true) :
    Crosses regularOffset a.axis (a.labels v) a.thin a.upper := by
  obtain ⟨hs,h⟩ := of_decide_eq_true h
  refine (crosses_iff_gaps ..).mpr ⟨hs,fun l h₀ h₁ => ?_⟩
  let k := a.labels v
  let x (j : Index) : ℝ := k j - regularOffset (a.axis+j)
  let g (r : ℝ) := x l - interpolate r a.thin (x 0) (x (step a.thin)) l
  have cast (r : ℚ) : (sample a v r l : ℝ) = g r := by
    have q (j : Index) : ((if j=4 then -4/5 else 1/5 : ℚ) : ℝ) = regularOffset j := by
      by_cases hj : j=4 <;> simp [regularOffset,hj]
    cases e : a.thin <;> fin_cases l <;>
      simp [sample,g,x,k,e,interpolate,q, -one_div] <;> simpa using q (a.axis+4)
  have good (b : Bool) : let r : ℚ := if b then 619/1000 else 617/1000
                         0 < g r ∧ g r < 1 := by
    dsimp only; rw [← cast]; exact_mod_cast h l h₀ h₁ b
  have left := good false
  have right := good true
  simp only [Bool.false_eq_true,ite_false,ite_true] at left right
  norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] at left right
  let p := (619-1000*ratio)/2
  let q := (1000*ratio-617)/2
  have hp : 0 ≤ p := by
    dsimp [p]; by_contra! hn
    nlinarith [ratio_sq,mul_pos (show 0 < ratio-619/1000 by linarith)
      (show 0 < ratio+1619/1000 by linarith [ratio_pos])]
  have hq : 0 ≤ q := by
    dsimp [q]; by_contra! hn
    nlinarith [ratio_sq,mul_pos (show 0 < 617/1000-ratio by linarith)
      (show 0 < ratio+1617/1000 by linarith [ratio_pos])]
  have pq : p+q=1 := by dsimp [p,q]; ring
  have mix : g ratio = p*g (617/1000) + q*g (619/1000) := by
    cases e : a.thin <;> fin_cases l <;> simp [g,e,interpolate,p,q] <;> ring
  suffices 0 < g ratio ∧ g ratio < 1 by simpa [g,x,k,crossingGap] using this
  rw [mix]
  rcases lt_or_eq_of_le hp with hp'|hp'
  · constructor
    · positivity [left.1,right.1]
    · nlinarith [mul_pos hp' (sub_pos.mpr left.2),mul_nonneg hq (sub_nonneg.mpr right.2.le)]
  · rw [← hp',show q=1 by linarith,zero_mul,one_mul,zero_add]
    exact right

private def allowed (w u : Wedge) : Bool := !(w == (.thin,.sw) && u == (.thin,.ne))

private def allowedAround (w : Wedge) (tail : List Wedge) (first : Wedge) : Bool :=
  match tail with
  | [] => allowed w first
  | u::us => allowed w u && allowedAround u us first

private theorem follows_allowed {T : Set Tile} (valid : IsTiling T) {s r : Sector}
    (hs : s.1 ∈ T) (hr : r.1 ∈ T) (adj : Follows s r) : allowed s.wedge r.wedge = true := by
  by_contra! bad
  simp [allowed,Sector.wedge] at bad
  obtain ⟨⟨sk,sc⟩,rk,rc⟩ := bad
  let x : Half T := ⟨(s.1,false),hs⟩
  have sx : x.side .single = (s.1,s.2.prev) := by simp [x,Half.side,Half.kind,sk,sc,edge,Corner.prev]
  have eq := valid.edge_unique (x.side .single) hs ((mate valid .single x).side .single) r
    (mate valid .single x).property hr (mate_pasted valid .single x) (by rw [sx]; exact adj.pasted)
  have same := congrArg (fun p : Sector => p.1.shape) eq
  change (mate valid .single x).kind = _ at same
  rw [thin_single_thick valid x sk,rk] at same
  contradiction

private theorem fan_allowed {T : Set Tile} (valid : IsTiling T) {first last n rest}
    (fan : Fan T first last n rest) (hf : first.1 ∈ T) (hl : last.1 ∈ T) :
    allowedAround last.wedge (rest.map Sector.wedge) first.wedge = true := by
  induction fan with
  | close adj => exact follows_allowed valid hl hf adj
  | add hn adj _ ih =>
    simp only [List.map_cons,allowedAround,Bool.and_eq_true]
    exact ⟨follows_allowed valid hl hn adj,ih hn⟩

private def rotations : List Example := examples.flatMap fun e =>
  (List.range e.sectors.length).map fun n => ⟨e.vertex,e.sectors.rotate n⟩

def aligned : Fin 10 → List Address → Bool
  | _,[] => true
  | r,a::as => r == a.rayIndex && aligned (r + Fin.ofNat 10 (a.wedge.1.angle a.wedge.2)) as

private def found (ws : List Wedge) (e : Example) : Bool :=
  ws == e.sectors.map Address.wedge && aligned (e.sectors.head?.map Address.rayIndex |>.getD 0) e.sectors

set_option maxHeartbeats 2000000 in
private theorem catalogue (w : Wedge) :
    (fillings (10-w.1.angle w.2) (-w.1.mark w.2.prev) (w.1.mark w.2)).all
      (fun tail => !(allowedAround w tail w) || rotations.any (found (w::tail))) = true := by
  obtain ⟨k,c⟩ := w; cases k <;> cases c <;> decide +kernel

/-- Every cyclic fan in an actual plane tiling lifts to simultaneous
crossings of the explicit regular grid at a common five-index vertex.
The rays are in the same order, up to one rotation of the plane. -/
theorem fan_crossings {T : Set Tile} (valid : IsTiling T) {s : Sector} (hs : s.1 ∈ T) {rest}
    (fan : Fan T s s (10-s.1.shape.angle s.2) rest) :
    ∃ (v : Labels) (r : Fin 10) (A : List Address),
      A.map Address.wedge = (s::rest).map Sector.wedge ∧ aligned r A = true ∧
      ∀ a ∈ A, Crosses regularOffset a.axis (a.labels v) a.thin a.upper := by
  have checked := List.all_eq_true.mp (catalogue s.wedge) _ fan.mem_fillings
  simp [fan_allowed valid fan hs hs] at checked
  obtain ⟨e,mem,ok⟩ := checked
  have rot := List.mem_flatMap.mp mem
  obtain ⟨ex,hex,n,_,rfl⟩ := (by simpa only [List.mem_map] using rot :
    ∃ ex ∈ examples, ∃ n ∈ List.range ex.sectors.length, (⟨ex.vertex,ex.sectors.rotate n⟩ : Example) = e)
  simp [found] at ok
  refine ⟨ex.vertex,_,ex.sectors.rotate n,by simpa using ok.1.symm,ok.2,?_⟩
  intro a ha
  exact crosses_of_bounds _ _ (List.all_eq_true.mp (List.all_eq_true.mp examples_checked _ hex)
    a (by simpa using ha))

end Gardner.Penrose.Matching.Star
