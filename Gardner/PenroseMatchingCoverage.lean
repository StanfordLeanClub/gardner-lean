module
public import Gardner.PenroseMatchingReassembly
public import Gardner.PenroseBridgeGeometry
import Mathlib.Analysis.Convex.Join

/-! Closed tile supports under dissection and regrouping. -/

@[expose] public section
noncomputable section
namespace Gardner.Penrose.Matching
open Gardner.Robinson Set
open scoped Pointwise

def carrier (t : Robinson.Tile) := convexHull ℝ (Bridge.cornersOf t)

def Tile.frame (t : Tile) : Bridge.Frame (Set.range t.point) where
  v := t.point (if t.shape = .thin then .nw else .ne)
  u := if t.shape = .thin then -t.heading * Shape.thin.slope else -t.heading
  d := if t.shape = .thin then 2 else 1
  step := by split <;> simp
  unit := by
    cases k : t.shape <;> simp [Shape.slope,norm_pow,t.unit,primitive.norm'_eq_one (by decide)]
  corners_eq := by
    have fifth : root^5 = 1 := primitive.pow_eq_one
    ext z
    simp only [Set.mem_range,fourCorners,Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · rintro ⟨c,rfl⟩
      cases k : t.shape <;> cases c <;> simp [Tile.point,k,Shape.slope] <;> grind only
    · intro h
      rcases h with h|h|h|h <;> cases k : t.shape <;> simp [k,Tile.point,Shape.slope] at h
      all_goals first
        | exact ⟨.sw,by simp [Tile.point]; grind only⟩
        | exact ⟨.ne,by simp [Tile.point,k,Shape.slope]; grind only⟩
        | exact ⟨.nw,by simp [Tile.point,k,Shape.slope]; grind only⟩
        | exact ⟨.se,by simp [Tile.point]; grind only⟩

theorem frame_half (t : Tile) (i : Bool) : t.frame.half i =
    asHalf t (if t.shape = .thin then i else !i) := by
  have fifth : root^5 = 1 := primitive.pow_eq_one
  cases k : t.shape <;> cases i <;>
    simp [Tile.frame,Bridge.Frame.half,Bridge.Frame.w,asHalf,Half.triangle,Half.a,Half.b,Half.c,
      apex,Half.kind,k,Tile.point,Shape.slope] <;>
    repeat' first | apply And.intro | apply congrArg Bridge.point
  all_goals grind only

theorem region_halves (t : Tile) :
    t.region = carrier (asHalf t false) ∪ carrier (asHalf t true) := by
  have eqn := Bridge.hull_halves t.frame
  rw [frame_half,frame_half] at eqn
  cases h : t.shape <;> simpa [carrier,Tile.region,h,union_comm] using eqn

theorem sides_separate (t : Tile) :
    Disjoint (interior (carrier (asHalf t false))) (interior (carrier (asHalf t true))) := by
  have d := Bridge.halves_disjoint t.frame
  rw [frame_half,frame_half] at d
  cases h : t.shape <;> simpa [h,carrier,disjoint_comm] using d

theorem half_subset_region (t : Tile) (i : Bool) : carrier (asHalf t i) ⊆ t.region := by
  rw [region_halves]; cases i
  · exact subset_union_left
  · exact subset_union_right

theorem fine_disjoint {T} (v : IsTiling T) {s r : Half T} (ne : s ≠ r) :
    Disjoint (interior (carrier s.triangle)) (interior (carrier r.triangle)) := by
  obtain ⟨⟨s,i⟩,hs⟩ := s
  obtain ⟨⟨r,j⟩,hr⟩ := r
  change Disjoint (interior (carrier (asHalf s i))) (interior (carrier (asHalf r j)))
  by_cases h : s=r
  · subst r
    cases i <;> cases j
    · exact False.elim (ne rfl)
    · exact sides_separate s
    · exact (sides_separate s).symm
    · exact False.elim (ne rfl)
  · exact (v.separate _ hs _ hr h).mono (interior_mono (half_subset_region _ _))
      (interior_mono (half_subset_region _ _))

private theorem segment_cut (a b : Point) :
    segment ℝ (Bridge.coord a) (Bridge.coord b) =
    segment ℝ (Bridge.coord a) (Bridge.coord (cut a b)) ∪
      segment ℝ (Bridge.coord (cut a b)) (Bridge.coord b) := by
  let p := Bridge.coord (cut a b)
  have e : AffineMap.lineMap (Bridge.coord a) (Bridge.coord b) ratio = p := by
    rw [AffineMap.lineMap_apply_module]
    apply Complex.ext <;> simp [p,Bridge.coord,cut]
  have hp := e ▸ (lineMap_mem_segment ℝ (Bridge.coord a) (Bridge.coord b)
    (show ratio ∈ Set.Icc 0 1 from ⟨ratio_pos.le,ratio_lt_one.le⟩))
  have h := openSegment_subset_union (Bridge.coord a) (Bridge.coord b) ⟨ratio,e⟩
  apply Set.Subset.antisymm
  · intro x hx
    rw [← insert_endpoints_openSegment] at hx
    rcases hx with rfl|rfl|hx
    · exact Or.inl (left_mem_segment ..)
    · exact Or.inr (right_mem_segment ..)
    rcases h hx with rfl|h|h
    · exact Or.inl (right_mem_segment ..)
    · exact Or.inl (openSegment_subset_segment _ _ _ h)
    · exact Or.inr (openSegment_subset_segment _ _ _ h)
  · exact union_subset ((convex_segment ..).segment_subset (left_mem_segment ..) hp)
      ((convex_segment ..).segment_subset hp (right_mem_segment ..))

private def hull3 (a b c : Point) := convexHull ℝ ({Bridge.coord a,Bridge.coord b,Bridge.coord c} : Set ℂ)

private theorem split_hull (c a b : Point) : hull3 c a b =
    hull3 c a (cut a b) ∪ hull3 c (cut a b) b := by
  simp only [hull3,convexHull_insert (insert_nonempty _ _),convexHull_pair]
  rw [segment_cut,convexJoin_union_right]

private theorem hull_comm (a b c : Point) : hull3 a b c = hull3 b a c := by
  unfold hull3; rw [insert_comm]
private theorem hull_flip (a b c : Point) : hull3 a b c = hull3 a c b := by
  unfold hull3; rw [Set.pair_comm]

theorem children_carrier (t : Robinson.Tile) (z : ℂ) :
    z ∈ carrier t ↔ ∃ u ∈ children t, z ∈ carrier u := by
  obtain ⟨⟨a,b,c⟩,k⟩ := t
  have aux (a b c : Point) (k : Kind) :
      carrier (⟨⟨a,b,c⟩,k⟩ : Robinson.Tile) = hull3 a b c := rfl
  cases k
  · simp only [children,List.mem_cons,List.not_mem_nil,or_false,exists_eq_or_imp,exists_eq_left,aux]
    rw [hull_comm a b c,hull_flip b a c,hull_comm b c a,hull_flip c b a,split_hull,
      hull_comm (cut a b) c a,hull_flip c (cut a b) a]
    simp only [Set.mem_union]; tauto
  · simp only [children,List.mem_cons,List.not_mem_nil,or_false,exists_eq_or_imp,exists_eq_left,aux]
    rw [split_hull a b c,hull_comm (cut b c) c a,hull_flip c (cut b c) a,hull_comm c a (cut b c),
      hull_flip a c (cut b c),hull_comm a b (cut b c),hull_flip b a (cut b c),
      hull_comm b (cut b c) a,split_hull (cut b c) b a,hull_comm (cut b a) (cut b c) b,
      hull_flip (cut b c) (cut b a) b]
    simp only [Set.mem_union]; tauto

private theorem closed_carrier (t : Robinson.Tile) : IsClosed (carrier t) := by
  have finite : (Bridge.cornersOf t).Finite := by simp [Bridge.cornersOf]
  exact (finite.isCompact_convexHull ℝ).isClosed

/-- A nonempty open subset of a finite union of closed triangles meets
the interior of one member. The open set may straddle several edges. -/
private theorem meets_piece (ts : List Robinson.Tile) {O : Set ℂ} (op : IsOpen O)
    (ne : O.Nonempty) (covered : ∀ z ∈ O, ∃ t ∈ ts, z ∈ carrier t) :
    ∃ t ∈ ts, (O ∩ interior (carrier t)).Nonempty := by
  induction ts generalizing O with
  | nil => obtain ⟨z,hz⟩ := ne; simpa using covered z hz
  | cons t ts ih =>
    by_cases inc : O ⊆ carrier t
    · exact ⟨t, List.mem_cons_self, ne.imp (fun _ hz => ⟨hz,interior_maximal inc op hz⟩)⟩
    · obtain ⟨z,hz,hn⟩ := Set.not_subset.mp inc
      have cov (z) (h : z ∈ O \ carrier t) : ∃ r ∈ ts, z ∈ carrier r := by
        obtain ⟨r,hr,contains⟩ := covered z h.1
        rcases List.mem_cons.mp hr with rfl|hr
        · exact False.elim (h.2 contains)
        · exact ⟨r,hr,contains⟩
      obtain ⟨r,hr,z,hz,hit⟩ := ih (op.sdiff (closed_carrier t)) ⟨z,hz,hn⟩ cov
      exact ⟨r,List.mem_cons_of_mem _ hr,z,hz.1,hit⟩

theorem disjoint_covers {P Q : Set ℂ} (ps qs : List Robinson.Tile)
    (pc : ∀ z ∈ P, ∃ t ∈ ps, z ∈ carrier t) (qc : ∀ z ∈ Q, ∃ t ∈ qs, z ∈ carrier t)
    (sep : ∀ t ∈ ps, ∀ u ∈ qs, Disjoint (interior (carrier t)) (interior (carrier u))) :
    Disjoint (interior P) (interior Q) := by
  apply Set.disjoint_left.mpr
  intro z hp hq
  let O := interior P ∩ interior Q
  have op : IsOpen O := isOpen_interior.inter isOpen_interior
  obtain ⟨t,ht,hit⟩ := meets_piece ps op ⟨z,hp,hq⟩ (fun x hx => pc x (interior_subset hx.1))
  obtain ⟨u,hu,x,hx,hy⟩ := meets_piece qs (op.inter isOpen_interior) hit
    (fun x hx => qc x (interior_subset hx.1.2))
  exact Set.disjoint_left.mp (sep t ht u hu) hx.2 hy

private theorem coarse_disjoint {T} (v : IsTiling T) {p q : Robinson.Tile}
    (hp : p ∈ coarse v) (hq : q ∈ coarse v) (ne : p ≠ q) :
    Disjoint (interior (carrier p)) (interior (carrier q)) := by
  obtain ⟨s,hs,rfl⟩ := hp
  obtain ⟨r,hr,rfl⟩ := hq
  apply disjoint_covers _ _ (fun z => (children_carrier _ z).mp) (fun z => (children_carrier _ z).mp)
  intro a ha b hb
  obtain ⟨x,hx,rfl⟩ := (children_members _ _ hs _).mp ha
  obtain ⟨y,hy,rfl⟩ := (children_members _ _ hr _).mp hb
  apply fine_disjoint v
  rintro rfl
  exact ne (congrArg _ ((unique_parent _ _).unique hx hy))

private theorem carrier_normalize (t : Robinson.Tile) :
    carrier (normalizeTriangle t) = (fun z : ℂ => stretch*z) ⁻¹' carrier t := by
  have h : Bridge.cornersOf (normalizeTriangle t) = ratio • Bridge.cornersOf t := by
    simp [Bridge.cornersOf,normalizeTriangle,normalize,Set.smul_set_insert,Set.smul_set_singleton,shrink]
  rw [carrier,h,convexHull_smul]
  ext z
  change (∃ w ∈ carrier t, shrink*w = z) ↔ stretch*z ∈ carrier t
  constructor
  · rintro ⟨w,hw,rfl⟩
    simpa [← mul_assoc,mul_comm stretch shrink,shrink_mul_stretch] using hw
  · intro h
    exact ⟨_,h,by rw [← mul_assoc,shrink_mul_stretch,one_mul]⟩

private theorem normalized_disjoint {T} (v : IsTiling T) {p q : Robinson.Tile}
    (hp : p ∈ normalizeTriangle '' coarse v) (hq : q ∈ normalizeTriangle '' coarse v)
    (ne : p ≠ q) : Disjoint (interior (carrier p)) (interior (carrier q)) := by
  obtain ⟨p,hp,rfl⟩ := hp
  obtain ⟨q,hq,rfl⟩ := hq
  have hn : stretch ≠ 0 := by intro h; have := shrink_mul_stretch; simp [h] at this
  have op : IsOpenMap (fun z : ℂ => stretch*z) := isOpenMap_smul₀ hn
  have co : Continuous (fun z : ℂ => stretch*z) := continuous_const.mul continuous_id
  simpa only [carrier_normalize,← op.preimage_interior_eq_interior_preimage co]
    using (coarse_disjoint v hp hq (fun h => ne (congrArg _ h))).preimage (fun z => stretch*z)

theorem parent_regions_cover {T} (v : IsTiling T) (z : ℂ) :
    ∃ p ∈ parents v, z ∈ p.region := by
  obtain ⟨t,ht,hit⟩ := v.cover (stretch*z)
  rw [region_halves] at hit
  obtain ⟨h,hit⟩ : ∃ h : Bool, stretch*z ∈ carrier (asHalf t h) :=
    hit.elim (fun a => ⟨false,a⟩) (fun a => ⟨true,a⟩)
  let x : Half T := ⟨(t,h),ht⟩
  obtain ⟨s,hs,_⟩ := unique_parent v x
  have child := (children_members _ _ hs.1 x.triangle).mpr ⟨x,hs,rfl⟩
  have inside := (children_carrier _ _).mpr ⟨x.triangle,child,hit⟩
  refine ⟨parentTile v s, ⟨s,hs.1,rfl⟩,half_subset_region _ s.val.2 ?_⟩
  rwa [asHalf_parent v s hs.1,carrier_normalize]

theorem parent_regions_disjoint {T} (v : IsTiling T)
    (allHalves : Set.range (Half.triangle (T:=parents v)) = normalizeTriangle '' coarse v)
    {p q : Tile} (hp : p ∈ parents v) (hq : q ∈ parents v) (ne : p≠q) :
    Disjoint (interior p.region) (interior q.region) := by
  let parts (t : Tile) := [asHalf t false,asHalf t true]
  have cov t z (h : z ∈ Tile.region t) : ∃ u ∈ parts t, z ∈ carrier u := by
    rw [region_halves] at h
    exact h.elim (fun a => ⟨_,by simp [parts],a⟩) (fun a => ⟨_,by simp [parts],a⟩)
  apply disjoint_covers (parts p) (parts q) (cov _) (cov _)
  have pick t u (h : u ∈ parts t) : ∃ i, u = asHalf t i := by
    simp [parts] at h
    exact h.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  intro u hu w hw
  obtain ⟨i,rfl⟩ := pick _ _ hu
  obtain ⟨j,rfl⟩ := pick _ _ hw
  apply normalized_disjoint v
  · rw [← allHalves]; exact ⟨⟨(p,i),hp⟩,rfl⟩
  · rw [← allHalves]; exact ⟨⟨(q,j),hq⟩,rfl⟩
  · exact fun eq => ne (asHalf_injective eq).1

end Gardner.Penrose.Matching
