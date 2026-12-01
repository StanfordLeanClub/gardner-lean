module
public import Gardner.PenroseMatchingReassembly
public import Gardner.PenroseMatchingInitial

/-! Boundary balance forces both halves of each reassembled rhomb, and
every exterior arrow of each parent has an oppositely incident partner. -/
@[expose] public section
noncomputable section
namespace Gardner.Penrose.Matching
open Gardner.Robinson.Plane.Marking

private theorem seed_half {T} (v : IsTiling T) :
    normalizeTriangle '' coarse v ⊆ Set.range (Half.triangle (T := parents v)) := by
  rintro _ ⟨_,⟨s,hs,rfl⟩,rfl⟩
  let p : Half (parents v) := ⟨(parentTile v s,s.val.2),⟨s,hs,rfl⟩⟩
  exact ⟨p,asHalf_parent v s hs⟩

private theorem diag_coeff {T} (s : Half T) :
    boundary s.triangle (probe (diagonal s)) = diagPol s :=
  (diagonal_weight s s.kind _ _).trans (ite_eq_left rfl)

private theorem norm_flip {T} (v : IsTiling T) (s : Half (parents v))
    (hs : s.triangle ∈ normalizeTriangle '' coarse v) :
    (flipHalf s).triangle ∈ normalizeTriangle '' coarse v := by
  have bal := balanced_normalize (coarse_balanced v (halves_balanced v))
  have hn : diagPol s ≠ 0 := by unfold diagPol; split <;> decide
  obtain ⟨u,hu,opp⟩ := bal.opposite hs (diagonal s) (by rwa [diag_coeff])
  obtain ⟨r,rfl⟩ := seed_half v hu
  have hd : diagonal r = diagonal s := by
    by_contra ne
    have zero : boundary r.triangle (probe (diagonal s)) = 0 :=
      (diagonal_weight r s.kind _ _).trans (ite_eq_right ne)
    rw [zero,mul_zero] at opp
    omega
  rcases same_diagonal hd.symm with rfl|rfl
  · nlinarith [sq_nonneg (boundary s.triangle (probe (diagonal s)))]
  · exact hu

/-- Cutting the normalized recovered rhombs along their decorated diagonals
returns exactly the recovered Robinson parents. -/
theorem parent_halves {T} (v : IsTiling T) :
    Set.range (Half.triangle (T := parents v)) = normalizeTriangle '' coarse v := by
  apply Set.Subset.antisymm _ (seed_half v)
  rintro _ ⟨⟨⟨p,h⟩,hp⟩,rfl⟩
  change asHalf p h ∈ _
  obtain ⟨s,hs,eqp⟩ := hp
  change parentTile v s = p at eqp
  subst p
  let r : Half (parents v) := ⟨(parentTile v s,s.val.2),⟨s,hs,rfl⟩⟩
  have hr : r.triangle ∈ normalizeTriangle '' coarse v :=
    ⟨_,⟨s,hs,rfl⟩,(asHalf_parent v s hs).symm⟩
  have flip := norm_flip v r hr
  change asHalf (parentTile v s) s.val.2 ∈ _ at hr
  change asHalf (parentTile v s) (!s.val.2) ∈ _ at flip
  change asHalf (parentTile v s) h ∈ _
  cases b : s.val.2 <;> cases h <;> first | simpa [b] using hr | simpa [b] using flip

private theorem at_side {T} (s : Sector) (hs : s.1 ∈ T) : ∃ t : Half T, ∃ a, t.side a = s := by
  obtain ⟨t,c⟩ := s
  refine ⟨⟨(t,handAt t.shape c),hs⟩,
    if (t.shape.mark c).natAbs = 1 then .single else .double,?_⟩
  cases hk : t.shape <;> cases c <;> simp [Half.side,Half.kind,hk,edge,handAt,Shape.mark]

/-- Signed incidence data sufficient for pasting the unit rhombs. -/
def OpposingEdges (U : Set Robinson.Tile) : Prop := ∀ t ∈ U, ∀ e, boundary t (probe e) ≠ 0 →
  ∃ u ∈ U, boundary t (probe e) * boundary u (probe e) < 0

theorem edge_mates_of_opposition {T : Set Tile}
    (oppose : OpposingEdges (Set.range (Half.triangle (T:=T)))) (s : Sector) (hs : s.1 ∈ T) :
    ∃ r, r.1 ∈ T ∧ Pasted s r := by
  obtain ⟨t,a,rfl⟩ := at_side s hs
  let edge := (t.side a).directed a.mark
  have he : edge.mark = a.mark := by simp [edge,Sector.directed]; split <;> rfl
  have coeff (r : Half T) :
      boundary r.triangle (probe edge) =
        if (r.side a).directed a.mark = edge then polarity (r.side a) else 0 := by
    have h := arrow_weight r a edge.src edge.dst
    have eta : (⟨a.mark,edge.src,edge.dst⟩ : Edge) = edge := by rw [← he]
    simpa only [eta] using h
  have pol (r : Half T) : polarity (r.side a) = 1 ∨ polarity (r.side a) = -1 := by
    unfold polarity; split <;> simp
  have wt : boundary t.triangle (probe edge) = polarity (t.side a) := by rw [coeff,ite_eq_left rfl]
  have ne : boundary t.triangle (probe edge) ≠ 0 := by
    rw [wt]; rcases pol t with h|h <;> omega
  obtain ⟨_,⟨r,rfl⟩,opp⟩ := oppose _ ⟨t,rfl⟩ edge ne
  have eqn : (r.side a).directed a.mark = edge := by
    by_contra hh; rw [coeff r,ite_eq_right hh,mul_zero] at opp; omega
  rw [wt,coeff,ite_eq_left eqn] at opp
  refine ⟨r.side a,r.property,(pasted_iff t r a).mpr ⟨eqn.symm,?_⟩⟩
  rcases pol t with h|h <;> rcases pol r with j|j <;> rw [h,j] at opp ⊢ <;> omega

/-- The exterior edges of the reassembled parent rhombs have genuine
P3 pastings, including the directed single and double arrows. -/
theorem parent_edge_mates {T} (v : IsTiling T) (s : Sector) (hs : s.1 ∈ parents v) :
    ∃ r, r.1 ∈ parents v ∧ Pasted s r := by
  apply edge_mates_of_opposition _ s hs
  rw [parent_halves]
  exact fun _ ht e => (balanced_normalize (coarse_balanced v (halves_balanced v))).opposite ht e

end Gardner.Penrose.Matching
