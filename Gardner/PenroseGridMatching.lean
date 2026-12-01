module
public import Gardner.PenroseRecognitionPlane
public import Gardner.PenrosePatchSimilarity

/-! Local occurrence of the pentagrid's ordered triangles inside Robinson
vertex stars transfers the actual P3 arrow and diagonal rules. -/
@[expose] public section
noncomputable section
namespace Gardner.Penrose.Matching
open Set Gardner.Robinson Gardner.Robinson.Plane Gardner.Robinson.Plane.Marking Inflation Bridge

private def onEdge (g : Similarity) (e : Edge) : Edge := ⟨e.mark,g.map e.src,g.map e.dst⟩

private theorem sim_inj (g : Similarity) : Function.Injective g.map := by
  intro p q h
  have eqn := congrArg coord h
  simp only [Similarity.map,coord_point,add_left_inj,mul_right_inj' g.factor_ne] at eqn
  cases b : g.mirror <;> simp [reflect,b] at eqn
  · exact congrArg point eqn
  · exact congrArg point ((starRingEnd ℂ).injective eqn)

private theorem edge_inj (g : Similarity) : Function.Injective (onEdge g) := by
  rintro ⟨m,x,y⟩ ⟨k,a,b⟩ h
  simpa [onEdge,(sim_inj g).eq_iff] using h

private theorem sim_boundary (g : Similarity) (t : Robinson.Tile) (w : Edge → ℤ) :
    boundary (mapTriangle g.map t) w =
      (if g.mirror then -1 else 1) * boundary t (w ∘ onEdge g) := by
  have det : determinant (mapTriangle g.map t) =
      if g.mirror then -(Complex.normSq g.factor * determinant t) else Complex.normSq g.factor * determinant t := by
    cases b : g.mirror <;>
      simp [mapTriangle,determinant,side,Similarity.map,point,coord,reflect,b,
        Complex.normSq_apply,Complex.mul_re,Complex.mul_im] <;> ring
  have hp : 0 < Complex.normSq g.factor := Complex.normSq_pos.mpr g.factor_ne
  have sg : sign (determinant (mapTriangle g.map t)) =
      (if g.mirror then -1 else 1) * sign (determinant t) := by
    rw [det]
    rcases lt_trichotomy 0 (determinant t) with h|h|h
    · have he := mul_pos hp h
      cases b : g.mirror <;> simp [sign,h,he,he.not_gt]
    · simp [← h, sign]
    · have he := mul_neg_of_pos_of_neg hp h
      cases b : g.mirror <;> simp [sign,h,h.not_gt,he,he.not_gt]
  unfold boundary
  rw [sg]
  cases h : t.kind <;> simp [mapTriangle,onEdge,sides,h]

private theorem original_edge (g : Similarity) (r : Robinson.Tile) (e : Edge)
    (hn : boundary (mapTriangle g.map r) (probe e) ≠ 0) :
    ∃ f, (f=(sides r).1 ∨ f=(sides r).2.1 ∨ f=(sides r).2.2) ∧ onEdge g f=e := by
  by_contra! missing
  have h₁ := missing _ (Or.inl rfl)
  have h₂ := missing _ (Or.inr (Or.inl rfl))
  have h₃ := missing _ (Or.inr (Or.inr rfl))
  rw [sim_boundary] at hn
  cases k : r.kind <;> simp [boundary,probe,sides,k] at h₁ h₂ h₃ hn <;> simp [h₁,h₂,h₃] at hn

private theorem source_corner (u : Robinson.Tile) (f : Edge)
    (hn : boundary u (probe f) ≠ 0) : coord f.src ∈ cornersOf u := by
  have inv : onEdge ⟨false,1,one_ne_zero,0⟩ = id := by
    funext e; simp [onEdge,Similarity.map,reflect,point,coord]
  have h := original_edge ⟨false,1,one_ne_zero,0⟩ u f (by
    rw [sim_boundary,inv]; simpa using hn)
  obtain ⟨e,mem,eq⟩ := h
  rw [inv] at eq
  change e=f at eq
  subst f
  rcases mem with rfl|rfl|rfl <;> cases k : u.kind <;> simp [sides,k,cornersOf]

private theorem transfer_opposite {G : Set Robinson.Tile}
    (stars : ∀ t ∈ G, ∃ (g : Similarity) (r : Robinson.Tile), InTiling r ∧ mapTriangle g.map r = t ∧
      ∀ u, InTiling u → (cornersOf r ∩ cornersOf u).Nonempty → mapTriangle g.map u ∈ G) :
    OpposingEdges G := by
  intro t ht e ne
  obtain ⟨g,r,hr,rfl,localStar⟩ := stars t ht
  obtain ⟨f,mem,rfl⟩ := original_edge g r e ne
  have pulled : probe (onEdge g f) ∘ onEdge g = probe f := by
    funext e; simp [probe,(edge_inj g).eq_iff]
  obtain ⟨u,hu,_,opp⟩ := edge_mate hr f mem
  have meet : (cornersOf r ∩ cornersOf u).Nonempty := by
    exact ⟨_,source_corner r f (by intro h; rw [h,zero_mul] at opp; omega),
      source_corner u f (by intro h; rw [h,mul_zero] at opp; omega)⟩
  refine ⟨_,localStar u hu meet,?_⟩
  rw [sim_boundary,sim_boundary,pulled]
  cases h : g.mirror <;> simpa using opp

/-- The grid's canonical ordered triangles determine each rhomb's marking. -/
def gridRhombs {γ} (reg : Regular γ) := assembled {t | InTriangulation reg t}

theorem grid_regions_iff {γ} (reg : Regular γ) (s : Set ℂ) :
    (∃ r ∈ gridRhombs reg, Set.range r.point = s) ↔ RhombAt γ s := by
  have corners (r : Tile) (i : Bool) : parentCorners (asHalf r i) = Set.range r.point := by
    have h := parentCorners_half r.frame (if r.shape = .thin then i else !i)
    rw [frame_half] at h
    simpa only [show (if r.shape = .thin then (if r.shape = .thin then i else !i) else (!(if r.shape = .thin then i else !i))) = i by split <;> simp_all] using h
  constructor
  · rintro ⟨r,⟨i,h⟩,rfl⟩
    exact (rhomb_iff_parent reg _).mpr ⟨_,h,corners _ _⟩
  · intro hs
    obtain ⟨t,ht,eq⟩ := (rhomb_iff_parent reg _).mp hs
    obtain ⟨r,i,rfl⟩ := exists_half_of_shape (triangle_shape reg ht)
    exact ⟨r,⟨i,ht⟩,(corners r i).symm.trans eq⟩

private theorem flip_frame {s} (f : Frame s) (i : Bool) : partner (f.half i) = f.half (!i) := by
  cases i <;> simp [partner,Frame.half,point,Prod.ext_iff]
  constructor <;> ring

/-- A common similarity around each full vertex star suffices to put
matching arrows on the actual pentagrid rhombs. -/
theorem grid_matched_of_stars {γ} (reg : Regular γ)
    (stars : ∀ t, InTriangulation reg t → ∃ (g : Similarity) (r : Robinson.Tile),
      InTiling r ∧ mapTriangle g.map r = t ∧ ∀ u, InTiling u →
      (cornersOf r ∩ cornersOf u).Nonempty → InTriangulation reg (mapTriangle g.map u)) :
    IsTiling (gridRhombs reg) := by
  apply assembled_valid
  · exact fun _ h => triangle_shape reg h
  · rintro _ ⟨s,hs,i,rfl⟩
    exact ⟨s,hs,!i,flip_frame _ _⟩
  · exact transfer_opposite stars
  · exact triangulation_covers reg
  · exact fun _ ht _ hu ne => triangulation_disjoint reg ht hu ne

end Gardner.Penrose.Matching
