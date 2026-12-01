module
public import Gardner.PenrosePatchLanguage
public import Gardner.PenroseRecognitionEdges

/-! The finite unlabelled rhomb patches of the Robinson plane and of any
balanced regular pentagrid agree up to Euclidean similarity. -/
@[expose] public section
noncomputable section
namespace Gardner.Penrose.Inflation
open Set Gardner.Robinson Bridge Plane Marking

/-- An unlabelled rhomb formed by two actual Robinson triangles sharing
their base and having opposite apices. -/
def RobinsonRhomb (s : Set ℂ) : Prop :=
  ∃ t, InTiling t ∧ InTiling (partner t) ∧
    s = cornersOf t ∪ cornersOf (partner t)

theorem parent_eq_paired (t : Tile) : parentCorners t = cornersOf t ∪ cornersOf (partner t) := by
  have apex : coord (t.b+t.c-t.a) = coord t.b + coord t.c - coord t.a := rfl
  ext x
  simp only [parentCorners,cornersOf,partner,apex,mem_insert_iff,mem_singleton_iff,mem_union]
  tauto

theorem robinsonRhomb_iff_parent (s : Set ℂ) :
    RobinsonRhomb s ↔ ∃ t, InTiling t ∧ parentCorners t = s := by
  constructor
  · rintro ⟨t,ht,_,rfl⟩
    exact ⟨t,ht,parent_eq_paired t⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨t,ht,(rhomb_partner ht).1,parent_eq_paired t⟩

theorem Similarity.parent_image (g : Similarity) (t : Tile) :
    g.act '' parentCorners t = parentCorners (mapTriangle g.map t) := by
  have affine (a b c : ℂ) : g.act (b+c-a) = g.act b + g.act c - g.act a := by
    cases h : g.mirror <;> simp [Similarity.act,reflect,h] <;> ring
  have action (p : Point) : coord (g.map p) = g.act (coord p) := rfl
  simp only [parentCorners,cornersOf,image_insert_eq,image_singleton,affine,mapTriangle,action]

private theorem lift_patch {Q : Tile → Prop} (P : List (Set ℂ))
    (hp : ∀ r ∈ P, ∃ t, Q t ∧ parentCorners t = r) :
    ∃ L : List Tile, (∀ t ∈ L, Q t) ∧ L.map parentCorners = P := by
  induction P with
  | nil => exact ⟨[],by simp,rfl⟩
  | cons r P ih =>
    obtain ⟨t,ht,rfl⟩ := hp r (by simp)
    obtain ⟨L,hL,he⟩ := ih (fun s hs => hp s (by simp [hs]))
    exact ⟨t::L,by simpa using And.intro ht hL,by simp [he]⟩

/-- A single similarity places an entire finite list of Robinson rhombs
among the rhombs of the given pentagrid. -/
theorem robinson_rhombs_in_pentagrid {γ : Index → ℝ} (reg : Regular γ) (balanced : ∑ j, γ j = 0)
    (P : List (Set ℂ)) (hp : ∀ r ∈ P, RobinsonRhomb r) :
    ∃ g : Similarity, ∀ r ∈ P, RhombAt γ (g.act '' r) := by
  obtain ⟨L,hL,rfl⟩ := lift_patch P (fun r hr => (robinsonRhomb_iff_parent r).mp (hp r hr))
  obtain ⟨g,copy⟩ := robinson_patch_in_pentagrid L hL reg balanced
  refine ⟨g,?_⟩
  intro r hr
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
  exact (rhomb_iff_parent reg _).mpr ⟨_,copy _ ht,(g.parent_image t).symm⟩

/-- Conversely, one similarity identifies each pentagrid rhomb of the
finite patch with a rhomb in the paired Robinson plane. -/
theorem pentagrid_rhombs_in_robinson {γ : Index → ℝ} (reg : Regular γ) (balanced : ∑ j, γ j = 0)
    (P : List (Set ℂ)) (hp : ∀ r ∈ P, RhombAt γ r) :
    ∃ g : Similarity, ∀ r ∈ P, ∃ s, RobinsonRhomb s ∧ g.act '' s = r := by
  obtain ⟨L,hL,rfl⟩ := lift_patch P (fun r hr => (rhomb_iff_parent reg r).mp (hp r hr))
  obtain ⟨g,copy⟩ := pentagrid_patch_in_robinson reg balanced L hL
  refine ⟨g,?_⟩
  intro r hr
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
  obtain ⟨u,hu,rfl⟩ := copy _ ht
  exact ⟨parentCorners u,(robinsonRhomb_iff_parent _).mpr ⟨u,hu,rfl⟩,g.parent_image u⟩

private def Similarity.compose (g h : Similarity) : Similarity :=
  ⟨g.mirror.xor h.mirror, g.factor * reflect g.mirror h.factor,
    mul_ne_zero g.factor_ne (by cases e : g.mirror <;> simp [reflect,h.factor_ne]),
    g.act h.origin⟩

private theorem Similarity.compose_act (g h : Similarity) (z : ℂ) :
    (g.compose h).act z = g.act (h.act z) := by
  cases eg : g.mirror <;> cases eh : h.mirror <;>
    simp [Similarity.compose,Similarity.act,reflect,eg,eh] <;> ring

private def Similarity.inverse (g : Similarity) : Similarity :=
  ⟨g.mirror, reflect g.mirror g.factor⁻¹,
    by cases e : g.mirror <;> simp [reflect,g.factor_ne],
    -reflect g.mirror (g.factor⁻¹ * g.origin)⟩

private theorem Similarity.inverse_act (g : Similarity) (z : ℂ) :
    g.inverse.act (g.act z) = z := by
  cases eg : g.mirror <;> simp [Similarity.inverse,Similarity.act,reflect,eg,mul_add,
    g.factor_ne]

/-- The two rhomb languages agree on arbitrary finite patterns. A pattern
belongs to a language if one Euclidean similarity takes *all* its tiles
to members of that tiling. -/
theorem rhomb_patch_languages_eq {γ : Index → ℝ} (reg : Regular γ) (balanced : ∑ j, γ j = 0)
    (P : List (Set ℂ)) :
    (∃ g : Similarity, ∀ r ∈ P, RobinsonRhomb (g.act '' r)) ↔
      ∃ g : Similarity, ∀ r ∈ P, RhombAt γ (g.act '' r) := by
  constructor
  · rintro ⟨g,hg⟩
    obtain ⟨h,copy⟩ := robinson_rhombs_in_pentagrid reg balanced (P.map (g.act '' ·))
      (by simpa using hg)
    refine ⟨h.compose g,fun r hr => ?_⟩
    simpa [image_image,← Similarity.compose_act] using copy _ (List.mem_map_of_mem (f := (g.act '' ·)) hr)
  · rintro ⟨g,hg⟩
    obtain ⟨h,copy⟩ := pentagrid_rhombs_in_robinson reg balanced (P.map (g.act '' ·))
      (by simpa using hg)
    refine ⟨h.inverse.compose g,fun r hr => ?_⟩
    obtain ⟨s,hs,eq⟩ := copy _ (List.mem_map_of_mem (f := (g.act '' ·)) hr)
    have pre := congrArg (h.inverse.act '' ·) eq
    have recovers : s = (h.inverse.compose g).act '' r := by
      simpa [image_image,Similarity.inverse_act,Similarity.compose_act] using pre
    exact recovers ▸ hs


end Gardner.Penrose.Inflation
