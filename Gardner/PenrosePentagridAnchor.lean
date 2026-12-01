module
public import Gardner.PenrosePentagridLimit
public import Gardner.PenrosePatchLanguage

/-! Pin a common triangle in a sequence of patches. Translating the
auxiliary grid and changing its integer labels put all offsets in a
fixed compact box. Only finitely many placements of the pinned
ordered triangle remain. -/
@[expose] public section
noncomputable section
namespace Gardner.Penrose.Inflation
open Gardner.Robinson Bridge Set Filter Topology

private def rebase (γ : Index → ℝ) (z : ℂ) (m : Labels) (j : Index) :=
  γ j + projection z j + (m j : ℝ)

private theorem projection_sub (z w : ℂ) (j : Index) :
    projection (z-w) j = projection z j - projection w j := by simp [projection,sub_mul]

private theorem rebase_regular {γ : Index → ℝ} (reg : Regular γ) (z : ℂ) (m : Labels) :
    Regular (rebase γ z m) := by
  have back {w : ℂ} {j : Index} (h : OnLine (rebase γ z m) w j) : OnLine γ (w+z) j := by
    have e : projection (w+z) j + γ j =
        ((address (rebase γ z m) w j - m j : ℤ) : ℝ) := by
      change projection w j + rebase γ z m j = _ at h
      simp only [rebase] at h
      simp only [projection,add_mul,Complex.add_re,Int.cast_sub] at *
      linarith
    simp [OnLine,address,e]
  exact fun w i j k ij jk ki ⟨a,b,c⟩ => reg (w+z) i j k ij jk ki ⟨back a,back b,back c⟩

private theorem rebase_balanced {γ : Index → ℝ} (bal : ∑ j, γ j = 0) (z : ℂ) {m : Labels}
    (hm : ∑ j, m j = 0) : ∑ j, rebase γ z m j = 0 := by
  simp [rebase,Finset.sum_add_distrib,sum_projection,bal,← Int.cast_sum,hm]

private theorem rebase_crosses {γ : Index → ℝ} (z : ℂ) {m : Labels} (hm : ∑ j, m j = 0)
    {i k thin upper} (h : Crosses γ i k thin upper) :
    Crosses (rebase γ z m) i (k+rotate m i) thin upper := by
  obtain ⟨hk,w,h₀,hs,hfree⟩ := h
  have gap (l : Index) : stripGap (rebase γ z m) i (k+rotate m i) (w-z) l =
      stripGap γ i k w l := by simp [stripGap,rebase,rotate,projection_sub]; ring
  exact ⟨by simp [Finset.sum_add_distrib,sum_rotate,hm,hk],w-z,
    (gap 0).trans h₀,(gap _).trans hs,by simpa only [gap] using hfree⟩

private def pinnedLabels (upper : Bool) (l : Index) : ℤ := if l = 0 then height upper else 0

private def offsetBox : Set (Index → ℝ) := Icc (fun _ => -1) (fun _ => 2)

/-- Put the pinned crossing at zero in the grid plane and put its lower
label at a prescribed lattice point of the correct height. Other tiles
receive the same physical translation. -/
private theorem pin_crossing {γ : Index → ℝ} (reg : Regular γ) (bal : ∑ j, γ j = 0)
    {i k thin upper} (h : Crosses γ i k thin upper) :
    ∃ δ ∈ offsetBox, ∃ reg' : Regular δ, (∑ j, δ j) = 0 ∧ ∃ v : ℂ,
      (∀ b, Plane.shifted (crossingTile i k thin upper b) (point v) =
        crossingTile i (pinnedLabels upper) thin upper b) ∧
      ∀ t, InTriangulation reg t → InTriangulation reg' (Plane.shifted t (point v)) := by
  obtain ⟨hk,z,h₀,hs,free⟩ := h
  let m (j : Index) := pinnedLabels upper (j-i) - k (j-i)
  have shift : k + rotate m i = pinnedLabels upper := by ext l; simp [m,rotate]
  have hm : ∑ j, m j = 0 := by
    have eq := congrArg (fun f : Labels => ∑ j, f j) shift
    simp [Finset.sum_add_distrib,sum_rotate,hk,pinnedLabels] at eq
    exact eq
  let δ := rebase γ z m
  have bound (l : Index) : 0 ≤ stripGap γ i k z l ∧ stripGap γ i k z l ≤ 1 := by
    by_cases a : l = 0
    · simp [a,h₀]
    by_cases b : l = step thin
    · simp [b,hs]
    exact ⟨(free l a b).1.le,(free l a b).2.le⟩
  have interval (j : Index) : -1 ≤ δ j ∧ δ j ≤ 2 := by
    have b := bound (j-i)
    simp [stripGap] at b
    have pin : (0:ℝ) ≤ pinnedLabels upper (j-i) ∧ (pinnedLabels upper (j-i) : ℝ) ≤ 2 := by
      cases upper <;> by_cases e : j-i = 0 <;> simp [pinnedLabels,height,e]
    dsimp [δ,rebase,m]; push_cast; constructor <;> linarith [b.1,b.2,pin.1,pin.2]
  have reg' := rebase_regular reg z m
  refine ⟨δ,⟨fun j => (interval j).1,fun j => (interval j).2⟩,reg',rebase_balanced bal z hm,
    evalLabel 0 m,fun b => ?_,?_⟩
  · rw [← shift_crossing,shift]
  · intro t ht
    obtain ⟨a,p,b,u,s,hit,rfl⟩ := (mem_iff_crossing reg bal t).mp ht
    rw [← shift_crossing]
    exact crossing_mem reg' (rebase_crosses z hm hit) s

private theorem same_placement {g h : Similarity} {t : Tile} (edge : coord t.a ≠ coord t.b)
    (mirror : g.mirror = h.mirror) (same : mapTriangle g.map t = mapTriangle h.map t) : g.map = h.map := by
  have a := congrArg (fun u : Tile => coord u.a) same
  have b := congrArg (fun u : Tile => coord u.b) same
  simp only [mapTriangle,Similarity.map,coord_point,mirror] at a b
  have ne : reflect h.mirror (coord t.a) ≠ reflect h.mirror (coord t.b) := by
    cases e : h.mirror
    · exact edge
    · exact fun eq => edge ((starRingEnd ℂ).injective eq)
  have zero : (g.factor-h.factor)*(reflect h.mirror (coord t.a)-reflect h.mirror (coord t.b)) = 0 := by
    linear_combination a-b
  have fac := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right (sub_ne_zero.mpr ne))
  rw [fac] at a
  have origin := add_left_cancel a
  funext p
  simp [Similarity.map,mirror,fac,origin]

/-- If growing portions of a plane of ordered triangles can be placed in
regular pentagrids, one similarity places the entire plane in a single
balanced pentagrid, with a single direction resolving all singularities.
The input similarities and regular grids may vary arbitrarily. -/
theorem pentagrid_of_patch_placements {T : Set Tile} {t₀ : Tile} (anchor : t₀ ∈ T)
    (edge : coord t₀.a ≠ coord t₀.b)
    (cover : ∀ z : ℂ, ∃ t ∈ T, z ∈ convexHull ℝ (cornersOf t))
    {δ : ℕ → Index → ℝ} (reg : ∀ n, Regular (δ n)) (bal : ∀ n, ∑ j, δ n j = 0)
    (g : ℕ → Similarity) (approx : ∀ t ∈ T, ∀ᶠ n in atTop,
      InTriangulation (reg n) (mapTriangle (g n).map t)) :
    ∃ (G : Similarity) (γ θ : Index → ℝ), (∃ n, G.factor = (g n).factor ∧ G.mirror = (g n).mirror) ∧
      (∑ j, γ j) = 0 ∧ (∑ j, θ j) = 0 ∧ Regular θ ∧
      (mapTriangle G.map '' T) = {t | ResolvedTriangle γ (θ-γ) t} := by
  classical
  obtain ⟨σ,ms,pin⟩ := extraction_of_frequently_atTop (approx t₀ anchor).frequently
  choose i k thin upper second hit align using
    fun n => (mem_iff_crossing (reg (σ n)) (bal (σ n)) _).mp (pin n)
  choose δ' bound reg' bal' v fixed move using
    fun n => pin_crossing (reg (σ n)) (bal (σ n)) (hit n)
  let f n := (g (σ n)).move (v n)
  have common n : mapTriangle (f n).map t₀ = crossingTile (i n) (pinnedLabels (upper n))
      (thin n) (upper n) (second n) := by rw [Similarity.move_tile,align,fixed]
  let pose n := (i n,thin n,upper n,second n,(f n).mirror)
  have freq : ∃ᶠ n : ℕ in atTop, ∃ a, pose n = a := Frequently.of_forall fun n => ⟨_,rfl⟩
  obtain ⟨a,ha⟩ := frequently_exists.mp freq
  obtain ⟨ψ,mψ,hψ⟩ := extraction_of_frequently_atTop ha
  let G := f (ψ 0)
  have maps (n : ℕ) : (f (ψ n)).map = G.map := by
    have id := (hψ n).trans (hψ 0).symm
    simp only [pose,Prod.mk.injEq] at id
    apply same_placement edge id.2.2.2.2
    rw [common,common,id.1,id.2.1,id.2.2.1,id.2.2.2.1]
  obtain ⟨γ,_,τ,mτ,conv⟩ := (isCompact_Icc (α := Index → ℝ) (a := fun _ => -1)
    (b := fun _ => 2)).tendsto_subseq (fun n => bound (ψ n))
  obtain ⟨φ,mφ,settle⟩ := subsequence_resolves conv
  let q := ψ ∘ τ ∘ φ
  have mq : StrictMono q := mψ.comp (mτ.comp mφ)
  have bγ : ∑ j, γ j = 0 := by
    apply tendsto_nhds_unique (tendsto_finsetSum Finset.univ (fun j _ => (tendsto_pi_nhds.mp conv) j))
    simp [bal']
  let θ := δ' (q 0)
  have tri t := eventually_triangle_iff (fun n => reg' (q n)) (fun n => bal' (q n)) settle t
  have incl t (ht : t ∈ T) : ResolvedTriangle γ (θ-γ) (mapTriangle G.map t) := by
    have copy := ((ms.comp mq).tendsto_atTop.eventually (approx t ht)).and (tri (mapTriangle G.map t))
    obtain ⟨n,hn,hs⟩ := copy.exists
    apply hs.mp
    rw [← maps (τ (φ n)),Similarity.move_tile]
    exact move (q n) _ hn
  refine ⟨G,γ,θ,⟨σ (ψ 0),rfl,rfl⟩,bγ,bal' _,reg' _,Subset.antisymm
    (by rintro _ ⟨t,ht,rfl⟩; exact incl t ht) ?_⟩
  intro t ht
  obtain ⟨n,h⟩ := (tri t).exists
  have shape := triangle_shape _ (h.mpr ht)
  obtain ⟨x,hx⟩ := triangle_interior_nonempty shape
  obtain ⟨y,rfl⟩ := G.surjective x
  obtain ⟨u,hu,hy⟩ := cover y
  let s := mapTriangle G.map u
  have hy' : G.act y ∈ convexHull ℝ (cornersOf s) := by rw [← G.hull]; exact ⟨y,hy,rfl⟩
  refine ⟨u,hu,?_⟩
  by_contra ne
  obtain ⟨m,h₁,h₂⟩ := ((tri t).and (tri s)).exists
  have h₁ := h₁.mpr ht
  have h₂ := h₂.mpr (incl u hu)
  exact Set.disjoint_left.mp (interior_avoids_closed (triangulation_disjoint _ h₁ h₂ (Ne.symm ne))
    (convex_convexHull ..) (triangle_interior_nonempty (triangle_shape _ h₂))) hx hy'

/-- The explicit nested Robinson plane is globally the dual of one
pentagrid, including its triangle ordering. -/
theorem robinson_is_pentagrid :
    ∃ (G : Similarity) (γ θ : Index → ℝ), (∑ j, γ j) = 0 ∧ (∑ j, θ j) = 0 ∧ Regular θ ∧
      mapTriangle G.map '' {t | Plane.InTiling t} = {t | ResolvedTriangle γ (θ-γ) t} := by
  choose g hg using fun n => robinson_patch_in_pentagrid (Plane.patch n)
    (fun t h => ⟨n,h⟩) regularOffset_no_triple regularOffset_sum
  have anchor : Plane.InTiling (Plane.supertile 0) := ⟨0,by simp [Plane.patch,iterations]⟩
  suffices hp : ∃ (G : Similarity) (γ θ : Index → ℝ), (∃ n, G.factor = (g n).factor ∧ G.mirror = (g n).mirror) ∧
      (∑ j, γ j) = 0 ∧ (∑ j, θ j) = 0 ∧ Regular θ ∧
      mapTriangle G.map '' {t | Plane.InTiling t} = {t | ResolvedTriangle γ (θ-γ) t} by
    obtain ⟨G,γ,θ,_,h⟩ := hp
    exact ⟨G,γ,θ,h⟩
  apply pentagrid_of_patch_placements (T := {t | Plane.InTiling t}) anchor _
    _ (fun _ => regularOffset_no_triple) (fun _ => regularOffset_sum) g
  · intro t ⟨n,hn⟩
    filter_upwards [eventually_ge_atTop n] with m hm
    apply hg
    induction hm with
    | refl => exact hn
    | step h ih => exact Plane.patch_nested _ ih
  · intro eq
    have he := congrArg point eq
    change (Plane.supertile 0).a = (Plane.supertile 0).b at he
    have h := (Plane.tile_shape anchor).2.1
    rw [he] at h
    simp [distanceSq] at h
    exact ((Plane.tile_shape anchor).1.ne' h.symm)
  · intro z
    obtain ⟨t,ht,hz⟩ := Plane.plane_covered (point z)
    exact ⟨t,ht,(hull_iff_contains (Plane.tile_shape ht) z).mpr hz⟩

end Gardner.Penrose.Inflation
