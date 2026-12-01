module
public import Gardner.PenroseReindex

/-! Every finite marked patch can be transferred between arbitrary resolved pentagrids. -/
@[expose] public section
noncomputable section
namespace Gardner.Penrose.Inflation
open Set Gardner.Robinson Bridge Filter Topology

/-- Changes made by moving the grid origin and reindexing its five line families. -/
def gridShifts : AddSubgroup (Index → ℝ) where
  carrier := {f | ∃ (z : ℂ) (m : Labels), (∑ j, m j) = 0 ∧ ∀ j, f j = projection z j + m j}
  zero_mem' := ⟨0,0,by simp,by simp [projection]⟩
  add_mem' := by
    rintro _ _ ⟨z,m,hm,e⟩ ⟨w,n,hn,h⟩
    exact ⟨z+w,m+n,by simp [Finset.sum_add_distrib,hm,hn],fun j => by
      simp [e,h,projection,add_mul]; ring⟩
  neg_mem' := by
    rintro _ ⟨z,m,hm,e⟩
    exact ⟨-z,-m,by simp [hm],fun j => by simp [e,projection]; ring⟩

private theorem golden_shift (k : Labels) (hk : ∑ j, k j = 0) (a b : ℤ) :
    (fun j => ((a : ℝ)+ratio*b)*k j) ∈ gridShifts := by
  let v (j : Index) := (k j : ℝ)
  have hv : ∑ j, v j = 0 := by dsimp [v]; exact_mod_cast hk
  have disc (j : Index) : discrepancy (fun _ => 0) j =
      discrepancy (fun l => triple v l + ratio*v l) j := by
    have e := discrepancy_triple hv j
    unfold discrepancy at *; linear_combination -e
  obtain ⟨z,hz⟩ := projection_of_discrepancy disc
  let m (j : Index) := a*k j - b*triple k j
  refine ⟨(b : ℂ)*z,m,?_,fun j => ?_⟩
  · simp [m,Finset.sum_sub_distrib,← Finset.mul_sum,sum_triple,hk]
  · have h := hz j
    simp only [zero_add] at h
    have ez : projection ((b : ℂ)*z) j = (b : ℝ)*projection z j := by
      simp [projection,mul_assoc,Complex.mul_re]
    rw [ez,← h]; simp [m,triple,v]; ring

/-- The group of changes of origin and balanced integer shifts is dense
in the four-dimensional balanced hyperplane. -/
theorem balanced_mem_closure_gridShifts {f : Index → ℝ} (hf : ∑ j, f j = 0) :
    f ∈ closure (gridShifts : Set (Index → ℝ)) := by
  obtain ⟨z,hz⟩ := Frame.realize 0 (f 0) (f 1)
  let v (j : Index) := f j - projection z j
  have a : v 0=0 := sub_eq_zero.mpr (hz 0).symm
  have b : v 1=0 := sub_eq_zero.mpr (hz 1).symm
  have sum : ∑ j, v j = 0 := by simp [v,Finset.sum_sub_distrib,sum_projection,hf]
  have c : v 4 = -(v 2+v 3) := by
    simp [Fin.sum_univ_succ,a,b] at sum; linarith
  let X : Labels := ![0,0,1,0,-1]
  let Y : Labels := ![0,0,0,1,-1]
  let F (p : ℝ × ℝ) (j : Index) := projection z j + p.1*X j + p.2*Y j
  have cont : Continuous F := continuous_pi fun j => by dsimp [F]; fun_prop
  have repr : F (v 2,v 3) = f := by
    funext j
    suffices h : (v 2)*(X j : ℝ)+(v 3)*(Y j : ℝ) = v j by dsimp [F,v] at *; linarith
    fin_cases j <;> simp [X,Y,a,b,c,add_comm]
  rw [← repr]
  refine closure_mono ?_ (image_closure_subset_closure_image cont ⟨_,dense_golden_integers.prod dense_golden_integers (v 2,v 3),rfl⟩)
  -- The approximating phases have balanced integral lifts.
  rintro _ ⟨⟨x,y⟩,⟨⟨a,b,rfl⟩,c,d,rfl⟩,rfl⟩
  have translated : (projection z) ∈ gridShifts := ⟨z,0,by simp,by simp⟩
  exact gridShifts.add_mem (gridShifts.add_mem translated (golden_shift X (by decide) a b))
    (golden_shift Y (by decide) c d)

/-- With common axes, a single translation takes any finite set of marked
rhombs of one resolved grid into any other resolved grid. -/
theorem parameter_patch_transfer (p q : GridParameter) (P : Finset Matching.Tile)
    (hp : ∀ r ∈ P, r ∈ p.rhombs) :
    ∃ m : Labels, (∑ j, m j) = 0 ∧ ∀ r ∈ P, r.place 1 (evalLabel 0 m) (by simp) ∈ q.rhombs := by
  classical
  choose hand i k t u s cross tile using fun r : P =>
    (show ∃ b, ResolvedTriangle p.offset p.velocity (Matching.asHalf r.val b) from hp r.val r.property)
  obtain ⟨ε,conv,reg⟩ := regular_phase_sequence p.balanced p.endpoint_balanced p.regular
  obtain ⟨n,hn⟩ := (eventually_all.mpr fun r : P =>
    (conv.eventually (crosses_along_ray p.offset p.velocity (i r) (k r) (t r) (u r))).mono
      (fun n h => h.mpr (cross r))).exists
  let f := phase p.offset p.endpoint (ε n) - q.offset
  have bal : ∑ j, f j=0 := by simp [f,Finset.sum_sub_distrib,phase_balanced p.balanced p.endpoint_balanced,q.balanced]
  have nh (r : P) (l : Index) : ∀ᶠ e : Index → ℝ in 𝓝 f, l ≠ 0 → l ≠ step (t r) →
      crossingGap (q.offset+e) (i r) (k r) (t r) l ∈ Ioo 0 1 := by
    by_cases dead : l = 0 ∨ l = step (t r)
    · exact Eventually.of_forall fun _ a b => (dead.elim a b).elim
    have h := ((crosses_iff_gaps ..).mp (hn r)).2 l (by tauto) (by tauto)
    have atf : q.offset+f = phase p.offset p.endpoint (ε n) := add_sub_cancel _ _
    have cont : Continuous (fun e : Index → ℝ => crossingGap (q.offset+e) (i r) (k r) (t r) l) := by
      cases et : t r <;> fin_cases l <;> simp [crossingGap,interpolate] <;> fun_prop
    apply ((cont.continuousAt.eventually (isOpen_Ioo.mem_nhds (atf ▸ h : crossingGap (q.offset+f) _ _ _ _ ∈ Ioo 0 1)))).mono
    exact fun _ h _ _ => h
  have all := eventually_all.mpr fun r => eventually_all.mpr (nh r)
  obtain ⟨e,good,⟨z,m,hm,he⟩⟩ := mem_closure_iff_nhds.mp (balanced_mem_closure_gridShifts bal) _ all
  refine ⟨-m,by simp [hm],?_⟩
  intro r hr
  let j : P := ⟨r,hr⟩
  refine ⟨hand j,i j,k j+rotate (-m) (i j),t j,u j,s j,⟨?_,?_⟩,?_⟩
  · simp [Finset.sum_add_distrib,sum_rotate,hm,(cross j).1]
  · intro l h₀ hs
    have g := reindexed_gap (q.offset+e) (-z) (-m) (i j) (k j) (t j) l
    have eq : (fun a => (q.offset+e) a + projection (-z) a + ((-m) a : ℝ)) = q.offset := by
      funext a; simp [he,projection]; ring
    rw [eq] at g
    have h := good j l h₀ hs
    exact ⟨Or.inl (g ▸ h.1),Or.inl (g ▸ h.2)⟩
  · rw [shifted_half,shift_crossing,← tile j]

end Gardner.Penrose.Inflation

namespace Gardner.Penrose.Matching
open Inflation Set

/-- Every whole-plane arrow-matched P3 tiling contains a congruent copy
of every finite patch of every other one, with one direct isometry
preserving every arrow in the patch. -/
theorem all_tilings_share_patches {T U : Set Tile} (vT : IsTiling T) (vU : IsTiling U)
    (P : Finset Tile) (hp : ∀ r ∈ P, r ∈ T) :
    ∃ (u z : ℂ) (un : ‖u‖=1), ∀ r ∈ P, r.place u z un ∈ U := by
  classical
  obtain ⟨a,b,ha,γ,θ,hγ,hθ,reg,A⟩ := de_bruijn_converse vT
  obtain ⟨c,d,hc,δ,τ,hδ,hτ,reg',B⟩ := de_bruijn_converse vU
  let p : GridParameter := ⟨γ,θ,hγ,hθ,reg⟩
  let q : GridParameter := ⟨δ,τ,hδ,hτ,reg'⟩
  obtain ⟨m,_,inc⟩ := parameter_patch_transfer p q (P.image (Tile.place a b ha)) (by
    intro t ht
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp ht
    change _ ∈ resolvedRhombs γ (θ-γ)
    rw [← A]; exact Set.mem_image_of_mem _ (hp r hr))
  have cn : c ≠ 0 := by intro h; simp [h] at hc
  refine ⟨c⁻¹*a,c⁻¹*(b+evalLabel 0 m-d),by simp [ha,hc],?_⟩
  intro r hr
  obtain ⟨s,hs,e⟩ := (show (r.place a b ha).place 1 (evalLabel 0 m) (by simp) ∈ Tile.place c d hc '' U from
    by rw [B]; exact inc _ (Finset.mem_image_of_mem _ hr))
  suffices eq : r.place (c⁻¹*a) (c⁻¹*(b+evalLabel 0 m-d)) (by simp [ha,hc]) = s by rwa [eq]
  have sh := congrArg Tile.shape e
  have orig := congrArg Tile.origin e
  have head := congrArg Tile.heading e
  cases r; cases s
  simp only [Tile.place,one_mul,Tile.mk.injEq] at *
  refine ⟨sh.symm,?_,?_⟩ <;> field_simp <;> first | linear_combination -orig | linear_combination -head

end Gardner.Penrose.Matching
