module
public import Gardner.PenroseInflationRealization
public import Gardner.PenrosePlane

/-! Stability of a finite patch under small perturbations of the five strip coordinates. -/
@[expose] public section
noncomputable section
namespace Gardner.Penrose.Inflation
open Set Filter Gardner.Penrose.Bridge Gardner.Robinson
open scoped Topology

def errorVector (v : ℂ) (m : Labels) : Index → ℝ := fun j => (m j : ℝ) - projection v j

private theorem stable_cross {γ i k thin upper} (h : Crosses γ i k thin upper) :
    ∀ᶠ e : Index → ℝ in 𝓝 0, ∀ v m, e = errorVector v m → (∑ j, m j) = 0 →
      Crosses γ i (k + rotate m i) thin upper := by
  obtain ⟨sum,z,h0,hs,strict⟩ := h
  let adj (e : Index → ℝ) (l : Index) :=
    stripGap γ i k z l + e (i+l) - interpolate ratio thin (e i) (e (i+step thin)) l
  have cont (l : Index) : Continuous (fun e => adj e l) := by
    cases thin <;> fin_cases l <;> dsimp [adj,interpolate] <;> fun_prop
  have at0 (l : Index) : adj 0 l = stripGap γ i k z l := by
    cases thin <;> fin_cases l <;> simp [adj,interpolate]
  have free (l : Index) : ∀ᶠ e : Index → ℝ in 𝓝 0, l ≠ 0 → l ≠ step thin →
      0 < adj e l ∧ adj e l < 1 := by
    by_cases hl : l = 0 ∨ l = step thin
    · exact Eventually.of_forall (by rintro _ a b; tauto)
    have b := strict l (fun a => hl (Or.inl a)) (fun b => hl (Or.inr b))
    have near := (cont l).continuousAt.eventually (isOpen_Ioo.mem_nhds
      (show adj 0 l ∈ Ioo 0 1 by simpa only [mem_Ioo,at0] using b))
    exact near.mono (fun _ h _ _ => h)
  filter_upwards [Filter.eventually_all.mpr free] with e nearby
  rintro v m rfl hm
  let E := errorVector v m
  obtain ⟨q,hq⟩ := realize_interp i thin (E i) (E (i+step thin))
  have walls := interp_wall thin (E i) (E (i+step thin))
  have gaps (l : Index) :
      stripGap γ i (k+rotate m i) (z+v+q) l = adj E l := by
    dsimp only [stripGap,Pi.add_apply,rotate,adj]
    have add (a b : ℂ) (j : Index) : projection (a+b) j = projection a j + projection b j := by
      simp [projection,add_mul]
    rw [add,add,hq]
    simp [E,errorVector,Int.cast_add]
    ring
  refine ⟨by simp only [Pi.add_apply,Finset.sum_add_distrib,sum,sum_rotate,hm,add_zero],z+v+q,?_,?_,?_⟩
  · rw [gaps]; simp [adj,h0,walls.1]
  · rw [gaps]; simp [adj,hs,walls.2]
  · intro l hl hl'; rw [gaps]; exact nearby l hl hl'

private theorem shift_crossing (base : Index) (k m : Labels) (thin upper second : Bool) :
    crossingTile base (k + rotate m base) thin upper second =
    Plane.shifted (crossingTile base k thin upper second) (point (evalLabel 0 m)) := by
  have rot : evalLabel base (rotate m base) = evalLabel 0 m := by
    simpa [rotate,evalLabel] using sum_rotate (fun j => (m j : ℂ) * direction j) base
  have point_add (z w : ℂ) : point (z+w) = point z + point w := rfl
  simp [crossingTile,realizeCorners,Plane.shifted,evalLabel_add,rot,point_add,
    add_right_comm]

theorem stable_patch {γ} (regular : Regular γ) (balanced : ∑ j, γ j = 0) (P : List Tile)
    (hp : ∀ t ∈ P, InTriangulation regular t) :
    ∃ ε > (0 : ℝ), ∀ v m, dist (errorVector v m) 0 < ε → (∑ j, m j) = 0 →
      ∀ t ∈ P, InTriangulation regular (Plane.shifted t (point (evalLabel 0 m))) := by
  have stable : ∀ᶠ e : Index → ℝ in 𝓝 0, ∀ v m, e = errorVector v m → (∑ j, m j) = 0 →
      ∀ t ∈ P, InTriangulation regular (Plane.shifted t (point (evalLabel 0 m))) := by
    induction P with
    | nil => simp
    | cons t ts ih =>
      obtain ⟨i,k,thin,upper,second,ck,rfl⟩ := (mem_iff_crossing regular balanced t).mp
        (hp _ (List.mem_cons_self ..))
      filter_upwards [stable_cross ck, ih (fun t h => hp t (List.mem_cons_of_mem _ h))] with e head tail
      intro v m eq hm u hu
      rcases List.mem_cons.mp hu with rfl|mem
      · rw [← shift_crossing]
        exact crossing_mem regular (head v m eq hm) _
      · exact tail v m eq hm u mem
  obtain ⟨ε,pos,ball⟩ := Metric.mem_nhds_iff.mp stable
  exact ⟨ε,pos,fun v m near hm => ball near v m rfl hm⟩

end Gardner.Penrose.Inflation
