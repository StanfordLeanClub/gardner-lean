module
public import Gardner.PenroseParameters
public import Gardner.PenroseRepetitivity

/-! Balanced integer shifts act on the dual by the corresponding physical translation. -/
@[expose] public section
noncomputable section
namespace Gardner.Penrose.Inflation
open Set Gardner.Robinson Bridge

theorem reindexed_gap (γ : Index → ℝ) (z : ℂ) (m : Labels) (i : Index) (k : Labels)
    (t : Bool) (l : Index) :
    crossingGap (fun j => γ j + projection z j + m j) i (k+rotate m i) t l =
      crossingGap γ i k t l := by
  have e := lineValue_gauge (γ := γ) (δ := fun j => γ j + projection z j) (z := z) (fun _ => rfl) i t (k 0) (k (step t)) l
  simp only [gap_eq_label_sub,lineValue,Pi.add_apply,rotate,Int.cast_add,add_zero]
  unfold lineValue at e
  simp only [show ∀ x y w : ℝ, x+w-(y+w) = x-y from fun x y w => by ring]
  linarith

theorem shifted_half (z : ℂ) (r : Matching.Tile) (b : Bool) :
    Matching.asHalf (r.place 1 z (by simp)) b = Plane.shifted (Matching.asHalf r b) (point z) := by
  have e := Matching.placed_half (g := ⟨false,1,one_ne_zero,z⟩) rfl (by simp) r b
  rw [e]; cases h : Matching.asHalf r b with | mk tri kind => cases tri; simp [Similarity.map,mapTriangle,reflect,Plane.shifted,point,coord]; exact ⟨rfl,rfl,rfl⟩

def GridParameter.shift (p : GridParameter) (m : Labels) (hm : ∑ j, m j=0) : GridParameter where
  offset j := p.offset j + m j
  endpoint j := p.endpoint j + m j
  balanced := by simp [Finset.sum_add_distrib,← Int.cast_sum,hm,p.balanced]
  endpoint_balanced := by simp [Finset.sum_add_distrib,← Int.cast_sum,hm,p.endpoint_balanced]
  regular := by
    intro z i j l ij jl li ⟨a,b,c⟩
    have back (k : Index) (on : OnLine (fun j => p.endpoint j + m j) z k) : OnLine p.endpoint z k := by
      let n := address (fun j => p.endpoint j + m j) z k
      have x : projection z k + (p.endpoint k + m k) = n := on
      have h : projection z k + p.endpoint k = ((n-m k : ℤ) : ℝ) := by push_cast; linarith
      simp [OnLine,address,h]
    exact p.regular z i j l ij jl li ⟨back i a,back j b,back l c⟩

theorem shift_crosses_iff (p : GridParameter) (m : Labels) (hm : ∑ j, m j=0)
    (i : Index) (k : Labels) (t u : Bool) :
    ResolvedCrosses (p.shift m hm).offset (p.shift m hm).velocity i (k+rotate m i) t u ↔
    ResolvedCrosses p.offset p.velocity i k t u := by
  have vel : (p.shift m hm).velocity = p.velocity := by
    funext j; simp [GridParameter.velocity,GridParameter.shift]
  have gap (l : Index) := reindexed_gap p.offset 0 m i k t l
  simp only [projection,zero_mul,Complex.zero_re,add_zero] at gap
  rw [vel]
  simp only [ResolvedCrosses,GridParameter.shift,gap,Pi.add_apply,Finset.sum_add_distrib,
    sum_rotate,hm,add_zero]

theorem shift_rhombs (p : GridParameter) (m : Labels) (hm : ∑ j, m j = 0) :
    (p.shift m hm).rhombs = Matching.Tile.place 1 (evalLabel 0 m) (by simp) '' p.rhombs := by
  let z := evalLabel 0 m
  have memb (r : Matching.Tile) : r.place 1 z (by simp) ∈ (p.shift m hm).rhombs ↔ r ∈ p.rhombs := by
    apply exists_congr
    intro b
    simp only [shifted_half]
    constructor
    · rintro ⟨i,k,t,u,s,h,e⟩
      let n := k-rotate m i
      have kn : n+rotate m i = k := sub_add_cancel ..
      rw [← kn] at h e
      have eq := congrArg (fun t : Tile => Plane.shifted t (point (-z))) (e.trans (shift_crossing ..))
      refine ⟨i,n,t,u,s,(shift_crosses_iff ..).mp h,?_⟩
      cases h₁ : Matching.asHalf r b; cases h₂ : crossingTile i n t u s
      rename_i A u B v
      cases A; cases B
      simpa [h₁,h₂,Plane.shifted,z,point] using eq
    · rintro ⟨i,k,t,u,s,h,e⟩
      exact ⟨i,k+rotate m i,t,u,s,(shift_crosses_iff ..).mpr h,by rw [e,shift_crossing]⟩
  ext r
  constructor
  · intro h
    let s := r.place 1 (-z) (by simp)
    have eq : s.place 1 z (by simp) = r := by cases r; simp [s,Matching.Tile.place]
    exact ⟨s,(memb s).mp (eq ▸ h),eq⟩
  · rintro ⟨s,h,rfl⟩; exact (memb s).mpr h

end Gardner.Penrose.Inflation
