module
public import Gardner.PenroseMatching
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.LinearCombination

/-! An edge-to-edge walk with disjoint tile interiors goes once around a
vertex. Rays and angles are measured in the ten edge directions relative
to an arbitrary starting edge. -/

@[expose] public section
noncomputable section
namespace Gardner.Penrose.Matching

def turn : ℂ := -root^3

private theorem fifth : root^5 = 1 := primitive.pow_eq_one

private theorem rel : 1+root+root^2+root^3+root^4 = 0 := by
  simpa [Finset.sum_range_succ] using primitive.geom_sum_eq_zero (by decide : 1 < 5)

theorem turn_ten : turn^10 = 1 := by
  unfold turn; have := fifth; grind only

def Sector.ray (s : Sector) := s.1.point s.2.next - s.1.point s.2

theorem Sector.ray_ne (s : Sector) : s.ray ≠ 0 := by
  obtain ⟨⟨k,z,u,hu⟩,c⟩ := s
  have un : u ≠ 0 := by intro h; simp [h] at hu
  have hn : root ≠ 0 := primitive.ne_zero (by decide)
  cases k <;> cases c <;> simp [Sector.ray,Corner.next,Tile.point,Shape.slope,un,hn]

theorem Sector.turn_eq (s : Sector) :
    s.1.point s.2.prev - s.1.point s.2 = s.ray * turn^(s.1.shape.angle s.2) := by
  obtain ⟨⟨k,z,u,_⟩,c⟩ := s
  have := fifth
  cases k <;> cases c <;> simp [Sector.ray,Corner.next,Corner.prev,Tile.point,Shape.slope,
    turn, Shape.angle] <;> grind only

theorem Follows.ray {s r : Sector} (h : Follows s r) :
    r.ray = s.ray * turn^(s.1.shape.angle s.2) := by
  rw [← s.turn_eq]; exact congrArg₂ (· - ·) h.2.1.symm h.1.symm

theorem Tile.point_injective (t : Tile) : Function.Injective t.point := by
  obtain ⟨k,z,u,hu⟩ := t
  intro c d
  have hn : u ≠ 0 := by intro h; simp [h] at hu
  have := rel
  have := fifth
  cases k <;> cases c <;> cases d <;> simp [Tile.point,Shape.slope] <;> grind only

/-- Positive imaginary part on the interior directions of a half turn. -/
theorem turn_im_pos {n : Nat} (hn : 0 < n) (hlt : n < 5) : 0 < (turn^n).im := by
  have expr : turn = Complex.exp ((Real.pi / 5 : ℝ) * Complex.I) := by
    unfold turn root
    rw [← Complex.exp_nat_mul]
    have e : (3 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I / 5) =
        Real.pi * Complex.I + (Real.pi / 5 : ℝ) * Complex.I := by push_cast; ring
    rw [e,Complex.exp_add,Complex.exp_pi_mul_I]
    ring
  rw [expr,← Complex.exp_nat_mul]
  have e : (n : ℂ) * ((Real.pi / 5 : ℝ) * Complex.I) =
      ((n * (Real.pi / 5) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [e,Complex.exp_ofReal_mul_I_im]
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · have : (n : ℝ) < 5 := by exact_mod_cast hlt
    nlinarith [mul_pos (sub_pos.mpr this) Real.pi_pos]

theorem turn_ne_one {n : Nat} (hn : 0 < n) (hlt : n < 10) : turn^n ≠ 1 := by
  interval_cases n <;> unfold turn <;> have := fifth <;> have := rel <;> grind only

private theorem Sector.angle_bounds (s : Sector) :
    0 < s.1.shape.angle s.2 ∧ s.1.shape.angle s.2 < 5 := by
  obtain ⟨⟨k,_,_,_⟩,c⟩ := s
  cases k <;> cases c <;> norm_num [Shape.angle]

private theorem Sector.parallelogram (s : Sector) :
    s.1.point s.2 + s.ray + s.ray * turn^(s.1.shape.angle s.2) =
    s.1.point s.2.next.next := by
  rw [← s.turn_eq]; obtain ⟨t,c⟩ := s
  cases c <;> simp [Corner.next,Corner.prev,Tile.point,Sector.ray] <;> ring

private theorem Sector.box (s : Sector) {a b : ℝ} (ha : a ∈ Set.Icc 0 1)
    (hb : b ∈ Set.Icc 0 1) :
    s.1.point s.2 + (a : ℂ)*s.ray + (b : ℂ)*(s.ray*turn^(s.1.shape.angle s.2)) ∈
      s.1.region := by
  let C := s.1.region
  have cv : Convex ℝ C := convex_convexHull _ _
  have corner (c : Corner) : s.1.point c ∈ C := subset_convexHull _ _ ⟨c,rfl⟩
  let p := s.1.point s.2
  let u := s.ray
  let v := s.ray*turn^(s.1.shape.angle s.2)
  have p1 : p+u ∈ C := by simpa [p,u,Sector.ray] using corner s.2.next
  have p2 : p+v ∈ C := by simpa [p,v,← s.turn_eq] using corner s.2.prev
  have p3 : (p+v)+u ∈ C := by
    rw [add_right_comm]; exact s.parallelogram ▸ corner _
  have p4 := cv.add_smul_mem (corner s.2) p1 ha
  have p5 := cv.add_smul_mem p2 p3 ha
  change p+(a:ℂ)*u+(b:ℂ)*v ∈ C
  change p+(a:ℂ)*u ∈ C at p4
  change p+v+(a:ℂ)*u ∈ C at p5
  rw [add_right_comm] at p5
  exact cv.add_smul_mem p4 p5 hb

private theorem wedge_pos {k m : Nat} (hk : k < m) (hm : m < 5) :
    let d := turn^k + turn^(k+1)
    0 < d.im ∧ 0 < ((starRingEnd ℂ d) * turn^m).im := by
  have unit : starRingEnd ℂ turn * turn = 1 := by
    rw [Complex.conj_mul']
    simp [turn,norm_pow,primitive.norm'_eq_one (by decide)]
  have cancel (n : Nat) (hn : n ≤ m) :
      (starRingEnd ℂ (turn^n)) * turn^m = turn^(m-n) := by
    conv_lhs => rhs; rw [← Nat.add_sub_of_le hn]
    rw [pow_add, ← mul_assoc, map_pow, ← mul_pow, unit,one_pow,one_mul]
  have nonneg {n : Nat} (hlt : n < 5) : 0 ≤ (turn^n).im := by
    cases n with
    | zero => simp
    | succ n => exact (turn_im_pos (by omega) hlt).le
  simp only [Complex.add_im,map_add,add_mul,cancel k hk.le,cancel (k+1) hk]
  exact ⟨add_pos_of_nonneg_of_pos (nonneg (by omega)) (turn_im_pos (by omega) (by omega)),
    add_pos_of_pos_of_nonneg (turn_im_pos (by omega) (by omega)) (nonneg (by omega))⟩

open Filter Topology in
theorem Sector.wedge_inside (s : Sector) {k : Nat} (hk : k < s.1.shape.angle s.2) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      s.1.point s.2 + r * (s.ray * (turn^k + turn^(k+1))) ∈ interior s.1.region := by
  let p := s.1.point s.2
  let u := s.ray
  let v := turn^(s.1.shape.angle s.2)
  let d := turn^k + turn^(k+1)
  have un : u ≠ 0 := s.ray_ne
  have vi : 0 < v.im := turn_im_pos s.angle_bounds.1 s.angle_bounds.2
  let y (q : ℂ) : ℝ := q.im / v.im
  let x (q : ℂ) : ℝ := q.re - y q * v.re
  let q (z : ℂ) := (z-p)/u
  have repr (z : ℂ) : z = p + (x (q z) : ℂ)*u + (y (q z) : ℂ)*(u*v) := by
    have h : q z = (x (q z) : ℂ) + (y (q z) : ℂ) * v := by
      apply Complex.ext <;> simp [x,y,Complex.mul_im,Complex.mul_re,vi.ne']
    have eqn : q z * u = z-p := div_mul_cancel₀ _ un
    rw [h] at eqn; linear_combination -eqn
  let O := {z : ℂ | x (q z) ∈ Set.Ioo 0 1 ∧ y (q z) ∈ Set.Ioo 0 1}
  have openSet : IsOpen O := by
    have cx : Continuous (fun z => x (q z)) := by dsimp [x,q,y]; fun_prop
    have cy : Continuous (fun z => y (q z)) := by dsimp [q,y]; fun_prop
    exact (isOpen_Ioo.preimage cx).inter (isOpen_Ioo.preimage cy)
  have inc : O ⊆ s.1.region := by
    intro z hz
    rw [repr z]
    exact s.box ⟨hz.1.1.le,hz.1.2.le⟩ ⟨hz.2.1.le,hz.2.2.le⟩
  have wp := wedge_pos hk s.angle_bounds.2
  have yd : 0 < y d := div_pos wp.1 vi
  have xd : 0 < x d := by
    have h : 0 < ((starRingEnd ℂ d)*v).im := wp.2
    simp only [Complex.mul_im,Complex.conj_im,Complex.conj_re] at h
    dsimp [x,y]
    apply (mul_pos_iff_of_pos_right vi).mp
    field_simp [vi.ne']; linarith
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (show 0 < 1/x d by positivity)),
    nhdsWithin_le_nhds (Iio_mem_nhds (show 0 < 1/y d by positivity))] with r (hr : 0 < r) hx hy
  apply interior_maximal inc openSet
  change x (q (p+r*(u*d))) ∈ Set.Ioo 0 1 ∧ y (q (p+r*(u*d))) ∈ Set.Ioo 0 1
  have eqn : q (p+r*(u*d)) = r*d := by
    apply (div_eq_iff un).mpr; ring
  rw [eqn]
  have sx : x (r*d) = r*x d := by simp [x,y,Complex.mul_im,Complex.mul_re]; ring
  have sy : y (r*d) = r*y d := by simp [y,Complex.mul_im]; ring
  exact ⟨sx ▸ ⟨mul_pos hr xd,(lt_div_iff₀ xd).mp hx⟩,
    sy ▸ ⟨mul_pos hr yd,(lt_div_iff₀ yd).mp hy⟩⟩

open Filter Topology in
private theorem same_sector {T : Set Tile}
    (sep : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → Disjoint (interior s.region) (interior t.region))
    {s r : Sector} (hs : s.1 ∈ T) (hr : r.1 ∈ T) (vertex : s.1.point s.2 = r.1.point r.2)
    {i j : Nat} (hi : i < s.1.shape.angle s.2) (hj : j < r.1.shape.angle r.2)
    (ray : s.ray * turn^i = r.ray * turn^j) : s = r := by
  have w : s.ray*(turn^i+turn^(i+1)) = r.ray*(turn^j+turn^(j+1)) := by
    simp only [pow_succ, mul_add, ← mul_assoc, ray]
  obtain ⟨e,ha,hb⟩ := ((s.wedge_inside hi).and (r.wedge_inside hj)).exists
  rw [vertex, w] at ha
  have eq : s.1 = r.1 := by
    by_contra ne
    exact Set.disjoint_left.mp (sep _ hs _ hr ne) ha hb
  apply Prod.ext eq
  exact r.1.point_injective (eq ▸ vertex)

theorem same_edge_sector {T : Set Tile}
    (sep : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → Disjoint (interior s.region) (interior t.region))
    {s r : Sector} (hs : s.1 ∈ T) (hr : r.1 ∈ T) (vertex : s.1.point s.2 = r.1.point r.2)
    (finish : s.1.point s.2.next = r.1.point r.2.next) : s = r :=
  same_sector sep hs hr vertex s.angle_bounds.1 r.angle_bounds.1 (by simp [Sector.ray,vertex,finish])

/-- Paired boundary edges and disjoint interiors imply that the incident
rhombs at each corner close up after exactly ten angular units. -/
theorem fan_of_edge_mates {T : Set Tile}
    (sep : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → Disjoint (interior s.region) (interior t.region))
    (mates : ∀ s : Sector, s.1 ∈ T → ∃ r : Sector, r.1 ∈ T ∧ Pasted s r)
    (f : Sector) (hf : f.1 ∈ T) :
    ∃ rest, Fan T f f (10-f.1.shape.angle f.2) rest := by
  have walk (n : Nat) (last : Sector) (hl : last.1 ∈ T) (hn : n < 10)
      (vp : f.1.point f.2 = last.1.point last.2)
      (dir : last.ray*turn^(last.1.shape.angle last.2) = f.ray*turn^(10-n)) :
      ∃ rest, Fan T f last n rest := by
    induction n using Nat.strong_induction_on generalizing last with
    | ind n ih =>
      obtain ⟨r,hr,p⟩ := mates (last.1,last.2.prev) hl
      have adj : Follows last r := by
        obtain ⟨a,b,c⟩ := p
        exact ⟨by simpa using b, a, by simpa using congrArg Neg.neg c⟩
      have hv := vp.trans adj.1
      have d := adj.ray.trans dir
      have full : r.ray * turn^n = f.ray := by
        rw [d,mul_assoc,← pow_add,Nat.sub_add_cancel hn.le,turn_ten,mul_one]
      by_cases over : n < r.1.shape.angle r.2
      · have e : f = r := same_sector sep hf hr hv f.angle_bounds.1 over (by simpa using full.symm)
        subst r
        have z : n = 0 := by
          by_contra nz
          apply turn_ne_one (Nat.pos_of_ne_zero nz) hn
          exact mul_left_cancel₀ f.ray_ne (by simpa using full)
        subst n
        exact ⟨[], Fan.close adj⟩
      · have pos := r.angle_bounds.1
        obtain ⟨tail,proof⟩ := ih (n-r.1.shape.angle r.2) (by omega) r hr (by omega) hv
          (by rw [d,mul_assoc,← pow_add]; congr 2; omega)
        exact ⟨r::tail,by convert Fan.add hr adj proof using 2; omega⟩
  have w := f.angle_bounds
  apply walk _ f hf (by omega) rfl
  congr 2; omega

end Gardner.Penrose.Matching
