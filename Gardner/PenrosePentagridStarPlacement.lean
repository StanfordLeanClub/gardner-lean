module
public import Gardner.PenrosePentagridStars
public import Gardner.PenrosePatchSimilarity
public import Gardner.PenroseMatchingReassembly
public import Gardner.PenroseInflationRealization

/-! Place a full geometric vertex star, including its arrow markings, at
the pentagrid vertex supplied by the finite classification. -/
@[expose] public section
noncomputable section
namespace Gardner.Penrose.Matching.Star
open Gardner.Robinson Inflation Bridge

private def Address.heading (a : Address) : ℂ :=
  if a.thin then (if a.upper then 1 else -1) * direction (a.axis+step a.thin)
  else (if a.upper then -1 else 1) * direction a.axis

private def Address.tile (a : Address) (v : Labels) : Matching.Tile :=
  let low := evalLabel a.axis (a.labels v)
  let u := direction a.axis
  let w := direction (a.axis+step a.thin)
  let origin := if a.thin then low + (if a.upper then u else w)
    else if a.upper then low+u+w else low
  ⟨a.wedge.1,origin,a.heading,by
    simp only [Address.heading]; split <;> split <;>
      simp [direction,norm_pow,primitive.norm'_eq_one (by decide)]⟩

private theorem slope_thin (i : Index) :
    direction (i+2)*Shape.thin.slope = -direction i := by
  have hw := direction_step i true
  simp [step] at hw
  rw [hw,Shape.slope]
  have five := primitive.pow_eq_one
  grind only

private theorem Address.center (a : Address) (v : Labels) :
    (a.tile v).point a.wedge.2 = evalLabel 0 v := by
  have lo : evalLabel a.axis (a.labels v) = evalLabel 0 v - evalLabel 0 a.cornerOffset := by
    rw [← evalLabel_sub]; exact (by simpa [Address.labels] using eval_rotate 0 a.axis (v-a.cornerOffset))
  obtain ⟨⟨k,c⟩,i,b⟩ := a
  have thick := direction_step i false
  simp [step] at thick
  have thin := slope_thin i
  unfold Shape.slope at thin
  cases k <;> cases b <;> cases c <;>
    simp [Address.tile,lo,Address.heading,Address.thin,Address.cornerOffset,Tile.point,step,
      evalLabel_add,evalLabel_zero,evalLabel_basis,Shape.slope,← thick] <;> grind only

private theorem Address.halves (a : Address) (v : Labels) (b : Bool)
    (hit : Crosses regularOffset a.axis (a.labels v) a.thin a.upper) :
    InTriangulation regularOffset_no_triple (asHalf (a.tile v) b) := by
  have eq : asHalf (a.tile v) b =
      crossingTile a.axis (a.labels v) a.thin a.upper (b.xor (a.thin.xor a.upper)) := by
    rw [canonical_tile]
    obtain ⟨⟨k,c⟩,i,u⟩ := a
    have thick := direction_step i false
    simp [step] at thick
    cases k <;> cases b <;> cases u <;>
      simp [asHalf,Half.triangle,Half.kind,Half.a,Half.b,Half.c,apex,Address.tile,Address.heading,
        Address.thin,Tile.point,step,Shape.slope,← thick] <;>
      repeat' first | apply And.intro | apply congrArg point
    all_goals have := slope_thin i; unfold Shape.slope at this; grind only
  rw [eq]; exact crossing_mem _ hit _

theorem turn_sq : turn^2 = root := by
  have := primitive.pow_eq_one; unfold turn; grind only

theorem turn_five : turn^5 = -1 := by
  have := primitive.pow_eq_one; unfold turn; grind only

private def sideIndex (w : Wedge) : ℕ :=
  let a := if w.1 = .thin then 1 else 2
  match w.2 with | .sw => 0 | .se => a | .ne => 5 | .nw => 5+a

private theorem ray_eq (s : Sector) : s.ray = s.1.heading * turn^(sideIndex s.wedge) := by
  obtain ⟨⟨k,z,h,un⟩,c⟩ := s
  have thin : Shape.thin.slope = turn := rfl
  have thick : Shape.thick.slope = turn^2 := turn_sq.symm
  have t5 := turn_five
  cases k <;> cases c <;> simp [Sector.ray,Sector.wedge,sideIndex,Tile.point,Corner.next,
    thin,thick] <;> grind only

theorem norm_turn : ‖turn‖ = 1 := by simp [turn,norm_pow,primitive.norm'_eq_one (by decide)]

theorem norm_ray (s : Sector) : ‖s.ray‖ = 1 := by simp [ray_eq,s.1.unit,norm_pow,norm_turn]

private theorem Address.ray (a : Address) (v : Labels) :
    Sector.ray (a.tile v,a.wedge.2) = turn^a.rayIndex.val := by
  rw [ray_eq]
  change a.heading * turn^(sideIndex a.wedge) = _
  have axis (i : Index) : direction i = turn^(2*i.val) := by rw [pow_mul,turn_sq,direction]
  obtain ⟨⟨k,c⟩,i,b⟩ := a
  change _ = turn^(_ % 10)
  rw [← pow_eq_pow_mod _ turn_ten]
  have thick := direction_step i true
  simp [step] at thick
  have t5 := turn_five
  have t2 := turn_sq
  cases k <;> cases b <;> cases c <;>
    simp [Address.heading,Address.thin,step,thick,axis,sideIndex,pow_add,turn_five,
      show turn^4 = root^2 by rw [← turn_sq,← pow_mul]] <;> grind only

private theorem transport {s r : Sector} (wedge : s.wedge = r.wedge)
    (f o : ℂ) (p : f*s.1.point s.2+o = r.1.point r.2) (ray : f*s.ray = r.ray) :
    ∀ c, f*s.1.point c+o = r.1.point c := by
  obtain ⟨⟨k,z,h,h₁⟩,c⟩ := s
  obtain ⟨⟨l,w,u,h₂⟩,d⟩ := r
  change (k,c) = (l,d) at wedge
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj wedge
  rw [ray_eq,ray_eq,← mul_assoc] at ray
  have hn : turn ≠ 0 := by simp [turn,primitive.ne_zero (by decide : 5 ≠ 0)]
  have head := mul_right_cancel₀ (pow_ne_zero (sideIndex (k,c)) hn) ray
  change f*h=u at head
  intro j
  cases c <;> cases j <;> simp [Tile.point,mul_add,← mul_assoc,head] at p ⊢ <;> linear_combination p

private theorem match_halves {s : Sector} {a : Address} {v : Labels} {f o : ℂ} (nz : f ≠ 0)
    (w : s.wedge = a.wedge) (p : f*s.1.point s.2+o = evalLabel 0 v)
    (ray : f*s.ray = turn^a.rayIndex.val) (hit : Crosses regularOffset a.axis (a.labels v) a.thin a.upper)
    (b : Bool) : InTriangulation regularOffset_no_triple
      (mapTriangle (Similarity.mk false f nz o).map (asHalf s.1 b)) := by
  have all := transport (r := (a.tile v,a.wedge.2)) w f o (p.trans (a.center v).symm)
    (ray.trans (a.ray v).symm)
  have eq : mapTriangle (Similarity.mk false f nz o).map (asHalf s.1 b) = asHalf (a.tile v) b := by
    have shape := congrArg Prod.fst w
    change s.1.shape = (a.tile v).shape at shape
    simp [mapTriangle,asHalf,Half.triangle,Half.kind,Half.a,Half.b,Half.c,Similarity.map,
      reflect,coord_point,shape,all]
    exact ⟨⟨rfl,rfl⟩,rfl⟩
  rw [eq]; exact a.halves v b hit

/-- A single direct isometry sends every ordered half in an entire star
of an arbitrary matched tiling to the explicit balanced regular grid. -/
theorem vertex_star_in_pentagrid {T : Set Matching.Tile} (valid : IsTiling T) {s : Sector}
    (hs : s.1 ∈ T) {rest} (fan : Fan T s s (10-s.1.shape.angle s.2) rest) :
    ∃ g : Similarity, g.mirror = false ∧ ‖g.factor‖ = 1 ∧ ∀ p ∈ s::rest, ∀ b,
      InTriangulation regularOffset_no_triple (mapTriangle g.map (asHalf p.1 b)) := by
  obtain ⟨v,r,A,wedges,align,cross⟩ := fan_crossings valid hs fan
  let f := turn^r.val/s.ray
  have un : ‖f‖ = 1 := by simp [f,norm_pow,norm_turn,norm_ray]
  have nz : f ≠ 0 := by intro h; simp [h] at un
  let o := evalLabel 0 v-f*s.1.point s.2
  refine ⟨⟨false,f,nz,o⟩,rfl,un,?_⟩
  generalize eqn : 10-s.1.shape.angle s.2 = n at fan
  have walk {last n rest} (h : Fan T s last n rest) (d : Fin 10) (L : List Address)
      (mapL : L.map Address.wedge = (last::rest).map Sector.wedge) (al : aligned d L = true)
      (hits : ∀ a ∈ L, Crosses regularOffset a.axis (a.labels v) a.thin a.upper)
      (pointL : f*last.1.point last.2+o = evalLabel 0 v) (rayL : f*last.ray = turn^d.val) :
      ∀ p ∈ last::rest, ∀ b, InTriangulation regularOffset_no_triple
        (mapTriangle (Similarity.mk false f nz o).map (asHalf p.1 b)) := by
    induction h generalizing d L with
    | close adj =>
      obtain ⟨a,L,rfl⟩ := List.exists_cons_of_ne_nil (l := L) (by rintro rfl; simp at mapL)
      simp [aligned] at al
      simp at mapL
      rintro p hp b; obtain rfl := List.mem_singleton.mp hp
      exact match_halves nz mapL.1.symm pointL (al.1 ▸ rayL) (hits a (by simp)) b
    | @add last next n tail hn adj sub ih =>
      obtain ⟨a,L,rfl⟩ := List.exists_cons_of_ne_nil (l := L) (by rintro rfl; simp at mapL)
      simp only [List.map_cons,List.cons.injEq] at mapL
      simp only [aligned,Bool.and_eq_true,beq_iff_eq] at al
      intro p hp b
      rcases List.mem_cons.mp hp with rfl|hp
      · exact match_halves nz mapL.1.symm pointL (al.1 ▸ rayL) (hits a (by simp)) b
      · apply ih _ _ mapL.2 al.2 (fun a ha => hits _ (List.mem_cons_of_mem _ ha)) _ _ p hp b
        · simpa only [← adj.1] using pointL
        · rw [adj.ray,← mul_assoc,rayL,← pow_add]
          have eq := congrArg (fun w : Wedge => w.1.angle w.2) mapL.1
          change a.wedge.1.angle a.wedge.2 = last.1.shape.angle last.2 at eq
          rw [← eq]
          simp only [Fin.val_add,Fin.ofNat_eq_cast,Fin.val_natCast]
          rw [Nat.add_mod_mod,← pow_eq_pow_mod _ turn_ten]
  exact walk fan r A wedges align cross (by dsimp [o]; ring) (div_mul_cancel₀ _ s.ray_ne)

end Gardner.Penrose.Matching.Star
