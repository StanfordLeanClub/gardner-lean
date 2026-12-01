module
public import Gardner.PenroseSubdivision
public import Gardner.Penrose
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! Finite crossing certificates for one Robinson subdivision. Indices are
relative to the first family of the coarse rhomb. A face's label displacement
is measured from the triple sum of the coarse lower label. -/
@[expose] public section
namespace Gardner.Penrose.Inflation

abbrev Labels := Index → ℤ

def triple {R : Type*} [Add R] (v : Index → R) (j : Index) :=
  v (j-1) + v j + v (j+1)

def step (thin : Bool) : Index := if thin then 2 else 1
def height (upper : Bool) : ℤ := if upper then 2 else 1
def basis (j : Index) : Labels := fun i => if i = j then 1 else 0

structure Face where
  axis : Index
  thin : Bool
  upper : Bool
  second : Bool
  offset : Labels

def faces : Bool → Bool → Bool → List Face
  | false, false, false => [⟨2, false, false, false, ![0,0,-1,-1,0]⟩,
      ⟨0, false, true, false, ![0,0,0,-1,0]⟩,
      ⟨0, true, false, true, ![0,0,-1,-1,0]⟩]
  | false, false, true => [⟨3, false, false, true, ![0,0,0,-1,-1]⟩,
      ⟨0, false, true, true, ![0,0,0,-1,0]⟩,
      ⟨4, true, false, false, ![0,0,0,-1,-1]⟩]
  | false, true, false => [⟨3, false, true, false, ![0,0,-1,-2,-1]⟩,
      ⟨0, false, false, false, ![-1,-1,-1,-1,-1]⟩,
      ⟨4, true, true, true, ![0,-1,-1,-1,-1]⟩]
  | false, true, true => [⟨2, false, true, true, ![0,0,-1,-2,-1]⟩,
      ⟨0, false, false, true, ![-1,-1,-1,-1,-1]⟩,
      ⟨0, true, true, false, ![-1,0,-1,-1,-1]⟩]
  | true, false, false => [⟨1, true, true, true, ![0,0,0,-1,0]⟩,
      ⟨2, false, false, false, ![0,0,-1,-1,0]⟩]
  | true, false, true => [⟨4, true, true, false, ![0,0,0,0,-1]⟩,
      ⟨4, false, false, true, ![-1,0,0,0,-1]⟩]
  | true, true, false => [⟨4, true, false, true, ![-1,-1,-1,-1,-1]⟩,
      ⟨4, false, true, false, ![-1,0,-1,-1,-1]⟩]
  | true, true, true => [⟨1, true, false, false, ![-1,-1,-1,-1,-1]⟩,
      ⟨2, false, true, true, ![-1,0,-1,-1,-1]⟩]

def freeAxis (thin : Bool) : Fin 3 → Index :=
  if thin then ![1,3,4] else ![2,3,4]

/-- At height one the three free gaps form a simplex. At height two
their complements form the same simplex. -/
def extreme (thin upper : Bool) (n : Fin 3) (j : Index) : ℤ :=
  if j = 0 ∨ j = step thin then 0
  else if decide (j = freeAxis thin n) != upper then 1 else 0

/-- Reconstruct five projections from the values on the first two lines
of a child crossing. The parameter is twice the cosine of 72 degrees. -/
def interpolate {K : Type*} [CommRing K] (r : K) (thin : Bool) (a b : K) : Index → K :=
  if thin then ![a, (1+r)*(a+b), b, -(1+r)*a-b, -a-(1+r)*b]
  else ![a,b,r*b-a,-r*(a+b),r*a-b]

def gap {K : Type*} [CommRing K] (f : Face) (r : K) (e : Index → K) (j : Index) : K :=
  let v l := (f.offset l : K) + triple e l
  v j - interpolate r f.thin (v f.axis) (v (f.axis + step f.thin)) (j - f.axis)

def endpoint (b : Bool) : ℚ := if b then 2/3 else 3/5

def sample (f : Face) (thin upper : Bool) (n : Fin 3) (b : Bool) (j : Index) : ℚ :=
  gap f (endpoint b) (fun l => extreme thin upper n l) j

/-- Exact rational bounds at the six vertices of the interpolation domain.
Strictness somewhere in each row keeps a genuine crossing away from a third line. -/
theorem sample_bounds : ∀ thin upper second, ∀ f ∈ faces thin upper second,
    (3 * height upper + ∑ j, f.offset j = height f.upper) ∧
    ∀ j : Index, (∀ n b, 0 ≤ sample f thin upper n b j ∧ sample f thin upper n b j ≤ 1) ∧
      (j ≠ f.axis ∧ j ≠ f.axis + step f.thin →
        (∃ n, 0 < sample f thin upper n false j) ∧ (∃ n, sample f thin upper n false j < 1)) := by
  decide +kernel

structure Corners where
  a : Labels
  b : Labels
  c : Labels
  thin : Bool

def Face.corners (f : Face) : Corners :=
  let i := f.axis
  let j := i + step f.thin
  let top := f.offset + basis i + basis j
  ⟨f.offset + basis (if f.second then j else i),
    if f.upper then f.offset else top, if f.upper then top else f.offset, f.thin⟩

/-- The cut at 1/φ of the expanded edge has coordinate φa + b − a. -/
def goldenCut (a b : Labels) := triple a + b - a

def expandedChildren (t : Corners) : List Corners :=
  let a := t.a
  let b := t.b
  let c := t.c
  if t.thin then
    let p := goldenCut a b
    [⟨triple c,p,triple b,true⟩, ⟨p,triple c,triple a,false⟩]
  else
    let q := goldenCut b a
    let r := goldenCut b c
    [⟨r,triple c,triple a,false⟩, ⟨q,r,triple b,false⟩, ⟨r,q,triple a,true⟩]

def Corners.normal (t : Corners) :=
  let reduce (v : Labels) := fun i : Index => v i - v 4
  (reduce t.a, reduce t.b, reduce t.c, t.thin)

/-- The labels modulo the constant vector give exactly the three ordered
vertices of each Robinson child, in the order used by Robinson.children. -/
theorem certificate_corners : ∀ thin upper second,
    ((faces thin upper second).map fun f => f.corners.normal) =
    ((expandedChildren ((⟨0,thin,upper,second,0⟩ : Face).corners)).map Corners.normal) := by
  decide +kernel

end Gardner.Penrose.Inflation
