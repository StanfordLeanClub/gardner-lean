# Gardner puzzles in Lean

Puzzles, paradoxes, and geometric constructions from Martin Gardner’s *Mathematical Games* column, formalized in Lean 4. With Elan installed, run `lake exe cache get` from the project directory to fetch compiled mathlib dependencies, then `lake build` to check the collection. The project pins both Lean and mathlib.

### The Impossible Puzzle

Two people know the same rules for choosing a secret pair of integers. One hears its sum, the other its product. Each public statement about what a speaker knows eliminates possible pairs for both speakers.

* With distinct integers greater than 1 and sum strictly below 100, the only pair consistent with the full conversation is **(4, 13)**.
* In Gardner’s December 1979 telling, the integers are each between 2 and 20 inclusive and may coincide. The sum-holder’s first call leaves four possibilities, **(2, 9), (3, 8), (4, 7), (5, 6)**. All give sum 11, so the product-holder can announce the sum in every case. That call tells the sum-holder nothing new about the product. **No pair** survives the final claim to know it.

The theorems `standard_unique` and `gardner_inconsistent` give the exact lists of pairs left after the last announcement. The model treats the words spoken as public information. Lee Sallows gave a different reading in which the timing of the calls also conveys information. [Gardner’s column](https://www.scientificamerican.com/article/mathematical-games-1979-12/) · [The sum-below-100 version](https://circles.math.ucla.edu/circles/lib/data/Handout-3467-1216.pdf#page=1) · [Sallows’s interpretation](https://people.sc.fsu.edu/~jburkardt/fun/puzzles/impossible_solution.html) · [Lean source](Gardner/Impossible.lean)

### Cut the Cube

A carpenter wants 27 unit cubes from a three-inch cube. Six straight passes suffice by cutting twice along each axis. Could rearranging the pieces between passes save a cut? Follow the center cube. To separate it from a neighbor, the saw plane must contain their shared face. A plane can contain at most one of its six faces.

`minimum_straight_passes` constructs a six-pass schedule and proves the lower bound even when each current piece gets its own choice of saw plane in its local coordinates. Each cut preserves the target unit cubes. [Gardner’s puzzle and solution](https://www.scientificamerican.com/game/math-puzzle-cut-cube/) · [Discrete model](Gardner/Cube.lean) · [Affine-plane proof](Gardner/CubeGeometry.lean)

### Mrs. Perkins’s Quilt

How few smaller integer-sided squares can tile a 13 × 13 quilt? **Eleven** suffice. In the tiling below, each letter marks a single square and each character occupies one unit cell. Equal sizes are allowed.

```text
AAAAAAABBBBBB
AAAAAAABBBBBB
AAAAAAABBBBBB
AAAAAAABBBBBB
AAAAAAABBBBBB
AAAAAAABBBBBB
AAAAAAACCDDDD
EEEEEEFCCDDDD
EEEEEEGGGDDDD
EEEEEEGGGDDDD
EEEEEEGGGHIII
EEEEEEJJKKIII
EEEEEEJJKKIII
```

The theorem `optimum` proves minimality for every list of grid-aligned squares covering each cell exactly once. For the lower bound, the proof branches on which square covers a particular cell. At each of the 56 leaves, signed integer weights on the remaining cells certify that the whole board weighs more than the allowed number of squares could cover. Lean’s kernel checks every weight bound, every branch, and the explicit 11-square witness. [Gardner’s column](https://www.scientificamerican.com/article/mathematical-games-1966-09/) · [Optimality theorem](Gardner/Quilt.lean) · [Certificate verifier](Gardner/QuiltVerifier.lean)

### The boy–girl paradox and the three prisoners

The probability model counts equally likely elementary outcomes and represents the conditional probability as an exact rational. For two independent fair births, conditioning on at least one boy leaves three equally likely ordered families, one of which has two boys. Choosing a child uniformly and learning that child is a boy gives probability ½ of two boys. Knowing the older child is a girl gives probability ½ of two girls.

With one uniform pardon among A, B and C, a truthful warden names an executed prisoner other than A. If the warden breaks ties by a fair coin and names B, A’s chance of a pardon remains ⅓ and C’s is ⅔. If the warden always names B when possible, the same message gives A a chance of ½. [Gardner on both puzzles](https://doi.org/10.1038/scientificamerican1059-174) · [Lean source](Gardner/Probability.lean)

### The unexpected hanging

In a calendar of `n` possible days starting at zero, a prisoner learns each morning that all earlier dates have passed. After `r` public announcements of surprise, exactly the days satisfying `day + r < n` remain. A bounded calendar in which every possible execution is surprising relative to that same calendar must be empty. In Gardner’s seven-day example, a single announcement still allows a genuinely surprising Thursday execution. These statements make the prisoner's information explicit at each stage of the backward argument. [Gardner’s column](https://www.scientificamerican.com/article/mathematical-games-1963-03/) · [Chow’s analysis](https://doi.org/10.1080/00029890.1998.12004847) · [Lean source](Gardner/UnexpectedHanging.lean)

### Langford’s problem

Arrange two copies of each number from 1 to `n` so that exactly `k` entries separate the two copies of `k`. The theorem `exists_pairing_iff` gives the complete classification: solutions exist precisely for orders congruent to 0 or 3 modulo 4. Summing the positions proves necessity. A formula for the first position of each label constructs a solution at every admissible positive order. At order three, the only sequences are **231213** and its reversal **312132**. [Davies’s construction](https://doi.org/10.1017/S0025557200041693) · [Lean source](Gardner/Langford.lean)

### Hexaflexagons

A pinch flex opens alternating folded stacks of paper triangles, called pats. The model records the leaves and their orientations inside each pat. Lean proves that a legal pinch preserves every leaf and admits an inverse. Starting with the nine-leaf trihexaflexagon gives three faces. Starting with the eighteen-leaf hexahexaflexagon gives six faces and nine folded positions up to rotation and turnover. The twelve-step Tuckerman traverse shows three faces three times each and the other three once each. [Gardner’s column](https://www.scientificamerican.com/article/flexagons/) · [Sherman's pat notation](https://www.gathering4gardner.org/g4g10gift/science/Sherman_Scott-Flex_Theory.pdf) · [Lean source](Gardner/Hexaflexagon.lean)

### Penrose tilings

The Robinson substitution cuts thin and thick golden triangles into two and three smaller triangles respectively. Lean proves coverage, disjoint interiors, preservation of the two shapes, and exact tile counts at any finite depth. To reach the whole plane, the construction finds a smaller copy of a thick triangle in its own interior after four subdivisions. Expanding about that fixed point gives nested patches of tiles at a common scale. Their union covers every point of the real plane with disjoint tile interiors. [Subdivision rules](https://preshing.com/20110831/penrose-tiling-explained/) · [Subdivision proofs](Gardner/PenroseSubdivision.lean) · [Plane tiling](Gardner/PenrosePlane.lean)

In de Bruijn’s pentagrid construction, the five strip indices of a mesh give its dual vertex in the complex plane. The second cyclotomic embedding sends every vertex into a bounded disk. A nonzero translation of the vertex set would produce an unbounded arithmetic progression in that disk. Lean proves this obstruction for every offset and gives an explicit sum-zero offset with no triple crossing. [De Bruijn’s paper](https://new.math.uiuc.edu/oldnew/quasicrystals/papers/debruijnPenrose.pdf) · [Aperiodicity proof](Gardner/Penrose.lean) · [Regular pentagrid](Gardner/PenroseRegular.lean)

At a crossing, the four incident mesh labels give the corners of a rhomb. For the explicit pentagrid, `rhombs_cover` proves that these rhombs cover the complex plane, `rhombs_disjoint` proves that distinct tiles have disjoint interiors, and `rhombs_aperiodic` rules out every nonzero translation preserving the unlabelled tiles. The coverage proof minimizes a convex function built from the five grid projections. Its supporting slopes at a minimizer place the target point inside a dual cell. [Rhomb tiling theorems](Gardner/PenroseTiling.lean) · [Coverage proof](Gardner/PenroseCover.lean)
