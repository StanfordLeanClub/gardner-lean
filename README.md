# Gardner puzzles in Lean

Puzzles, paradoxes, and geometric constructions from Martin Gardner’s *Mathematical Games* column, formalized in Lean 4. With Elan installed, run `lake exe cache get` from the project directory to fetch compiled mathlib dependencies, then `lake build` to check the collection. The project pins both Lean and mathlib. The GitHub Actions workflow times the build and checks the axiom dependencies of every project theorem. Run `lake env lean scripts/CheckAxioms.lean` after the build to repeat that check locally. [Build workflow](.github/workflows/lean.yml)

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

**Every arrow-matched P3 tiling comes from a pentagrid.** The theorem `de_bruijn_converse` starts with an arbitrary tiling by the two decorated unit rhombs. It produces five balanced offsets, a rotation and a translation that identify the entire marked tiling with the dual grid. When three or more lines meet, a single perturbation direction resolves every crossing consistently. The theorem `isTiling_iff_pentagrid` gives both directions, including the matching rules and plane coverage for singular resolutions. [Classification theorem](Gardner/PenroseConverse.lean) · [Singular crossing rule](Gardner/PenroseSingular.lean) · [De Bruijn’s converse, §15](https://new.math.uiuc.edu/oldnew/quasicrystals/papers/debruijnPenrose.pdf#page=25)

The proof checks all eight vertex stars against one explicit regular pentagrid. Every sufficiently small disk fits into one such star. Repeated composition into larger rhombs and subdivision back to unit scale give regular-grid copies on arbitrarily large disks. Pinning one ordered triangle fixes the reference frame and bounds the five offsets. A convergent subsequence then supplies a single pentagrid for the whole plane. [Vertex stars](Gardner/PenrosePentagridStars.lean) · [Uniform disk bound](Gardner/PenroseStarNeighborhood.lean) · [Compactness and the pinned triangle](Gardner/PenrosePentagridAnchor.lean)

**Which parameters give congruent marked tilings?** In a fixed physical frame, two balanced offsets give the same rhombs exactly when their difference is the five projections of a single displacement of the auxiliary grid origin and their resolutions agree at every integral triple crossing. Up to congruence one may also reindex the line families by a balanced integer vector and apply any of the 20 rotations and reflections of the ten edge directions. For a regular grid there are no wall sides to specify. The bijection `parameterSpaceEquiv` identifies this parameter quotient with the set of all arrow-matched P3 tilings modulo Euclidean congruence. [Fixed-frame uniqueness](Gardner/PenroseParameters.lean) · [Congruence criterion](Gardner/PenroseCongruence.lean) · [Parameter space](Gardner/PenroseParameterSpace.lean)

**There are exactly continuum many congruence classes.** The lower bound has an explicit witness. For each infinite binary sequence, `binaryPentagrid` gives a regular grid with offsets `(x, x, x, x, −4x)`. The scalar `x` repeats each input bit at arbitrarily late factorial positions in a binary series. A congruence forces agreement of every repeated bit, including under rotations and reflections. The upper bound follows from the ten real coordinates specifying a resolved grid. [Binary pentagrids and their noncongruence](Gardner/PenroseBinaryParameters.lean) · [Embedding and exact cardinality](Gardner/PenroseParameterSpace.lean)

**All P3 tilings have the same finite marked patches.** Balanced integer reindexings and changes of grid origin are dense in the balanced offset space. This gives a single translation carrying a whole patch between grids with common axes, even at singular offsets. For arbitrary placements a rotation and translation suffice. [Finite patch transfer](Gardner/PenroseParameterDensity.lean)

**Every arrow-matched P3 tiling is aperiodic, even after erasing its arrows.** The inputs are a covering of the plane by the two decorated unit rhombs, disjoint tile interiors, and a neighbor across every full edge carrying the same single or double arrow in the same direction. The theorem `unlabelled_aperiodic` observes a tile only through its unordered set of four corners. Any translation taking each such set to another tile in the tiling is zero. [Geometric matching rules](Gardner/PenroseMatching.lean) · [Unlabelled aperiodicity](Gardner/PenroseMatchingUnlabelled.lean)

The proof cuts each rhomb along its marked diagonal. A finite enumeration of the ways to fill a turn around a vertex forces each half into a unique group of two or three. These groups are exactly the Robinson parent triangles. Their boundaries fit to form larger arrow-matched rhombs. Rescaling the parents to unit size shrinks a translation period by the inverse golden ratio. Iterating contradicts the positive minimum length of a nonzero period of any unit-rhomb tiling. Finally, adjacent thick and thin tiles force the arrow markings even when only the corners are given. [Parent recognition](Gardner/PenroseMatchingChains.lean) · [Parent geometry](Gardner/PenroseMatchingParents.lean) · [Parent tiling](Gardner/PenroseMatchingInflation.lean) · [Period argument](Gardner/PenroseMatchingPeriod.lean) · [De Bruijn’s composition proof](https://pure.tue.nl/ws/files/2467905/597583.pdf)

**Robinson substitution and the pentagrid construction agree on the whole plane.** At each crossing of a balanced regular pentagrid, the sum of the five lower strip indices is one or two. It determines the ordering of the two triangles cut from the dual rhomb. For every balanced regular offset γ, subdividing all these ordered triangles and expanding by the golden ratio produces exactly the triangles of the pentagrid with offsets γ′ⱼ = γⱼ₋₁ + γⱼ + γⱼ₊₁. The parameter change is invertible on balanced offsets and preserves regularity in both directions. Projecting each pair of triangles back to its four corners recovers the original rhomb. [Whole-plane equivalence](Gardner/PenroseInflationEquivalence.lean) · [Inverse parameter change](Gardner/PenroseInflationRegular.lean) · [Rhomb recovery](Gardner/PenroseBridge.lean) · [De Bruijn’s pentagrid construction](https://new.math.uiuc.edu/oldnew/quasicrystals/papers/debruijnPenrose.pdf)

The repository also constructs a specific Robinson tiling from nested substitutions of one thick triangle. Its **base vertices** admit no nonzero period. Each triangle pairs with its reflected neighbor, and the resulting normalized rhombs satisfy the P3 arrow rules. On the pentagrid side an explicit balanced offset has no triple crossing. Its dual rhombs cover the plane with disjoint interiors, and the second cyclotomic embedding gives an independent proof of aperiodicity. [Nested Robinson plane](Gardner/PenrosePlane.lean) · [Base vertex proof](Gardner/PenroseRecognition.lean) · [Arrowed rhomb tiling](Gardner/PenroseRecognitionPlane.lean) · [Explicit pentagrid](Gardner/PenroseRegular.lean) · [Dual rhombs](Gardner/PenroseTiling.lean)

The two constructions have the same finite rhomb patches. Every finite collection of rhombs in the nested Robinson plane occurs in every balanced regular pentagrid under a single Euclidean similarity, and conversely. The similarity aligns the origins, orientations and edge lengths used by the two constructions. The disk theorem aligns every ordered triangle meeting a prescribed bounded open disk in both directions. [Finite rhomb patches](Gardner/PenroseRhombEquivalence.lean) · [Disk agreement and pentagrid arrows](Gardner/PenroseAgreement.lean)
