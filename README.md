# Gardner puzzles in Lean

Three puzzles from Martin Gardner’s *Mathematical Games* column, formalized in Lean 4. Build all three with `lake build` from the project directory. The Lean version is pinned in `lean-toolchain`.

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

The theorem `optimum` proves minimality for every list of grid-aligned squares covering each cell exactly once. The search takes the first uncovered cell in row order, starting at the bottom left. In any completion, that cell must be the bottom-left corner of its tile, so trying each legal side length there covers every possibility. Lean’s kernel checks the pictured witness and the proof of search completeness. The final evaluation ruling out ten pieces uses `native_decide`, which also trusts Lean’s compiler. [Gardner’s column](https://www.scientificamerican.com/article/mathematical-games-1966-09/) · [Lean source](Gardner/Quilt.lean)
