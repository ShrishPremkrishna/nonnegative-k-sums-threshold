# How the checker works, and how to make its files again

The proof by hand and the list of files: [README.md](README.md), [PARTS.md](PARTS.md). The boxes with times and sizes: [BOXES.md](BOXES.md).

## What a box claims

A box is an interval `[p₁, p₂]` of biases with a target `t`, a source bound `h`, a star constant `L₁` and a triple constant `s₁` (`Box`, `Box.Ok` in `Interface`). For every bias in it and every finite list of real weights (`Good`):
the centred sum is nonnegative with probability above `t`; or one positive weight decides the event up to `L₁`; or three negative weights outweigh all others (`s₁`).
`t` is a little above `min p ((1-p)^3)`. The two zones are then handled by hand (`starOK_of`, `starOK_above`, `tripleOK_of`), with a bound `h` for signed sums at the bias `p/(1-p)`: the source boxes. `h = 1/4` below `.32`, and
`6/25` from there on, because the list `(-1, -1)` has probability `(1 - b)^2` just below the bias `b = 1/2`, which tends to `1/4` and leaves no room.

## Numbers

Lengths and biases are integers over `2^40`, probabilities over `2^16`. A row of the table is one long integer with 16 bits for each offset on a grid; row `j` holds for all lists whose norm is at least `√(1 + h_j²)` times their largest weight.

* `Table`, `TableSound`: each row is bounded by the rows before it (reveal the largest weight) or by a base row. `BaseCheck`, `BaseSound`: base rows from the trigonometric sum of `Base`, in interval arithmetic with a table of sines (length 1920 or 3840).
* `Search`: `Tr` is a tree of cases that only says how cases split (halve an interval, halve the range of the rest, reveal the next largest weight with its sign). What a leaf checks is a parameter, and `Tr.sound` holds for every
  statement that does not depend on the order of the weights.
* Leaves of the main search: 0 the mean over the outcomes of the revealed weights is above `t`; 1 the star test; 2 the pair rule for `a, -b`; 3 a node proved in another theorem; 4 the triple zone; 5 the three rule (`three_pr`), used once, in C25.
  An offset depends on the bias through one number only, so it is looked up at both ends of the box, and the smaller value is taken.
* `Tie`: at an exact tie, such as `1, -1` and a small rest, no halving ends. A tie problem (`Prob`) keeps the outcomes near the edge as linear forms in a few variables and asks for the bound for all values and all rests.
  By scaling a cube and its faces suffice. A tie inside a tie is allowed to any depth (`entK`); the certificate uses one level.
* `Boxes`: `Runs` collects the checks of a table, `Runs.boxOk` (below the crossing `p = (1-p)^3`) and `Runs.boxOkStar` (above) give `Box.Ok`, `Runs.source` a source box.

The kernel evaluates about 1,100 nodes per second. A tree is cut into pieces of at most about 14,000 nodes, each a theorem, so that memory is freed in between; large trees are spread over three files.

**When you change a proof about the checker:** whenever Lean compares terms with big literals (`2^40`) it may evaluate them. State the lemma for arbitrary numbers, `generalize` the literal, and get `a < b` from `Nat.blt a b = true` with `blt_lt`.
Every change of `Search`, `SearchSound`, `Tie` or `TieSound` makes all trees compile again; the tables stay.

## Making the files of a box again

In `kernel2`, with a folder `D` for scratch files:

    clang++ -O3 -march=native -std=c++17 -o $D/search search.cpp
    export KS_SCRATCH=$D
    uv run --with numpy --with mpmath python mkbox.py C05        # FILES=3 spreads the tree over three files (used from C11 on)
    uv run --with numpy --with mpmath python mkbox.py half       # Half.lean
    uv run --with numpy --with mpmath python mkbox.py cover      # CoverAll.lean, the final theorems

`mkbox.py` holds the list of boxes and works out all constants as fractions; `box.py` makes the table, `search.cpp` finds the tree with exactly the arithmetic of the Lean checker (seconds per box), `gen.py` and `gentree.py` write Lean.
None of this has to be trusted: the kernel checks the result. The files come out identical each time (checked for the source boxes and C17).
