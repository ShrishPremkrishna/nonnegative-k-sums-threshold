# The exact k-sums threshold in Lean

`KSums/Statement.lean` holds the statements and nothing else; `KSums/CoverAll.lean` ends the proof with

| Theorem | Statement |
| --- | --- |
| `KSums.exactMinimum : ExactMinimum (1 / 3)` | for large `k` and `3 k < n < 4 k`: the least number of nonnegative `k`-sums of `n` reals of nonnegative total is the smaller of `C(n-1, k-1)` and `C(n-3, k)`; equality only for a star or for the family avoiding a triple |
| `KSums.threshold : Threshold` | for large `k` and `3 k < n < 4 k` the star bound holds exactly when the inequality of Hartke and Stolee does; where it first holds, and its limit |
| `KSums.theoremABound : TheoremABound (1 / 3)` | for independent bits of bias `p` in `[1/4, 1/3)` and any finite list of real weights: the centred sum is nonnegative with probability at least `min p ((1 - p)^3)` |
| `KSums.theoremA : TheoremA (1 / 3)` | its stable form: near equality only near one bit or near three excluded bits |

"Large `k`" is not explicit. The range `n >= 4 k` is a published theorem of others and is not claimed.

There is no `sorry` and no `native_decide`; the axioms are `propext`, `Classical.choice` and `Quot.sound`. The computations run in the kernel (`decide +kernel`).

## Rebuild

    lake exe cache get          # mathlib, compiled, into .lake/packages; or set LEAN_PACKAGE_DIR to a folder with the packages of lake-manifest.json
    ./check.sh                  # JOBS=n files at a time (4)

`check.sh` builds every file from the sources, refuses forbidden words, errors, warnings and other axioms, and compares statements and axioms with `cover.txt` (the theorems and all definitions in them), `parts.txt` (the hand part) and
`audit.txt` (the checker). Measured on a laptop, two files at a time and other work running: 33 minutes (the times of the files add up to 51). A file takes at most 4.3 GB of memory, so `JOBS=4` wants about 16 GB free. Disk: 43 MB of sources, 0.2 GB of compiled files, and 7.5 GB for mathlib. Needed: Lean as in `lean-toolchain`, installed with `elan`, and Python 3.

`./second-kernel.sh`, after that, lets two proof checkers written independently of Lean's own kernel (`con-leche`, `nanoda`) read the four theorems with all they use, mathlib included, and compares them with `Challenge.lean`, which states them
from `KSums/Statement.lean` alone. A reader then has to trust those 85 lines and one of the two checkers. Each run took 15 minutes with two threads, up to 8 GB of memory and 0.6 GB of disk.

## How the proof is put together

1. **By hand** (`Part1` to `Part18`, `Layers`, `Near`, `Assembly`, `HandParts`, `OfCover`; see [PARTS.md](PARTS.md)): `exactMinimum_of_cover`, `threshold_of_cover`, `theoremA_of_cover` reduce everything to `Cover P`:
   finitely many boxes of biases cover `[1/4, P)`, and for each box a few inequalities hold (`Box.Ok` in `Interface`). `Part5` is a lemma on tables.
2. **The checker and its soundness.** A table of lower bounds for the probability of a nonnegative sum, by offset and largest weight: `Table`, `TableSound`, with first rows from Fourier analysis (`Minorant`, `CharFn`, `Tail`, `Base`)
   and Cantelli's inequality (`Cantelli`, `Interval`, `Sine`, `SineBig`, `BaseCheck`, `BaseSound`, `Checks`). A case tree over the largest weights: `Search`, `SearchSound`; exact ties, where all depends on ratios: `Tie`, `TieSound`;
   one rule for three equal weights near `p = 1/3`: `Three`. The zones near the two extremal examples from rational inequalities: `Zone`, `StarAbove`, `Triple`. `Boxes` puts these together: `Runs.boxOk`, `Runs.boxOkStar`, `Runs.source`.
3. **The numbers** ([BOXES.md](BOXES.md)): 25 boxes `C01` to `C25` cover `[1/4, 1/3]`, 7 source boxes `S01` to `S07` cover the transformed biases `p/(1-p)` in `[1/3, 1/2]`. For a box `X`: `DataX` the numbers, `RunX*` the checks of its table,
   `TreeX*` its case tree, `BoxX` the theorem. `TreeText` only reads trees written as text. All of these are written by `kernel2/mkbox.py`; nothing in the proof depends on how they were found.

Single files: `./lq.sh File ...`, or `./build.py File ...` for a file and all it imports. [STATE.md](STATE.md): how the checker works, and how to make the files again. [PARTS.md](PARTS.md): the part by hand.
