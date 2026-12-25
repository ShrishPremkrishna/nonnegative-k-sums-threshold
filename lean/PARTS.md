# The part proved by hand

The statements are in `KSums/Interface.lean`, each proof in the file of its number; `Layers` and `Near` are shared tools. `Assembly` derives the theorems from the statements, and `OfCover` puts all of it together:
`exactMinimum_of_cover`, `threshold_of_cover` and `theoremA_of_cover` need only `Cover P`, which the boxes give ([BOXES.md](BOXES.md)).

| Part | What it says | Lines |
| --- | --- | --- |
| 1 | the spectral inequality for two disjoint sets of trials | 190 |
| 2, 3 | near one deciding weight, near three excluded ones: the probability is at least the target, with room | 116, 143 |
| 5 | how one row of the table of lower bounds follows from others | 122 |
| 10 | lists of weights against sets of indices | 159 |
| 11 | small balls: many weights of some size make every short interval unlikely | 255 |
| 12 | uniform `k`-sets against independent trials, for one shift of the numbers | 328 |
| 13 | the second singular value of the disjointness operator | 670 |
| 14, 15 | fourth moments of linear functions on a layer; disjoint pairs from two small families | 144, 239 |
| 16, 17 | a family near a star is a star, a family near a triple is that of the triple | 154, 248 |
| 18 | the two examples, binomial coefficients, the cubic | 230 |

Parts 4 and 6 to 9 are statements of an older division, in which the certificate was cut into theory and computation. They are not proved and **not used**: the boxes prove `Cover` directly. `HandParts` and some theorems of `Assembly` still name them as hypotheses.

## Notes on the proofs

**11.** The kernel `∫_0^1 (1-t) cos(ty) dt`, then Jensen with weights `min(w^2, 1)`, so one weight at a time. `M = (84/ε)^2`.
**12.** Every `B` gets one nested `k`-set, and one random permutation moves both.
**13.** Unnormalised sums make the step carry its constant unchanged: `C(N-a-i, b-i) C(N-b-i, a-i)` for degree `i` is that of degree `i-1` on two points less.
One eigenvector of `R* R` is enough (no joint eigenvector): `<f, QAf> <= K <f, Af>` holds for all `f`, and `<f, Af> > 0`.
**14, 15.** `C = 15` and `C = √15`. In 15 the linear part has explicit coefficients, so no projection theorem.
**18.** First crossing between `k/p` and `⌈k/p⌉ + 6` for every `k >= 3`; the limit follows by squeezing.
**3.** Part 3 has its own copy of Cantelli (`cantelli_pr`), because `Cantelli.lean` imports the table files.
