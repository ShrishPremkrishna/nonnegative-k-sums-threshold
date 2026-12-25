# Each statement of the paper and its Lean theorem

All names are in the namespace `KSums`, in `lean/KSums/`. The theorems in the first table have no hypotheses beyond those in the sentence. In the last table a Lean statement may have an earlier part as a hypothesis, and the final theorems discharge all of them. `check.py` tests that every name exists.
Rows marked (C) use the certificate. All others are proved without it.

## Theorems

| Sentence in the paper | Lean | File | |
|---|---|---|---|
| Theorem 1.1 (i): there is a K such that for all k ≥ K and all n with 3k < n < 4k the star bound holds if and only if (1.1) holds | `threshold`, first part of `Threshold` | `CoverAll` | (C) |
| Theorem 1.1 (ii): if (1.1) holds for some n > 3k, then it also holds for n + 1 | `threshold`, second part; `part18`, field `tail` | `Part18` | |
| Theorem 1.1 (iii): p = (1 − p)³ has exactly one solution p∗ in (0, 1), and N_k/k → 1/p∗ for the smallest n > 3k with (1.1) | `threshold`, third part; `part18`, field `tail` | `Part18` | |
| Theorem 1.2: for all k ≥ K and all n with 3k < n < 4k the smallest size is min{C(n−1, k−1), C(n−3, k)}; if W_k(x) has this size, it is a star or all k-sets that avoid some triple; each of the two numbers is the size of some W_k(x) | `exactMinimum : ExactMinimum (1/3)` | `CoverAll` | (C) |
| Theorem 1.3, inequality (1.2), for 1/4 ≤ p < 1/3, all m, all real a | `theoremABound : TheoremABound (1/3)` | `CoverAll` | (C) |
| Theorem 1.3, second part: for every δ > 0 there is a γ > 0, the same for all p, m, a | `theoremA : TheoremA (1/3)` | `CoverAll` | (C) |

The condition 3k < n is written `(k : ℝ) < 1/3 * n` in `ExactMinimum (1/3)`. "Differs with probability at most δ" is the probability that exactly one of the two events happens.

## Sentences of the introduction

| Sentence | Lean | |
|---|---|---|
| For n > 3k and k ≥ 1 the inequality (1.1) is equivalent to C(n−1, k−1) ≤ C(n−3, k) | `part18`, field `crossed_iff` | |
| A star has C(n−1, k−1) members, and C(n−3, k) sets avoid a triple | `part18`, fields `cardStar`, `cardAvoid` | |
| Both numbers are sizes of some W_k(x) | `part18`, fields `exStar`, `exTriple` (their proofs use the two examples of the paper) | |
| For large k and 3k < n < 4k the star bound fails for n < N_k and holds for n ≥ N_k | first two parts of `threshold` | (C) |
| The digits 0.317672 and 3.147899 | not in Lean; the text says "numerically"; `check.py` | |
| With the theorem of Fan and Chen the conjecture of Hartke and Stolee follows for large k | not in Lean; the text says that n ≥ 4k is their theorem and not part of ours | |
| The two examples for bits, and all comparisons with the results of others | credited in the text, not claimed | |

## The proof

| Place in the paper | Lean | File | |
|---|---|---|---|
| Lemma 3.1, two disjoint copies | `part1`; for all functions `spectral` | `Part1` | |
| (3.1) and Lemma 3.2 | `joint_ge`, `tails` | `Part2` | |
| Lemma 3.3, star zone | `part2` | `Part2` | |
| Lemma 3.4, triple zone | `part3` | `Part3` | |
| Cantelli's inequality, for bits and for random sets | `cantelli_pr`, `cantelli_layer` | `Part3`, `Near` | |
| Lemma 3.5 (i), (ii), (iii) | `starOK_of`, `starOK_above`, `tripleOK_of` | `Zone`, `StarAbove`, `Triple` | |
| Proposition 4.1 | `cover_all : Cover (1/3)`; one interval `boxC01_ok` to `boxC25_ok`, by `Runs.boxOk` and `Runs.boxOkStar` | `CoverAll`, `BoxC01` to `BoxC25` | (C) |
| The seven intervals for (i) | `half_all`, `sourceS01` to `sourceS07`, by `Runs.source` | `Half`, `BoxS01` to `BoxS07` | (C) |
| Without a triple zone the condition (T) is empty | `tripleOK_neg` | `Triple` | |
| Lemma 4.2, one check of the table is enough | `part5`; for the table as it is stored `Tab.sound`, `TabData.sound` | `Part5`, `TableSound`, `Checks` | |
| Lemma 4.3, the polynomial T_n | `tpoly_le_one`, `tpoly_nonpos` | `Minorant` | |
| Lemma 4.4, the base | `base_le_pr`; error of one factor `cf_sub_bound`; Hoeffding `tail_le` | `Base`, `CharFn`, `Tail` | |
| The search: division into nodes, and the rules (i) to (iii) | `Tr.sound`, `SC.leaf_ok`, `SC.sound_of` | `SearchSound` | |
| Rule (iv), two coefficients of opposite sign | `pair_pr` | `SearchSound` | |
| Rule (v), homogeneous problems, three cases by scaling, problems inside problems | `Prob.leaf_ok`, `Prob.run_ok`, `SC.runT_ok` | `TieSound` | |
| Rule (vi), three positive coefficients | `three_pr`; in the search `three_ok` | `Three`, `SearchSound` | |
| (4.2), from the certificate to near equality | `core_of_parts`, from Proposition 4.1 | `Assembly` | (C) |
| The implication from (4.2) to Theorem 1.3 | `bound_of_core`, `theoremA_of_core` | `Assembly` | |
| Lemma 5.1, small balls | `part11` | `Part11` | |
| Proposition 5.2, k-sets and independent bits | `part12` | `Part12` | |
| Lemma 6.1, disjoint pairs | `part13` | `Part13` | |
| Lemma 6.2, fourth moments | `part14` | `Part14` | |
| Lemma 6.3, two small families | `part15` | `Part15` | |
| Lemma 7.1, a fifth of the sums | `halfSlice_of_parts` | `Assembly` | (C) |
| Proposition 7.2, near a star | `part16`, from Lemma 7.1 | `Part16` | (C) |
| Proposition 7.3, near a triple | `part17` | `Part17` | |
| (8.1), sizes as fractions; (1.1) implies p ≤ (1 − p)³ | `part18`, fields `starFrac`, `tripleFrac`, `crossed_cubic` | `Part18` | |
| (8.2), sum zero | `exact_zero`, from (4.2) and Proposition 7.2 | `Assembly` | (C) |
| The step from sum zero to nonnegative sum | `exact_of_zero` | `Assembly` | |
| The implication from Theorem 1.2 to Theorem 1.1 (i) | `threshold_of_exactMinimum` | `Assembly` | |

The statements of the numbered parts are in `Interface`. The statement `Part16` has Lemma 7.1 as a hypothesis, and `halfSlice_of_parts` gives it. In (8.1) the paper has an equality for the second fraction, Lean only the bound by (1 − p)³ that is used.
Steps inside a proof of the paper that have no name in Lean are not claimed on their own. The remarks in Sections 2 and 4 on why the method works are explanations. Table 1 and the numbers of homogeneous problems describe the data of the certificate, and `check.py` counts them in the Lean files.
