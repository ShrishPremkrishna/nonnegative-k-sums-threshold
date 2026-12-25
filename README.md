# The exact threshold in the Manickam–Miklós–Singhi problem for large k

Shrish Premkrishna · December 24, 2026

[Paper (PDF, 19 pages)](paper/threshold.pdf) · [LaTeX source](paper/threshold.tex) · [Lean proof](lean/README.md) · [Each statement and its Lean theorem](claims.md)

Take n real numbers with nonnegative sum. How few of the sums of k of them can be nonnegative? If one number is large and positive and all others are equal, these are the C(n − 1, k − 1) sums that contain it. If n > 3k, three equal negative numbers and equal positive others give C(n − 3, k), the sums that avoid the three.

**Theorem.** For all sufficiently large k and all n with 3k < n < 4k:
- At least C(n − 1, k − 1) sums are always nonnegative if and only if C(n − 1, k − 1) ≤ C(n − 3, k). The first n > 3k where this holds is (1/p + o(1))k, where p = (1 − p)³. Numerically 1/p = 3.1479….
- The minimum is the smaller of these two numbers, on both sides of the threshold. If it is attained, the nonnegative sums are all that contain some fixed number, or all that avoid some three.

This is the threshold that Hartke and Stolee conjectured in 2013 ([arXiv:1302.3636](https://arxiv.org/abs/1302.3636), Conjecture 2). For n ≥ 4k the bound C(n − 1, k − 1) is the conjecture of Manickam, Miklós and Singhi, proved for all k by Fan and Chen ([arXiv:2611.41040](https://arxiv.org/abs/2611.41040)). That theorem is not part of ours. Both together give the conjecture of Hartke and Stolee for large k.

**The theorem of Liu.** On December 24, 2026, while this paper was being written, Shiao Liu posted a proof that C(n − 1, k − 1) is a lower bound for **every** k and all n > 10k/3 ([arXiv:2612.40513](https://arxiv.org/abs/2612.40513)). So for 10k/3 < n < 4k this bound is not new here, and there it holds for all k, here only for large k. The cases of equality are not discussed there, and the threshold for each k is left open. Our theorem is about large k. There it gives the exact threshold, the bound between 3.1479k and 10k/3, the minimum below the threshold, and the cases of equality.

**The inequality behind it.** Let B₁, …, B_m be independent bits that are 1 with probability p, where 1/4 ≤ p < 1/3. For all real a₁, …, a_m, of either sign, the probability of Σ aᵢ(Bᵢ − p) ≥ 0 is at least min{p, (1 − p)³}. If it is close to this number, then the event is close to "one given bit is 1" or to "three given bits are 0". For p ≤ 3/10 the inequality is also in Liu's paper, and for p = 1/4 all of this is due to Fan and Chen.

**What else was known.**
- The example with three equal numbers is due to Bier and Manickam (1987), as quoted by Milojević and Sudakov ([arXiv:2606.30287](https://arxiv.org/abs/2606.30287)). Hartke and Stolee settled 4 ≤ k ≤ 7 by computer.
- For n ≥ (4 − δ)k and large k, with some constant δ > 0, the bound and its cases of equality are due to Wen and Lv ([arXiv:2612.12625](https://arxiv.org/abs/2612.12625)). Other proofs for n ≥ 4k are by Iarovikova, Kupavskii and Tian ([arXiv:2612.08455](https://arxiv.org/abs/2612.08455)) and by Jianhang Ai, with a formalization in Lean ([MMS_lean](https://github.com/lucienwang1009/MMS_lean)), which we have not built.
- For n = 3k + 1 and **every** k ≥ 3, Christos Panorias and Konstantina Theodori posted on December 15, 2026 a proof that the minimum is C(3k − 2, k), with Lean files ([Zenodo 25251668](https://doi.org/10.5281/zenodo.25251668), in Greek). So this value next to 3k is not new here. We added this credit on December 25, 2026. We have not checked the proof or built the files.
- The minimum is a case of a conjecture of Ahlswede and Khachatrian (2003). An article of Blinovsky from 2014 ([arXiv:1310.0989](https://arxiv.org/abs/1310.0989)) states a proof of that conjecture up to a finite number of cases, which would include this minimum, and with it the threshold, for large k. We have not checked it, and our proof does not use it.
- The inequality for bits, and also the minimum with its cases of equality, are cases of conjectures of Csóka ([arXiv:1505.06984](https://arxiv.org/abs/1505.06984), 2015, Conjectures 3.7 and 3.8). For positive coefficients a stronger bound was conjectured by Milojević and Sudakov, and Liu gave a proof on December 11, 2026 ([arXiv:2612.17934](https://arxiv.org/abs/2612.17934)). The paper names the partial results before it.

We have not checked the proofs in the papers of others, and ours does not use them.

**The first version.** Our repository [nonnegative-k-sums](https://github.com/ShrishPremkrishna/nonnegative-k-sums) has the exact minimum for n close to 2k and 3k, on both sides, without explicit bounds for "close". It left the threshold near 3.1479k open. The present paper contains the earlier result for n just above 3k, and says nothing about n below 3k. A later paper, [ahlswede-khachatrian-large-k](https://github.com/ShrishPremkrishna/ahlswede-khachatrian-large-k), uses the present one and treats all n > k for large k.

**What is open.** How large k has to be: the proof gives no value. For each single k ≥ 8 with n between 3k and 10k/3 we know of no proof of the threshold.

**The proof.** A random k-set is compared with independent bits, which reduces the problem to the inequality above. The inequality is proved near the two examples by an argument, and everywhere else by a finite certificate: a table of lower bounds and a tree of cases. The programs that found the certificate are not trusted. Lean's kernel checks it, and that a correct check implies the inequality is a theorem in Lean.

**What is formal.** Lean proves the following. The statements are in [Statement.lean](lean/KSums/Statement.lean), without proofs.

| Result in the paper | Lean statement | Lean theorem |
|---|---|---|
| Theorem 1.1 | `Threshold` | `threshold` |
| Theorem 1.2 | `ExactMinimum (1/3)` | `exactMinimum` |
| Theorem 1.3, the inequality | `TheoremABound (1/3)` | `theoremABound` |
| Theorem 1.3, near equality | `TheoremA (1/3)` | `theoremA` |

The axioms are the three standard ones, and `native_decide` is not used. The certificate takes about 42 MB, and the whole check from the sources took 33 minutes on a laptop with an M4 Pro processor. How to run it: [lean/README.md](lean/README.md).

**Provenance.** AI systems (OpenAI Codex and Anthropic Claude) found the proofs, wrote the programs, the certificate and the Lean formalization, searched the literature and wrote the paper. No person has checked the arguments. The literature search was not exhaustive.

`make pdf` builds the paper, under [CC BY 4.0](LICENSE-PAPER.txt). `python3 check.py` compares the numbers in the paper with the Lean files. The code in `lean` and `check.py` are under the [MIT license](lean/LICENSE).
