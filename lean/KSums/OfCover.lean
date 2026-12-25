import KSums.HandParts

/-!
# Everything from the cover alone

Parts 4 and 6 to 8 are only the theory of one way to make a certificate. The theorems need no more than `Cover`.
-/

namespace KSums

/-- The exact minimum on `(1/4, P)` from a cover of the biases up to `P`. -/
theorem exactMinimum_of_cover {P : ℝ} (hP : P ≤ 1 / 3) (hc : Cover P) : ExactMinimum P := by
  have hT := part12 part10 part11
  have hs := part15 part13 part14
  obtain ⟨K, H⟩ := exact_zero hP (core_of_parts part1 part2 part3 hc) part10 hT
    (part16 hs P hP (halfSlice_of_parts part10 hT hP hc)) part17 hs part18
  refine ⟨K, fun k hk n n4 nP => ?_⟩
  obtain ⟨k1, H⟩ := H k hk
  have k0 : (0 : ℝ) < k := by exact_mod_cast k1
  have n3 : 3 * k < n := by
    have : (3 * k : ℝ) < n := by nlinarith [(by positivity : (0 : ℝ) ≤ n)]
    exact_mod_cast this
  refine ⟨part18.exStar k n k1 (by omega), part18.exTriple k n k1 n3, fun x hx => ?_⟩
  obtain ⟨le, ex⟩ := exact_of_zero (by omega) part18 k1 (H n n4 nP) x hx
  refine ⟨le, fun e => ?_⟩
  rcases ex e.le with ⟨i, h, -⟩ | ⟨J, J3, h, -⟩
  · exact Or.inl ⟨i, h⟩
  · exact Or.inr ⟨J, J3, h⟩

/-- The threshold from a cover of the biases up to any `P` above the crossing `p = (1 - p) ^ 3`. -/
theorem threshold_of_cover {P : ℝ} (hP : P ≤ 1 / 3) (h3 : (1 - P) ^ 3 < P) (hc : Cover P) : Threshold :=
  threshold_of_exactMinimum h3 (exactMinimum_of_cover hP hc) part18

/-- Theorem A on `[1/4, P)` from the same cover. -/
theorem theoremA_of_cover {P : ℝ} (hP : P ≤ 1 / 3) (hc : Cover P) : TheoremA P :=
  theoremA_of_core hP (core_of_parts part1 part2 part3 hc) part10

end KSums
