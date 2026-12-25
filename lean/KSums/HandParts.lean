import KSums.Part3
import KSums.Part11
import KSums.Part12
import KSums.Part16
import KSums.Part17
import KSums.Part18

/-!
# The parts proved by hand, put together

Parts 1 to 3, 5 and 10 to 18 are proved. What is left is the certificate and its theory: Parts 4, 6, 7, 8 and 9.
-/

namespace KSums

/-- The exact minimum on `(1/4, P)` from the certificate side alone. -/
theorem exactMinimum_of_certificate {P : ℝ} (hP : P ≤ 1 / 3) (h4 : Part4) (h6 : Part6) (h7 : Part7) (h8 : Part8) (h9 : Part9 P) : ExactMinimum P :=
  exactMinimum_of_parts hP part1 part2 part3 h4 part5 h6 h7 h8 h9 part10 part11 part12 part13 part14 part15 part16 part17 part18

/-- The threshold from the certificate side alone. -/
theorem threshold_of_certificate (h4 : Part4) (h6 : Part6) (h7 : Part7) (h8 : Part8) (h9 : Part9 (8 / 25)) : Threshold :=
  threshold_of_parts part1 part2 part3 h4 part5 h6 h7 h8 h9 part10 part11 part12 part13 part14 part15 part16 part17 part18

end KSums
