import KSums.Statement

/-!
The four final theorems, stated from `KSums/Statement.lean` alone. For an independent kernel (`con-leche --compare`, see README.md): it accepts the
proof only if it proves exactly these statements. This file is not part of the proof.
-/

theorem KSums.exactMinimum : KSums.ExactMinimum (1 / 3) := sorry
theorem KSums.threshold : KSums.Threshold := sorry
theorem KSums.theoremA : KSums.TheoremA (1 / 3) := sorry
theorem KSums.theoremABound : KSums.TheoremABound (1 / 3) := sorry
