import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The exact number of nonnegative `k`-sums, statements only

`n` real numbers of nonnegative total are given, with `3 k < n < 4 k`. How few of the `k`-subsets can have a nonnegative
sum? For large `k` the answer is the smaller of two numbers: all `k`-sets through one index (`star`), and all `k`-sets that
avoid three indices (`avoid`). Hence the star bound of Manickam, Miklós and Singhi starts to hold exactly where the two numbers
cross (Hartke and Stolee, arXiv:1302.3636, Conjecture 2). The range `n ≥ 4 k` is a published theorem and is not part of the
statements below.
-/

namespace KSums

open Finset Filter Topology

variable {n : ℕ}

/-- The `k`-sets with nonnegative sum. -/
noncomputable def wins (k : ℕ) (x : Fin n → ℝ) : Finset (Finset (Fin n)) :=
  (powersetCard k univ).filter fun S => 0 ≤ ∑ i ∈ S, x i

/-- The `k`-sets that contain `i`. -/
def star (k : ℕ) (i : Fin n) : Finset (Finset (Fin n)) := (powersetCard k univ).filter fun S => i ∈ S

/-- The `k`-sets that avoid `J`. -/
def avoid (k : ℕ) (J : Finset (Fin n)) : Finset (Finset (Fin n)) := (powersetCard k univ).filter fun S => Disjoint J S

/-- The claimed minimum: the size of a star, or of the family avoiding a triple. -/
def minCount (n k : ℕ) : ℕ := min ((n - 1).choose (k - 1)) ((n - 3).choose k)

/-- **Theorem B, the minimum**, for `k / n` in `(1/4, P)`. For all large `k`: both sizes occur, no population of nonnegative
total has fewer nonnegative `k`-sums than the smaller one, and equality occurs only for a star or for a family avoiding a triple.
`P = 1/3` is the full range `3 k < n < 4 k`. -/
def ExactMinimum (P : ℝ) : Prop :=
  ∃ K : ℕ, ∀ k ≥ K, ∀ n : ℕ, n < 4 * k → (k : ℝ) < P * n →
    (∃ x : Fin n → ℝ, 0 ≤ ∑ i, x i ∧ #(wins k x) = (n - 1).choose (k - 1)) ∧
    (∃ x : Fin n → ℝ, 0 ≤ ∑ i, x i ∧ #(wins k x) = (n - 3).choose k) ∧
    ∀ x : Fin n → ℝ, 0 ≤ ∑ i, x i → minCount n k ≤ #(wins k x) ∧
      (#(wins k x) = minCount n k → (∃ i, wins k x = star k i) ∨ ∃ J : Finset (Fin n), #J = 3 ∧ wins k x = avoid k J)

/-- The star bound for `n` numbers and `k`-sums. -/
def StarBound (n k : ℕ) : Prop := ∀ x : Fin n → ℝ, 0 ≤ ∑ i, x i → (n - 1).choose (k - 1) ≤ #(wins k x)

/-- The inequality of Hartke and Stolee: a star has at most as many members as the family avoiding a triple. -/
def Crossed (n k : ℕ) : Prop := k * (n - 1) * (n - 2) ≤ (n - k) * (n - k - 1) * (n - k - 2)

/-- **Theorem B, the threshold.** For all large `k` and all `3 k < n < 4 k` the star bound holds exactly when the inequality
`Crossed` does; this inequality passes from `n` to `n + 1`; and the first `n > 3 k` where it holds is `(1 / p + o(1)) k`, with `p`
the only root of `p = (1 - p) ^ 3` in `(0, 1)`. -/
def Threshold : Prop :=
  (∃ K : ℕ, ∀ k ≥ K, ∀ n : ℕ, 3 * k < n → n < 4 * k → (StarBound n k ↔ Crossed n k)) ∧
  (∀ k n : ℕ, 3 * k < n → Crossed n k → Crossed (n + 1) k) ∧
  ∃ p : ℝ, 0 < p ∧ p < 1 ∧ (∀ x : ℝ, 0 < x → x < 1 → (x = (1 - x) ^ 3 ↔ x = p)) ∧
    Tendsto (fun k : ℕ => ((sInf {n : ℕ | 3 * k < n ∧ Crossed n k} : ℕ) : ℝ) / k) atTop (𝓝 (1 / p))

section
variable {ι : Type} [Fintype ι]

open Classical in
/-- The probability that the set of successes of independent trials, one for each index, each of probability `p`, has the
property `A`. -/
noncomputable def prodP (p : ℝ) (A : Finset ι → Prop) : ℝ :=
  ∑ B : Finset ι, if A B then p ^ #B * (1 - p) ^ (Fintype.card ι - #B) else 0

/-- The event `∑ a i (B i - p) ≥ 0`. -/
def Half (p : ℝ) (a : ι → ℝ) (B : Finset ι) : Prop := 0 ≤ ∑ i ∈ B, a i - p * ∑ i, a i
end

/-- **Theorem A** for biases in `[1/4, P)`: a signed halfspace through the mean whose probability is close to `min p (1-p)^3` is
close to the event "bit `i` is 1" or to the event "three given bits are 0". The gap `γ` does not depend on the bias or the list. -/
def TheoremA (P : ℝ) : Prop :=
  ∀ δ > 0, ∃ γ > 0, ∀ p : ℝ, 1 / 4 ≤ p → p < P → ∀ (m : ℕ) (a : Fin m → ℝ),
    prodP p (Half p a) < min p ((1 - p) ^ 3) + γ →
      (∃ i, prodP p (fun B => ¬(Half p a B ↔ i ∈ B)) ≤ δ) ∨
      ∃ J : Finset (Fin m), #J = 3 ∧ prodP p (fun B => ¬(Half p a B ↔ Disjoint J B)) ≤ δ

/-- The lower bound of Theorem A, for every bias in `[1/4, P)` and every finite list. -/
def TheoremABound (P : ℝ) : Prop :=
  ∀ p : ℝ, 1 / 4 ≤ p → p < P → ∀ (m : ℕ) (a : Fin m → ℝ), min p ((1 - p) ^ 3) ≤ prodP p (Half p a)

end KSums
