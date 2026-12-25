import KSums.Table
import KSums.Assembly

/-!
# The three rule: heads `(a, b, c)` of three positive weights, for `p ≤ 1/3`

At `p = 1/3` three equal weights with one success have offset `1 - 3 p → 0`, which no finer table resolves. The outcomes with exactly one success have
offsets `yᵢ = wᵢ - p s`, `s = a + b + c`, and together at least probability `2 W`, where `W` bounds every signed sum at offset 0.
-/

namespace KSums

open Real

/-- Offsets `x ≥ q D`, `y ≥ -p D` with `D ≥ 0`: the two outcomes have together at least `2 W`. -/
lemma two_merge {p W D x y : ℝ} {r : List ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 3) (hW : ∀ l, W ≤ pr p l 0) (D0 : 0 ≤ D) (hx : (1 - p) * D ≤ x) (hy : -(p * D) ≤ y) :
    2 * W ≤ pr p r x + pr p r y := by
  have k := hW (D :: r)
  rw [pr_cons] at k
  have a1 : pr p r (0 + (1 - p) * D) ≤ pr p r x := pr_mono h0 (by linarith) r (by linarith)
  have a2 : pr p r (0 - p * D) ≤ pr p r y := pr_mono h0 (by linarith) r (by linarith)
  have a3 : pr p r (0 - p * D) ≤ pr p r (0 + (1 - p) * D) := pr_mono h0 (by linarith) r (by nlinarith)
  nlinarith

/-- Three offsets `wᵢ - p s` with `wᵢ ≥ 0`, the largest first. -/
lemma three_merge {p W a b c : ℝ} {r : List ℝ} (h0 : 0 < p) (h1 : p ≤ 1 / 3) (hW : ∀ l, W ≤ pr p l 0) (c0 : 0 ≤ c) (ab : b ≤ a) (bc : c ≤ b) :
    2 * W ≤ pr p r (a - p * (a + b + c)) + pr p r (b - p * (a + b + c)) + pr p r (c - p * (a + b + c)) := by
  have p1 : p ≤ 1 := by linarith
  have n3 := pr_nonneg h0.le p1 r (c - p * (a + b + c))
  rcases le_total 0 (b - p * (a + b + c)) with h | h
  · have := two_merge (D := 0) (r := r) h0.le h1 hW le_rfl (x := a - p * (a + b + c)) (y := b - p * (a + b + c)) (by linarith) (by linarith)
    linarith
  · have e : p * ((p * (a + b + c) - b) / p) = p * (a + b + c) - b := by field_simp
    have := two_merge (D := (p * (a + b + c) - b) / p) (r := r) h0.le h1 hW (div_nonneg (by linarith) h0.le) (x := a - p * (a + b + c)) (y := b - p * (a + b + c)) (by
      refine le_of_mul_le_mul_left ?_ h0
      have : p * ((1 - p) * ((p * (a + b + c) - b) / p)) = (1 - p) * (p * (a + b + c) - b) := by rw [← e]; ring_nf; field_simp
      rw [this]
      nlinarith [mul_nonneg (sub_nonneg.2 h1) c0, mul_nonneg h0.le (sub_nonneg.2 bc), mul_nonneg h0.le (sub_nonneg.2 ab)]) (by rw [e]; linarith)
    linarith

/-- The same in any order. -/
lemma three_merge' {p W a b c : ℝ} {r : List ℝ} (h0 : 0 < p) (h1 : p ≤ 1 / 3) (hW : ∀ l, W ≤ pr p l 0) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (c0 : 0 ≤ c) :
    2 * W ≤ pr p r (a - p * (a + b + c)) + pr p r (b - p * (a + b + c)) + pr p r (c - p * (a + b + c)) := by
  rcases le_total a b with x | x <;> rcases le_total b c with y | y <;> rcases le_total a c with z | z
  · have := three_merge (a := c) (b := b) (c := a) (r := r) h0 h1 hW a0 y x; rw [show c + b + a = a + b + c by ring] at this; linarith
  · have := three_merge (a := c) (b := b) (c := a) (r := r) h0 h1 hW a0 y x; rw [show c + b + a = a + b + c by ring] at this; linarith
  · have := three_merge (a := b) (b := c) (c := a) (r := r) h0 h1 hW a0 y z; rw [show b + c + a = a + b + c by ring] at this; linarith
  · have := three_merge (a := b) (b := a) (c := c) (r := r) h0 h1 hW c0 x z; rw [show b + a + c = a + b + c by ring] at this; linarith
  · have := three_merge (a := c) (b := a) (c := b) (r := r) h0 h1 hW b0 z x; rw [show c + a + b = a + b + c by ring] at this; linarith
  · have := three_merge (a := a) (b := c) (c := b) (r := r) h0 h1 hW b0 z y; rw [show a + c + b = a + b + c by ring] at this; linarith
  · have := three_merge (a := a) (b := b) (c := c) (r := r) h0 h1 hW c0 x y; linarith
  · have := three_merge (a := a) (b := b) (c := c) (r := r) h0 h1 hW c0 x y; linarith

/-- **The three rule.** `V₃` bounds the outcome with three successes, `V₂` the sum of the three with two. -/
theorem three_pr {p W V₂ V₃ a b c : ℝ} {r : List ℝ} (h0 : 0 < p) (h1 : p ≤ 1 / 3) (hW : ∀ l, W ≤ pr p l 0) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (c0 : 0 ≤ c)
    (h3 : V₃ ≤ pr p r (a + b + c - p * (a + b + c)))
    (h2 : V₂ ≤ pr p r (a + b - p * (a + b + c)) + pr p r (a + c - p * (a + b + c)) + pr p r (b + c - p * (a + b + c))) :
    p ^ 3 * V₃ + p ^ 2 * (1 - p) * V₂ + p * (1 - p) ^ 2 * (2 * W) ≤ pr p (a :: b :: c :: r) 0 := by
  have q : 0 < 1 - p := by linarith
  have k := three_merge' (r := r) h0 h1 hW a0 b0 c0
  have n := pr_nonneg h0.le (by linarith) r (0 - p * (a + b + c))
  have e : pr p (a :: b :: c :: r) 0 = p ^ 3 * pr p r (a + b + c - p * (a + b + c)) +
      p ^ 2 * (1 - p) * (pr p r (a + b - p * (a + b + c)) + pr p r (a + c - p * (a + b + c)) + pr p r (b + c - p * (a + b + c))) +
      p * (1 - p) ^ 2 * (pr p r (a - p * (a + b + c)) + pr p r (b - p * (a + b + c)) + pr p r (c - p * (a + b + c))) + (1 - p) ^ 3 * pr p r (0 - p * (a + b + c)) := by
    simp only [pr_cons]
    ring_nf
  rw [e]
  have m1 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ p ^ 3)
  have m2 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ p ^ 2 * (1 - p))
  have m3 := mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ p * (1 - p) ^ 2)
  have m4 : 0 ≤ (1 - p) ^ 3 * pr p r (0 - p * (a + b + c)) := by positivity
  linarith

end KSums
