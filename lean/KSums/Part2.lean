import KSums.Part1

/-!
# Part 2: the star zone

`joint_ge`: given the first of two disjoint copies, the second is `-b` times the first plus a signed sum at bias `b = p / (1 - p)` over the
bits where the first is 0. So a bound for all such sums bounds the joint probability from below; Part 1 bounds it from above.
-/

namespace KSums

open Finset Real

/-- A lower bound for the joint mean, by the conditional law of the second copy. `acc` holds the bits already seen to be 0. -/
lemma joint_ge {p b c : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hb : b * (1 - p) = p) (A : Set ℝ) (g : ℝ → ℝ) (K T : ℝ)
    (h : ∀ x ∈ A, ∀ acc, sq2 acc ≤ T → c ≤ ex b g acc (K - b * x)) (l : List ℝ) :
    ∀ (acc : List ℝ) (x y : ℝ), sq2 acc + sq2 l ≤ T → y + b * x = K →
      c * ex p (ind A) l x ≤ ex b (fun y => ex2 p (fun x y => ind A x * g y) l x y) acc y := by
  induction l with
  | nil =>
    intro acc x y hT hK
    simp only [ex2, ex, ex_mul]
    unfold ind
    split_ifs with hx
    · have := h x hx acc (by simpa [sq2] using hT)
      rw [← hK, add_sub_cancel_right] at this; linarith
    · simp
  | cons w l ih =>
    intro acc x y hT hK
    have q0 : 0 ≤ 1 - p := by linarith
    have e : ex b (fun y => ex2 p (fun x y => ind A x * g y) (w :: l) x y) acc y =
        p * ex b (fun y => ex2 p (fun x y => ind A x * g y) l (x + (1 - p) * w) y) acc (y - p * w) +
          (1 - p) * ex b (fun y => ex2 p (fun x y => ind A x * g y) l (x - p * w) y) (w :: acc) (y + (b - p) * w) := by
      set F := fun (x y : ℝ) => ex2 p (fun x y => ind A x * g y) l x y
      have e1 : (fun y => ex2 p (fun x y => ind A x * g y) (w :: l) x y) = fun y =>
          p * F (x + (1 - p) * w) (y + -(p * w)) + (p * F (x - p * w) (y + (1 - p) * w) + (1 - 2 * p) * F (x - p * w) (y + -(p * w))) :=
        funext fun y => by simp only [ex2, F, sub_eq_add_neg]; ring
      rw [e1, ex_add, ex_add, ex_mul, ex_mul, ex_mul, ← ex_shift b (fun y => F (x + (1 - p) * w) y), ← ex_shift b (fun y => F (x - p * w) y),
        ← ex_shift b (fun y => F (x - p * w) y)]
      simp only [ex, smul_eq_mul]
      rw [show y + (b - p) * w - b * w = y + -(p * w) by ring, show y + (b - p) * w + (1 - b) * w = y + (1 - p) * w by ring,
        show y - p * w = y + -(p * w) by ring]
      linear_combination (ex b (fun y => F (x - p * w) y) acc (y + -(p * w)) - ex b (fun y => F (x - p * w) y) acc (y + (1 - p) * w)) * hb
    have sc := sq2_cons w l
    have i1 := ih acc (x + (1 - p) * w) (y - p * w) (by have := sq_nonneg w; linarith) (by linear_combination hK + w * hb)
    have i2 := ih (w :: acc) (x - p * w) (y + (b - p) * w) (by rw [sq2_cons]; linarith) (by linear_combination hK + w * hb)
    have e2 : ex p (ind A) (w :: l) x = (1 - p) * ex p (ind A) l (x - p * w) + p * ex p (ind A) l (x + (1 - p) * w) := rfl
    rw [e, e2]
    linarith [mul_le_mul_of_nonneg_left i1 h0, mul_le_mul_of_nonneg_left i2 q0]

/-- The case that is used. -/
lemma joint_ge_zero {p c : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) (A A' : Set ℝ) (l : List ℝ)
    (h : ∀ x ∈ A, ∀ acc, sq2 acc ≤ sq2 l → c ≤ ex (bb p) (ind A') acc (-(bb p * x))) :
    c * ex p (ind A) l 0 ≤ ex2 p (fun x y => ind A x * ind A' y) l 0 0 := by
  have := joint_ge h0 (by linarith) (bb_facts h0 h1).1 A (ind A') 0 (sq2 l) (fun x hx acc ha => by rw [zero_sub]; exact h x hx acc ha) l [] 0 0
    (by simp [sq2]) (by simp)
  exact this

/-- `pr` as the mean of an indicator. -/
lemma pr_eq_ind (p : ℝ) (l : List ℝ) (z s : ℝ) : ex p (ind (Set.Ici s)) l z = pr p l (z - s) := by
  rw [pr, sub_eq_add_neg, ex_shift]
  refine congrArg (fun f => ex p f l z) (funext fun y => ?_)
  unfold ind; simp only [Set.mem_Ici]; split_ifs <;> first | rfl | (exfalso; linarith)

lemma ex_Iio (p : ℝ) (l : List ℝ) (z s : ℝ) : ex p (ind (Set.Iio s)) l z = 1 - pr p l (z - s) := by
  rw [← pr_eq_ind, eq_sub_iff_add_eq, ← ex_add]
  refine Eq.trans (congrArg (fun f => ex p f l z) (funext fun y => ?_)) (ex_const p (1 : ℝ) l z)
  unfold ind; simp only [Set.mem_Ici, Set.mem_Iio]; split_ifs <;> first | (exfalso; linarith) | norm_num

lemma pr_mono {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (l : List ℝ) {z z' : ℝ} (h : z ≤ z') : pr p l z ≤ pr p l z' := by
  have e : z' = z + (z' - z) := by ring
  rw [e, pr, pr, ex_shift]
  exact ex_mono h0 h1 (fun y => by split_ifs <;> first | (exfalso; linarith) | norm_num) l z

/-- Part 1 for a lower and an upper tail, divided by the probability of the lower tail. -/
lemma tails (P1 : Part1) {p c L U s t : ℝ} (h0 : 0 < p) (h1 : p ≤ 1 / 2) (l : List ℝ) (hst : s < t) (hL : ex p (ind (Set.Iio s)) l 0 = L)
    (hU : ex p (ind (Set.Ici t)) l 0 = U) (L0 : 0 < L)
    (h : ∀ x < s, ∀ acc, sq2 acc ≤ sq2 l → c ≤ pr (bb p) acc (-(bb p * x) - t)) :
    c ≤ cC p * U + cD p * √((1 - L) * U * (1 - U) / L) := by
  have up := P1 p l (Set.Iio s) (Set.Ici t) h0 h1 (Set.disjoint_left.2 fun x hx hx' => by
    simp only [Set.mem_Iio, Set.mem_Ici] at hx hx'; linarith)
  have lo := joint_ge_zero (c := c) h0.le h1 (Set.Iio s) (Set.Ici t) l fun x hx acc ha => by rw [pr_eq_ind]; exact h x hx acc ha
  rw [hL, hU] at up
  rw [hL] at lo
  have e : √(L * (1 - L) * (U * (1 - U))) = L * √((1 - L) * U * (1 - U) / L) := by
    rw [show L * (1 - L) * (U * (1 - U)) = L ^ 2 * ((1 - L) * U * (1 - U) / L) by field_simp, sqrt_mul (sq_nonneg L), sqrt_sq L0.le]
  rw [e] at up
  refine le_of_mul_le_mul_right ?_ L0
  linarith

theorem part2 : Part2 := by
  intro P1 p h L₁ δ η p1 p2 _ _ hh ok w r hw hL₁ hpr
  by_contra hc
  push Not at hc
  have h0 : 0 < p := by linarith
  have q0 : 0 < 1 - p := by linarith
  obtain ⟨hb, b0, b1⟩ := bb_facts h0.le (by linarith)
  have hL : ex p (ind (Set.Iio (-((1 - p) * w)))) r 0 = 1 - pr p r ((1 - p) * w) := by rw [ex_Iio, zero_sub, neg_neg]
  have hU : ex p (ind (Set.Ici (p * w))) r 0 = pr p r (-(p * w)) := by rw [pr_eq_ind, zero_sub]
  set L := 1 - pr p r ((1 - p) * w)
  set U := pr p r (-(p * w))
  have total : (1 - p) * U + p * (1 - L) < tgt p + η := by
    rw [pr_cons, zero_sub, zero_add] at hpr
    have : 1 - L = pr p r ((1 - p) * w) := by simp only [L]; ring
    rw [this]; exact hpr
  have lt := ok L U (by simp only [L]; linarith) (by simp only [L]; linarith) (pr_nonneg h0.le (by linarith) r _) (pr_le_one h0.le (by linarith) r _) (by linarith)
  refine absurd (tails P1 h0 (by linarith) r ?_ hL hU (by simp only [L]; linarith) fun x hx acc _ => ?_) (not_le.2 lt)
  · have : 0 < (1 - p) * w := mul_pos q0 hw
    have : 0 < p * w := mul_pos h0 hw
    linarith
  · refine (hh acc).trans (pr_mono b0 b1 acc ?_)
    have h1 := mul_le_mul_of_nonneg_left hx.le b0
    have h2 : bb p * -((1 - p) * w) = -(p * w) := by linear_combination (-w) * hb
    rw [h2] at h1; linarith

end KSums
