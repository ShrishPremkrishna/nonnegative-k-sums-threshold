import KSums.Part5

/-!
# Part 1: the spectral inequality for two disjoint copies

For all functions `f`, `g` of the sum, with `m = b (1 - b) / 2` and `D = b (1 + b) / 2`:
`|E f(X) g(X') + m E f g - (1 + m) Ef Eg| ≤ D √(Var f Var g)` (`spectral`). Induction on the list: one bit splits `f` into its mean over the bit
and its increment `u`, and the increments need `|α E(u u') + c E u(X) u'(X')| ≤ D |u| |u'|` for `(α, c) = (m, -b)` (`mixed`).
-/

namespace KSums

open Finset Real

/-- The mean of `f` over the first bit, as a function of the rest. -/
def avb (p w : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := (1 - p) * f (x - p * w) + p * f (x + (1 - p) * w)

/-- The increment of `f` in the first bit. -/
def inc (p w : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := f (x + (1 - p) * w) - f (x - p * w)

lemma ex2_add (p : ℝ) (F G : ℝ → ℝ → ℝ) (c : ℝ) (l : List ℝ) (x y : ℝ) :
    ex2 p (fun x y => F x y + c * G x y) l x y = ex2 p F l x y + c * ex2 p G l x y := by
  induction l generalizing x y with
  | nil => rfl
  | cons w l ih => simp only [ex2, ih]; ring

lemma ex2_shift (p : ℝ) (F : ℝ → ℝ → ℝ) (s t : ℝ) (l : List ℝ) (x y : ℝ) :
    ex2 p F l (x + s) (y + t) = ex2 p (fun x y => F (x + s) (y + t)) l x y := by
  induction l generalizing x y with
  | nil => rfl
  | cons w l ih =>
    simp only [ex2, ← ih]
    ring_nf

lemma ex_shift (p : ℝ) (f : ℝ → ℝ) (s : ℝ) (l : List ℝ) (x : ℝ) : ex p f l (x + s) = ex p (fun x => f (x + s)) l x := by
  induction l generalizing x with
  | nil => rfl
  | cons w l ih => simp only [ex, ← ih]; ring_nf

lemma ex_step (p w : ℝ) (f : ℝ → ℝ) (l : List ℝ) (x : ℝ) : ex p f (w :: l) x = ex p (avb p w f) l x := by
  have e : avb p w f = fun x => (1 - p) * f (x + -(p * w)) + p * f (x + (1 - p) * w) := by funext x; simp only [avb, sub_eq_add_neg]
  rw [e, ex_add, ex_mul, ex_mul, ← ex_shift, ← ex_shift]
  simp only [ex, smul_eq_mul, sub_eq_add_neg]

/-- One bit of the diagonal form. -/
lemma diag_step (p w : ℝ) (f g : ℝ → ℝ) (l : List ℝ) (x : ℝ) : ex p (fun x => f x * g x) (w :: l) x =
    ex p (fun x => avb p w f x * avb p w g x) l x + p * (1 - p) * ex p (fun x => inc p w f x * inc p w g x) l x := by
  rw [ex_step, ← ex_mul, ← ex_add]
  refine congrArg (fun f => ex p f l x) (funext fun x => ?_)
  simp only [avb, inc]; ring

/-- One bit of the disjoint form. -/
lemma pair_step (p w : ℝ) (f g : ℝ → ℝ) (l : List ℝ) (x : ℝ) : ex2 p (fun x y => f x * g y) (w :: l) x x =
    ex2 p (fun x y => avb p w f x * avb p w g y) l x x + -p ^ 2 * ex2 p (fun x y => inc p w f x * inc p w g y) l x x := by
  rw [← ex2_add]
  have e : ∀ F : ℝ → ℝ → ℝ, ex2 p F (w :: l) x x =
      ex2 p (fun x y => 0 + p * F (x + (1 - p) * w) (y + -(p * w)) + p * F (x + -(p * w)) (y + (1 - p) * w) +
        (1 - 2 * p) * F (x + -(p * w)) (y + -(p * w))) l x x := fun F => by
    have z : ∀ l x y, ex2 p (fun _ _ => 0) l x y = 0 := fun l => by
      induction l with
      | nil => intro x y; rfl
      | cons w l ih => intro x y; simp only [ex2, ih]; ring
    rw [ex2_add, ex2_add, ex2_add, z, ← ex2_shift, ← ex2_shift, ← ex2_shift]
    simp only [ex2, sub_eq_add_neg]; ring
  rw [e]
  refine congrArg (fun F => ex2 p F l x x) (funext fun x => funext fun y => ?_)
  simp only [avb, inc, sub_eq_add_neg]; ring

lemma ex_sq_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (f : ℝ → ℝ) (l : List ℝ) (x : ℝ) : 0 ≤ ex p (fun x => f x * f x) l x := by
  rw [← ex_const p (0 : ℝ) l x]; exact ex_mono h0 h1 (fun y => mul_self_nonneg _) l x

lemma sqrt_add_le {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) : √(a * b) + √(c * d) ≤ √((a + c) * (b + d)) := by
  refine le_sqrt_of_sq_le ?_
  have h1 := sq_sqrt (mul_nonneg ha hb)
  have h2 := sq_sqrt (mul_nonneg hc hd)
  have h3 : √(a * b) * √(c * d) ≤ (a * d + c * b) / 2 := by
    rw [← sqrt_mul (mul_nonneg ha hb), sqrt_le_left (by positivity)]
    nlinarith [sq_nonneg (a * d - c * b)]
  nlinarith

/-- The mixed form: the eigenvalues of the disjoint copy lie between `-b` and `1`. -/
lemma mixed {p b D α : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hb : b * (1 - p) = p) (b0 : 0 ≤ b) (b1 : b ≤ 1) (hD : 0 ≤ D) (l : List ℝ) :
    ∀ c : ℝ, |α + c| ≤ D → |α - b * c| ≤ D → ∀ (f g : ℝ → ℝ) (x : ℝ),
      |α * ex p (fun x => f x * g x) l x + c * ex2 p (fun x y => f x * g y) l x x| ≤
        D * √(ex p (fun x => f x * f x) l x * ex p (fun x => g x * g x) l x) := by
  have q0 : 0 ≤ 1 - p := by linarith
  induction l with
  | nil =>
    intro c hc _ f g x
    simp only [ex, ex2]
    rw [show f x * f x * (g x * g x) = (f x * g x) ^ 2 by ring, sqrt_sq_eq_abs, ← add_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)
  | cons w l ih =>
    intro c hc hc' f g x
    rw [diag_step, diag_step p w f f, diag_step p w g g, pair_step]
    have i1 := ih c hc hc' (avb p w f) (avb p w g) x
    have i2 := ih (-(b * c)) (by rwa [← sub_eq_add_neg]) (by
      rw [abs_le] at hc hc' ⊢
      constructor <;> nlinarith [mul_nonneg b0 (sub_nonneg.2 b1), mul_nonneg b0 b0]) (inc p w f) (inc p w g) x
    set A1 := ex p (fun x => avb p w f x * avb p w g x) l x
    set A2 := ex p (fun x => inc p w f x * inc p w g x) l x
    set B1 := ex2 p (fun x y => avb p w f x * avb p w g y) l x x
    set B2 := ex2 p (fun x y => inc p w f x * inc p w g y) l x x
    have e : α * (A1 + p * (1 - p) * A2) + c * (B1 + -p ^ 2 * B2) = (α * A1 + c * B1) + p * (1 - p) * (α * A2 + -(b * c) * B2) := by
      linear_combination (p * c * B2) * hb
    have pq : 0 ≤ p * (1 - p) := mul_nonneg h0 q0
    have s := sqrt_add_le (ex_sq_nonneg h0 h1 (avb p w f) l x) (ex_sq_nonneg h0 h1 (avb p w g) l x)
      (mul_nonneg pq (ex_sq_nonneg h0 h1 (inc p w f) l x)) (mul_nonneg pq (ex_sq_nonneg h0 h1 (inc p w g) l x))
    set E1 := ex p (fun x => inc p w f x * inc p w f x) l x
    set E2 := ex p (fun x => inc p w g x * inc p w g x) l x
    rw [show p * (1 - p) * E1 * (p * (1 - p) * E2) = (p * (1 - p)) ^ 2 * (E1 * E2) by ring, sqrt_mul (sq_nonneg _), sqrt_sq pq] at s
    rw [e]
    calc _ ≤ |α * A1 + c * B1| + p * (1 - p) * |α * A2 + -(b * c) * B2| := by
          refine (abs_add_le _ _).trans (le_of_eq ?_); rw [abs_mul (p * (1 - p)), abs_of_nonneg pq]
      _ ≤ D * √(ex p (fun x => avb p w f x * avb p w f x) l x * ex p (fun x => avb p w g x * avb p w g x) l x) + p * (1 - p) * (D * √(E1 * E2)) := by gcongr
      _ = D * (√(ex p (fun x => avb p w f x * avb p w f x) l x * ex p (fun x => avb p w g x * avb p w g x) l x) + p * (1 - p) * √(E1 * E2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left s hD

/-- The variance is nonnegative. -/
lemma var_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (f : ℝ → ℝ) (l : List ℝ) (x : ℝ) : 0 ≤ ex p (fun x => f x * f x) l x - ex p f l x ^ 2 := by
  have := ex_sq_nonneg h0 h1 (fun y => f y - ex p f l x) l x
  have e : ex p (fun y => (f y - ex p f l x) * (f y - ex p f l x)) l x = ex p (fun y => f y * f y + (-2 * ex p f l x) * f y + ex p f l x ^ 2) l x :=
    congrArg (fun f => ex p f l x) (funext fun y => by ring)
  rw [e, ex_add, ex_add, ex_mul, ex_const] at this; linarith

/-- The spectral inequality for all functions. -/
lemma spectral {p b D m : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hb : b * (1 - p) = p) (b0 : 0 ≤ b) (b1 : b ≤ 1) (hm : m = b * (1 - b) / 2)
    (hD : D = b * (1 + b) / 2) (l : List ℝ) : ∀ (f g : ℝ → ℝ) (x : ℝ),
      |ex2 p (fun x y => f x * g y) l x x + m * ex p (fun x => f x * g x) l x - (1 + m) * (ex p f l x * ex p g l x)| ≤
        D * √((ex p (fun x => f x * f x) l x - ex p f l x ^ 2) * (ex p (fun x => g x * g x) l x - ex p g l x ^ 2)) := by
  have D0 : 0 ≤ D := by rw [hD]; positivity
  have pq : 0 ≤ p * (1 - p) := mul_nonneg h0 (by linarith)
  induction l with
  | nil => intro f g x; simp only [ex, ex2]; ring_nf; simp
  | cons w l ih =>
    intro f g x
    rw [diag_step, diag_step p w f f, diag_step p w g g, pair_step, ex_step p w f, ex_step p w g]
    have i1 := ih (avb p w f) (avb p w g) x
    have i2 := mixed (α := m) h0 h1 hb b0 b1 D0 l (-b) (by rw [hm, hD, abs_le]; constructor <;> nlinarith) (by rw [hm, hD, abs_le]; constructor <;> nlinarith)
      (inc p w f) (inc p w g) x
    have v1 := var_nonneg h0 h1 (avb p w f) l x
    have v2 := var_nonneg h0 h1 (avb p w g) l x
    have w1 := ex_sq_nonneg h0 h1 (inc p w f) l x
    have w2 := ex_sq_nonneg h0 h1 (inc p w g) l x
    have s := sqrt_add_le v1 v2 (mul_nonneg pq w1) (mul_nonneg pq w2)
    set A1 := ex p (fun x => avb p w f x * avb p w g x) l x
    set A2 := ex p (fun x => inc p w f x * inc p w g x) l x
    set B1 := ex2 p (fun x y => avb p w f x * avb p w g y) l x x
    set B2 := ex2 p (fun x y => inc p w f x * inc p w g y) l x x
    set E1 := ex p (fun x => inc p w f x * inc p w f x) l x
    set E2 := ex p (fun x => inc p w g x * inc p w g x) l x
    set F1 := ex p (avb p w f) l x
    set F2 := ex p (avb p w g) l x
    set V1 := ex p (fun x => avb p w f x * avb p w f x) l x
    set V2 := ex p (fun x => avb p w g x * avb p w g x) l x
    rw [show p * (1 - p) * E1 * (p * (1 - p) * E2) = (p * (1 - p)) ^ 2 * (E1 * E2) by ring, sqrt_mul (sq_nonneg _), sqrt_sq pq] at s
    have e : B1 + -p ^ 2 * B2 + m * (A1 + p * (1 - p) * A2) - (1 + m) * (F1 * F2) =
        (B1 + m * A1 - (1 + m) * (F1 * F2)) + p * (1 - p) * (m * A2 + -b * B2) := by linear_combination (p * B2) * hb
    rw [e]
    calc _ ≤ |B1 + m * A1 - (1 + m) * (F1 * F2)| + p * (1 - p) * |m * A2 + -b * B2| := by
          refine (abs_add_le _ _).trans (le_of_eq ?_); rw [abs_mul (p * (1 - p)), abs_of_nonneg pq]
      _ ≤ D * √((V1 - F1 ^ 2) * (V2 - F2 ^ 2)) + p * (1 - p) * (D * √(E1 * E2)) := by gcongr
      _ = D * (√((V1 - F1 ^ 2) * (V2 - F2 ^ 2)) + p * (1 - p) * √(E1 * E2)) := by ring
      _ ≤ D * √((V1 - F1 ^ 2 + p * (1 - p) * E1) * (V2 - F2 ^ 2 + p * (1 - p) * E2)) := mul_le_mul_of_nonneg_left s D0
      _ = _ := by ring_nf

lemma bb_facts {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) : bb p * (1 - p) = p ∧ 0 ≤ bb p ∧ bb p ≤ 1 := by
  have q : 0 < 1 - p := by linarith
  refine ⟨by unfold bb; field_simp, div_nonneg h0 q.le, ?_⟩
  rw [bb, div_le_one q]; linarith

theorem part1 : Part1 := by
  intro p l A A' h0 h1 hA
  obtain ⟨hb, b0, b1⟩ := bb_facts h0.le h1
  have key := spectral h0.le (by linarith) hb b0 b1 rfl rfl l (ind A) (ind A') 0
  have i2 : ∀ B : Set ℝ, (fun x => ind B x * ind B x) = ind B := fun B => funext fun x => by unfold ind; split_ifs <;> norm_num
  have z : ex p (fun x => ind A x * ind A' x) l 0 = 0 := by
    have : (fun x => ind A x * ind A' x) = fun _ => 0 := funext fun x => by
      unfold ind
      by_cases h : x ∈ A
      · have := Set.disjoint_left.1 hA h; simp [this]
      · simp [h]
    rw [this, ex_const]
  rw [i2, i2, z, mul_zero, add_zero] at key
  have e : ∀ t : ℝ, t - t ^ 2 = t * (1 - t) := fun t => by ring
  rw [e, e] at key
  have := (abs_le.1 key).2
  simp only [cC, cD]; linarith

end KSums
