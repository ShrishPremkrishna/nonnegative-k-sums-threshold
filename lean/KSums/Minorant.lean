import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Algebra.Order.Star.Real

/-!
# A trigonometric minorant of the step function

For even `N = 2 n` the trigonometric polynomial `tpoly n` of degree below `N` satisfies `tpoly n x ≤ 0` on
`[-1/2, 0]` and `tpoly n x ≤ 1` everywhere (Selberg's extremal polynomial, with an elementary proof).
-/

open Real Finset

namespace KSums

/-- Coefficients: cosine for even `k`, sine for odd `k`. -/
noncomputable def coef (n k : ℕ) : ℝ :=
  if Even k then 2 / (2 * n) * (1 - k / (2 * n))
  else 2 / (2 * n) * (1 - k / (2 * n)) * (cos (π * k / (2 * n)) / sin (π * k / (2 * n)))
    + 2 / ((2 * n) ^ 2 * sin (π / (2 * n)))

/-- The `k`-th term as a function of the angle `θ = 2 π k x`. -/
noncomputable def wave (k : ℕ) (θ : ℝ) : ℝ := if Even k then -cos θ else sin θ

/-- The minorant. -/
noncomputable def tpoly (n : ℕ) (x : ℝ) : ℝ :=
  1 / 2 - 1 / (2 * n) + ∑ k ∈ Ico 1 (2 * n), coef n k * wave k (2 * π * k * x)

/-! ### Telescoping sums -/

lemma sin_mul_dirichlet (b : ℝ) (m : ℕ) :
    sin b * (1 + 2 * ∑ k ∈ Ico 1 (m + 1), cos (2 * k * b)) = sin ((2 * m + 1) * b) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_Ico_succ_top (by omega)]
    have h : sin ((2 * ((m + 1 : ℕ) : ℝ) + 1) * b) - sin ((2 * m + 1) * b)
        = 2 * sin b * cos (2 * ((m + 1 : ℕ) : ℝ) * b) := by
      rw [sin_sub_sin]; push_cast
      rw [show ((2 * ((m : ℝ) + 1) + 1) * b - (2 * m + 1) * b) / 2 = b by ring,
        show ((2 * ((m : ℝ) + 1) + 1) * b + (2 * m + 1) * b) / 2 = 2 * (m + 1) * b by ring]
    linear_combination ih - h

lemma sq_sin_succ (b : ℝ) (m : ℝ) :
    sin ((m + 1) * b) ^ 2 - sin (m * b) ^ 2 = sin b * sin ((2 * m + 1) * b) := by
  have h1 : sin b = sin ((m + 1) * b) * cos (m * b) - cos ((m + 1) * b) * sin (m * b) := by
    rw [← sin_sub]; ring_nf
  have h2 : sin ((2 * m + 1) * b) = sin ((m + 1) * b) * cos (m * b) + cos ((m + 1) * b) * sin (m * b) := by
    rw [← sin_add]; ring_nf
  rw [h1, h2]
  have e1 := sin_sq_add_cos_sq ((m + 1) * b)
  have e2 := sin_sq_add_cos_sq (m * b)
  linear_combination sin (m * b) ^ 2 * e1 - sin ((m + 1) * b) ^ 2 * e2

/-- The Fejér kernel in closed form. -/
lemma fejer (b : ℝ) (m : ℕ) :
    sin b ^ 2 * (m + 2 * ∑ k ∈ Ico 1 m, ((m : ℝ) - k) * cos (2 * k * b)) = sin (m * b) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : ∑ k ∈ Ico 1 (m + 1), (((m + 1 : ℕ) : ℝ) - k) * cos (2 * k * b)
        = ∑ k ∈ Ico 1 m, ((m : ℝ) - k) * cos (2 * k * b) + ∑ k ∈ Ico 1 (m + 1), cos (2 * k * b) := by
      have : ∑ k ∈ Ico 1 (m + 1), ((m : ℝ) - k) * cos (2 * k * b)
          = ∑ k ∈ Ico 1 m, ((m : ℝ) - k) * cos (2 * k * b) := by
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp
        · rw [sum_Ico_succ_top (by omega)]; simp
      rw [← this, ← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      push_cast; ring
    have h2 := sq_sin_succ b m
    have h3 := sin_mul_dirichlet b m
    rw [h1]; push_cast
    linear_combination ih - h2 + sin b * h3

/-- The odd sine sum in closed form. -/
lemma odd_sine_sum (b : ℝ) (n : ℕ) :
    sin b * ∑ i ∈ range n, sin ((2 * i + 1) * b) = sin (n * b) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have := sq_sin_succ b n
    push_cast
    linear_combination ih - this

lemma tele_cos (a y : ℝ) (m : ℕ) :
    2 * sin a * ∑ j ∈ range m, cos (y + 2 * j * a) = sin (y + (2 * m - 1) * a) - sin (y - a) := by
  induction m with
  | zero => simp; ring_nf
  | succ m ih =>
    rw [sum_range_succ, mul_add, ih]
    have h : sin (y + (2 * ((m + 1 : ℕ) : ℝ) - 1) * a) - sin (y + (2 * m - 1) * a)
        = 2 * sin a * cos (y + 2 * m * a) := by
      rw [sin_sub_sin]; push_cast
      rw [show (y + (2 * ((m : ℝ) + 1) - 1) * a - (y + (2 * m - 1) * a)) / 2 = a by ring,
        show (y + (2 * ((m : ℝ) + 1) - 1) * a + (y + (2 * m - 1) * a)) / 2 = y + 2 * m * a by ring]
    linear_combination -h

/-! ### The minorant as a sum of Fejér kernels -/

/-- The Fejér kernel of degree below `2 n`, of mean `1 / (2 n)`. -/
noncomputable def fe (n : ℕ) (x : ℝ) : ℝ :=
  1 / (2 * n) + ∑ k ∈ Ico 1 (2 * n), 2 / (2 * n) * (1 - k / (2 * n)) * cos (2 * π * k * x)

lemma fe_neg (n : ℕ) (x : ℝ) : fe n (-x) = fe n x := by simp [fe]

lemma fe_mul {n : ℕ} (hn : 0 < n) (x : ℝ) :
    (2 * n : ℝ) ^ 2 * sin (π * x) ^ 2 * fe n x = sin (2 * n * (π * x)) ^ 2 := by
  have h := fejer (π * x) (2 * n)
  push_cast at h
  rw [← h, fe]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have : (2 * n : ℝ) ^ 2 * (1 / (2 * n) + ∑ k ∈ Ico 1 (2 * n), 2 / (2 * n) * (1 - k / (2 * n)) * cos (2 * π * k * x))
      = 2 * n + 2 * ∑ k ∈ Ico 1 (2 * n), ((2 * n : ℝ) - k) * cos (2 * k * (π * x)) := by
    rw [mul_add, mul_sum, mul_sum]
    congr 1
    · field_simp
    · refine sum_congr rfl fun k _ => ?_
      rw [show 2 * π * k * x = 2 * k * (π * x) by ring]
      field_simp
  linear_combination sin (π * x) ^ 2 * this

lemma angle_pos {n k : ℕ} (hk : k ∈ Ico 1 (2 * n)) : 0 < sin (π * k / (2 * n)) := by
  rw [mem_Ico] at hk
  have h1 : (0 : ℝ) < k := by exact_mod_cast hk.1
  have h2 : (k : ℝ) < 2 * n := by exact_mod_cast hk.2
  have h3 : (0 : ℝ) < 2 * n := h1.trans h2
  refine sin_pos_of_pos_of_lt_pi (by positivity) ?_
  rw [div_lt_iff₀ h3]
  exact mul_lt_mul_of_pos_left h2 pi_pos

/-- Sum of a wave over half of the nodes. -/
lemma half_nodes {n k : ℕ} (hk : k ∈ Ico 1 (2 * n)) (x : ℝ) :
    ∑ j ∈ range n, cos (2 * π * k * (x - j / (2 * n))) - cos (2 * π * k * x)
      = if Even k then -cos (2 * π * k * x)
        else cos (π * k / (2 * n)) / sin (π * k / (2 * n)) * sin (2 * π * k * x) := by
  have hs := angle_pos hk
  have hn : (n : ℝ) ≠ 0 := by
    rw [mem_Ico] at hk; have : n ≠ 0 := by omega
    exact_mod_cast this
  set a := π * k / (2 * n) with ha
  have ha2 : 2 * n * a = k * π := by rw [ha]; field_simp
  have t := tele_cos (-a) (2 * π * k * x) n
  have e : ∀ j : ℕ, 2 * π * k * (x - j / (2 * n)) = 2 * π * k * x + 2 * j * -a := fun j => by
    rw [ha]; field_simp; ring
  simp_rw [e]
  set C := ∑ j ∈ range n, cos (2 * π * k * x + 2 * j * -a)
  set y := 2 * π * k * x
  have t2 : sin (y + (2 * n - 1) * -a) = (-1) ^ k * sin (y + a) := by
    rw [show y + (2 * n - 1) * -a = y + a - k * π by rw [← ha2]; ring, sin_sub_nat_mul_pi]
  rw [t2, sin_neg, sub_neg_eq_add, sin_add] at t
  split_ifs with hev
  · rw [hev.neg_one_pow] at t
    have : sin a * C = 0 := by linear_combination -t / 2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hs.ne'
    · rw [h]; ring
  · rw [(Nat.not_even_iff_odd.1 hev).neg_one_pow] at t
    field_simp
    linear_combination -t / 2

lemma odd_part (n : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Ico 1 (2 * n), (if Even k then 0 else f k) = ∑ i ∈ range n, f (2 * i + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← ih, show 2 * (n + 1) = 2 * n + 1 + 1 by ring]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [sum_Ico_succ_top (by omega), sum_Ico_succ_top (by omega)]
      simp

lemma tpoly_eq {n : ℕ} (hn : 0 < n) (x : ℝ) :
    tpoly n x = ∑ j ∈ range n, fe n (x - j / (2 * n)) - fe n x
      + 2 / ((2 * n) ^ 2 * sin (π / (2 * n))) * ∑ i ∈ range n, sin ((2 * i + 1) * (2 * π * x)) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 := odd_part n fun k => sin (2 * π * k * x)
  have h2 : ∑ i ∈ range n, sin ((2 * i + 1) * (2 * π * x)) = ∑ k ∈ Ico 1 (2 * n), (if Even k then 0 else sin (2 * π * k * x)) := by
    rw [h1]; refine sum_congr rfl fun i _ => ?_
    push_cast; ring_nf
  rw [h2, mul_sum]
  simp only [fe, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  rw [sum_comm]
  simp_rw [← mul_sum]
  have h3 : ∑ k ∈ Ico 1 (2 * n), coef n k * wave k (2 * π * k * x)
      = ∑ k ∈ Ico 1 (2 * n), 2 / (2 * n) * (1 - k / (2 * n)) * ∑ j ∈ range n, cos (2 * π * k * (x - j / (2 * n)))
        - ∑ k ∈ Ico 1 (2 * n), 2 / (2 * n) * (1 - k / (2 * n)) * cos (2 * π * k * x)
        + ∑ k ∈ Ico 1 (2 * n), 2 / ((2 * n) ^ 2 * sin (π / (2 * n))) * (if Even k then 0 else sin (2 * π * k * x)) := by
    rw [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    have := half_nodes hk x
    unfold coef wave
    split_ifs at this ⊢
    · linear_combination -(2 / (2 * n : ℝ) * (1 - k / (2 * n))) * this
    · linear_combination -(2 / (2 * n : ℝ) * (1 - k / (2 * n))) * this
  have h4 : (n : ℝ) * (1 / (2 * n)) = 1 / 2 := by field_simp
  rw [tpoly, h3, ← mul_sum]
  linear_combination -h4

/-- The kernels at all nodes add up to one. -/
lemma fe_partition {n : ℕ} (hn : 0 < n) (x : ℝ) : ∑ j ∈ range (2 * n), fe n (x - j / (2 * n)) = 1 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [fe, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  rw [sum_comm]
  simp_rw [← mul_sum]
  rw [sum_eq_zero, add_zero]
  · push_cast; field_simp
  intro k hk
  have hs := angle_pos hk
  set a := π * k / (2 * n) with ha
  have ha2 : 2 * n * a = k * π := by rw [ha]; field_simp
  have t := tele_cos (-a) (2 * π * k * x) (2 * n)
  have e : ∀ j : ℕ, 2 * π * k * (x - j / (2 * n)) = 2 * π * k * x + 2 * j * -a := fun j => by
    rw [ha]; field_simp; ring
  simp_rw [e]
  set C := ∑ j ∈ range (2 * n), cos (2 * π * k * x + 2 * j * -a)
  have t2 : sin (2 * π * k * x + (2 * ((2 * n : ℕ) : ℝ) - 1) * -a) = sin (2 * π * k * x + a) := by
    rw [← sin_sub_nat_mul_two_pi (2 * π * k * x + a) k]
    congr 1; push_cast; linear_combination -2 * ha2
  rw [t2, sin_neg, sub_neg_eq_add, sub_self] at t
  have : C = 0 := by
    rcases mul_eq_zero.1 t with h | h
    · linarith
    · exact h
  rw [this, mul_zero]

/-! ### The two cotangent comparisons -/

lemma cot_sub {a b : ℝ} (ha : sin a ≠ 0) (hb : sin b ≠ 0) :
    cos a / sin a - cos b / sin b = sin (b - a) / (sin a * sin b) := by
  rw [sin_sub]; field_simp

lemma cot_add_tan {b : ℝ} (hs : 0 < sin b) (hc : 0 < cos b) :
    cos b / sin b + sin b / cos b = 2 / sin (2 * b) := by
  rw [sin_two_mul]; field_simp
  linear_combination sin_sq_add_cos_sq b

lemma tele (G : ℕ → ℝ) {m n : ℕ} (h : m ≤ n) : ∑ j ∈ Ico m n, (G j - G (j + 1)) = G m - G n := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hn ih => rw [sum_Ico_succ_top hn, ih]; ring

lemma upper_nodes {n : ℕ} (hn : 0 < n) {b : ℝ} (h0 : 0 < b) (h1 : b < π / 2) :
    ∑ j ∈ Ico 1 n, 1 / sin (b + j * (π / (2 * n))) ^ 2 ≤ 2 / (sin (2 * b) * sin (π / (2 * n))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set e := π / (2 * n) with he
  have e0 : 0 < e := by positivity
  have e1 : n * e = π / 2 := by rw [he]; field_simp
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have e2 : e ≤ π / 2 := by nlinarith
  have se : 0 < sin e := sin_pos_of_pos_of_lt_pi e0 (by linarith)
  have sh : 0 < sin (e / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have sb : 0 < sin b := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have cb : 0 < cos b := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  let G : ℕ → ℝ := fun j => cos (b + (j - 1 / 2) * e) / sin (b + (j - 1 / 2) * e)
  have pos : ∀ j : ℕ, 1 ≤ j → j ≤ n → 0 < sin (b + (j - 1 / 2) * e) := fun j j1 j2 => by
    have j1' : (1 : ℝ) ≤ j := by exact_mod_cast j1
    have j2' : (j : ℝ) ≤ n := by exact_mod_cast j2
    exact sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)
  have step : ∀ j ∈ Ico 1 n, 1 / sin (b + j * e) ^ 2 ≤ 1 / sin e * (G j - G (j + 1)) := fun j hj => by
    rw [mem_Ico] at hj
    have p1 := pos j hj.1 hj.2.le
    have p2 := pos (j + 1) (by omega) hj.2
    have j1' : (1 : ℝ) ≤ j := by exact_mod_cast hj.1
    have j2' : (j : ℝ) ≤ n := by exact_mod_cast hj.2.le
    have p3 : 0 < sin (b + j * e) := sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)
    have h := cot_sub p1.ne' p2.ne'
    have a1 : sin (b + (((j + 1 : ℕ) : ℝ) - 1 / 2) * e - (b + (j - 1 / 2) * e)) = sin e := by
      congr 1; push_cast; ring
    have a2 : sin (b + (j - 1 / 2) * e) * sin (b + (((j + 1 : ℕ) : ℝ) - 1 / 2) * e) ≤ sin (b + j * e) ^ 2 := by
      have b1 : sin (b + (j - 1 / 2) * e) = sin (b + j * e) * cos (e / 2) - cos (b + j * e) * sin (e / 2) := by
        rw [← sin_sub]; congr 1; ring
      have b2 : sin (b + (((j + 1 : ℕ) : ℝ) - 1 / 2) * e) = sin (b + j * e) * cos (e / 2) + cos (b + j * e) * sin (e / 2) := by
        rw [← sin_add]; congr 1; push_cast; ring
      rw [b1, b2]
      have c1 := sin_sq_add_cos_sq (e / 2)
      have c2 := sin_sq_add_cos_sq (b + j * e)
      nlinarith [sq_nonneg (sin (e / 2))]
    simp only [G]
    rw [h, a1]
    calc 1 / sin (b + j * e) ^ 2 ≤ 1 / (sin (b + (j - 1 / 2) * e) * sin (b + (((j + 1 : ℕ) : ℝ) - 1 / 2) * e)) :=
          one_div_le_one_div_of_le (mul_pos p1 p2) a2
      _ = _ := by field_simp
  refine (sum_le_sum step).trans ?_
  rw [← mul_sum, tele G hn]
  have g1 : G 1 ≤ cos b / sin b := by
    have p1 := pos 1 le_rfl hn
    have h := cot_sub sb.ne' p1.ne'
    have : 0 ≤ sin (b + (((1 : ℕ) : ℝ) - 1 / 2) * e - b) / (sin b * sin (b + (((1 : ℕ) : ℝ) - 1 / 2) * e)) := by
      rw [show b + (((1 : ℕ) : ℝ) - 1 / 2) * e - b = e / 2 by push_cast; ring]; positivity
    simp only [G]; linarith
  have g2 : -G n ≤ sin b / cos b := by
    have c1 : 0 < cos (b - e / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have a : b + ((n : ℝ) - 1 / 2) * e = b - e / 2 + π / 2 := by rw [← e1]; ring
    simp only [G]
    rw [a, cos_add_pi_div_two, sin_add_pi_div_two]
    have h : sin b / cos b - sin (b - e / 2) / cos (b - e / 2) = sin (e / 2) / (cos b * cos (b - e / 2)) := by
      have : sin (e / 2) = sin b * cos (b - e / 2) - cos b * sin (b - e / 2) := by
        rw [← sin_sub]; congr 1; ring
      rw [this, div_sub_div _ _ cb.ne' c1.ne']
    have : 0 ≤ sin (e / 2) / (cos b * cos (b - e / 2)) := by positivity
    have h' : -(-sin (b - e / 2) / cos (b - e / 2)) = sin (b - e / 2) / cos (b - e / 2) := by ring
    linarith
  have ct := cot_add_tan sb cb
  calc 1 / sin e * (G 1 - G n) ≤ 1 / sin e * (2 / sin (2 * b)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    _ = _ := by rw [div_mul_div_comm]; ring_nf

lemma lower_nodes {n : ℕ} (hn : 0 < n) {b : ℝ} (h0 : 0 < b) (h1 : b < π / 2) :
    2 / (sin (2 * b) * sin (π / (2 * n))) ≤ ∑ j ∈ range (n + 1), 1 / sin (b + j * (π / (2 * n))) ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set e := π / (2 * n) with he
  have e0 : 0 < e := by positivity
  have e1 : n * e = π / 2 := by rw [he]; field_simp
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have e2 : e ≤ π / 2 := by nlinarith
  have se : 0 < sin e := sin_pos_of_pos_of_lt_pi e0 (by linarith)
  have sb : 0 < sin b := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have cb : 0 < cos b := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  let G : ℕ → ℝ := fun j => cos (b + j * e) / sin (b + j * e)
  let A : ℕ → ℝ := fun j => 1 / sin (b + j * e) ^ 2
  have A0 : ∀ j, 0 ≤ A j := fun j => by positivity
  have pos : ∀ j : ℕ, j ≤ n → 0 < sin (b + j * e) := fun j j2 => by
    have j2' : (j : ℝ) ≤ n := by exact_mod_cast j2
    have j0 : (0 : ℝ) ≤ j := by positivity
    exact sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  have step : ∀ j ∈ Ico 0 n, 1 / sin e * (G j - G (j + 1)) ≤ 1 / 2 * A j + 1 / 2 * A (j + 1) := fun j hj => by
    rw [mem_Ico] at hj
    have p1 := pos j hj.2.le
    have p2 := pos (j + 1) hj.2
    have h := cot_sub p1.ne' p2.ne'
    have a1 : sin (b + ((j + 1 : ℕ) : ℝ) * e - (b + j * e)) = sin e := by
      congr 1; push_cast; ring
    simp only [G, A]
    rw [h, a1]
    set u := sin (b + j * e)
    set w := sin (b + ((j + 1 : ℕ) : ℝ) * e)
    have : 1 / sin e * (sin e / (u * w)) = (1 / u) * (1 / w) := by field_simp
    rw [this]
    have := sq_nonneg (1 / u - 1 / w)
    have x1 : 1 / u ^ 2 = (1 / u) ^ 2 := by ring
    have x2 : 1 / w ^ 2 = (1 / w) ^ 2 := by ring
    rw [x1, x2]; linarith
  have s := sum_le_sum step
  rw [← mul_sum, tele G (Nat.zero_le n), sum_add_distrib, ← mul_sum, ← mul_sum, ← range_eq_Ico] at s
  have s1 : ∑ j ∈ range n, A j ≤ ∑ j ∈ range (n + 1), A j := by rw [sum_range_succ]; linarith [A0 n]
  have s2 : ∑ j ∈ range n, A (j + 1) ≤ ∑ j ∈ range (n + 1), A j := by rw [sum_range_succ']; linarith [A0 0]
  have ct := cot_add_tan sb cb
  have g : G 0 - G n = 2 / sin (2 * b) := by
    simp only [G]
    rw [e1, cos_add_pi_div_two, sin_add_pi_div_two, ← ct]; simp; ring
  rw [g] at s
  calc 2 / (sin (2 * b) * sin e) = 1 / sin e * (2 / sin (2 * b)) := by rw [div_mul_div_comm]; ring_nf
    _ ≤ _ := by simp only [A] at s s1 s2 ⊢; linarith

/-! ### The minorant property -/

lemma tpoly_neg_of_pos {n : ℕ} (hn : 0 < n) {x : ℝ} (h0 : 0 < x) (h1 : x < 1 / 2) : tpoly n (-x) ≤ 0 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have b0 : 0 < π * x := by positivity
  have b1 : π * x < π / 2 := by nlinarith [pi_pos]
  set b := π * x with hb
  set e := π / (2 * n) with he
  have e0 : 0 < e := by positivity
  have e1 : n * e = π / 2 := by rw [he]; field_simp
  have se : 0 < sin e := sin_pos_of_pos_of_lt_pi e0 (by nlinarith)
  have s2 : 0 < sin (2 * b) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have odd := odd_sine_sum (2 * b) n
  have F : ∀ j ∈ Ico 1 n, fe n (-x - j / (2 * n)) = sin (2 * n * b) ^ 2 / (2 * n) ^ 2 * (1 / sin (b + j * e) ^ 2) := fun j hj => by
    rw [mem_Ico] at hj
    have j2 : (j : ℝ) ≤ n := by exact_mod_cast hj.2.le
    have p : 0 < sin (b + j * e) := sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
    have h := fe_mul hn (x + j / (2 * n))
    rw [show π * (x + j / (2 * n)) = b + j * e by rw [hb, he]; ring,
      show 2 * n * (b + j * e) = 2 * n * b + j * π by linear_combination 2 * (j : ℝ) * e1, sin_add_nat_mul_pi, mul_pow ((-1 : ℝ) ^ j)] at h
    have sg : ((-1 : ℝ) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    rw [sg, one_mul] at h
    rw [show -x - (j : ℝ) / (2 * n) = -(x + j / (2 * n)) by ring, fe_neg, ← h]; field_simp
  rw [tpoly_eq hn, range_eq_Ico, sum_eq_sum_Ico_succ_bot hn]
  simp only [zero_add]
  rw [sum_congr rfl F, ← mul_sum]
  have up := upper_nodes hn b0 b1
  have O : ∑ i ∈ Ico 0 n, sin ((2 * (i : ℝ) + 1) * (2 * π * -x)) = -(sin (2 * n * b) ^ 2 / sin (2 * b)) := by
    rw [← range_eq_Ico, show 2 * (n : ℝ) * b = n * (2 * b) by ring, ← odd, mul_div_cancel_left₀ _ s2.ne', ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sin_neg]; congr 1; rw [hb]; ring
  rw [O]
  have := mul_le_mul_of_nonneg_left up (by positivity : 0 ≤ sin (2 * n * b) ^ 2 / (2 * n : ℝ) ^ 2)
  have e3 : sin (2 * n * b) ^ 2 / (2 * n : ℝ) ^ 2 * (2 / (sin (2 * b) * sin e))
      = 2 / ((2 * n) ^ 2 * sin e) * (sin (2 * n * b) ^ 2 / sin (2 * b)) := by field_simp
  have e4 : (-x - ((0 : ℕ) : ℝ) / (2 * n)) = -x := by simp
  rw [e4]
  linarith

lemma tpoly_le_of_pos {n : ℕ} (hn : 0 < n) {x : ℝ} (h0 : 0 < x) (h1 : x < 1 / 2) : tpoly n x ≤ 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have b0 : 0 < π * x := by positivity
  have b1 : π * x < π / 2 := by nlinarith [pi_pos]
  set b := π * x with hb
  set e := π / (2 * n) with he
  have e0 : 0 < e := by positivity
  have e1 : n * e = π / 2 := by rw [he]; field_simp
  have se : 0 < sin e := sin_pos_of_pos_of_lt_pi e0 (by nlinarith)
  have s2 : 0 < sin (2 * b) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have odd := odd_sine_sum (2 * b) n
  set c := sin (2 * n * b) ^ 2 / (2 * n : ℝ) ^ 2 with hc
  have key : ∀ (i : ℕ) (y : ℝ), i ≤ n → sin (π * y) ^ 2 = sin (b + i * e) ^ 2 → sin (2 * n * (π * y)) ^ 2 = sin (2 * n * b) ^ 2 →
      fe n y = c * (1 / sin (b + i * e) ^ 2) := fun i y hi h2 h3 => by
    have j2 : (i : ℝ) ≤ n := by exact_mod_cast hi
    have p : 0 < sin (b + i * e) := sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
    have h := fe_mul hn y
    rw [h2, h3] at h
    rw [hc, ← h]; field_simp
  have sg : ∀ j : ℕ, ((-1 : ℝ) ^ j) ^ 2 = 1 := fun j => by rw [← pow_mul, mul_comm, pow_mul]; simp
  have F0 : fe n x = c * (1 / sin (b + ((0 : ℕ) : ℝ) * e) ^ 2) := key 0 x (Nat.zero_le n) (by simp [hb]) rfl
  have F : ∀ i ∈ range n, fe n (x - ((2 * n - 1 - i : ℕ) : ℝ) / (2 * n)) = c * (1 / sin (b + ((i + 1 : ℕ) : ℝ) * e) ^ 2) := fun i hi => by
    rw [mem_range] at hi
    have cj : ((2 * n - 1 - i : ℕ) : ℝ) = 2 * n - 1 - i := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    have a : π * (x - ((2 * n - 1 - i : ℕ) : ℝ) / (2 * n)) = b + ((i + 1 : ℕ) : ℝ) * e - π := by
      rw [cj, hb, he]; push_cast; field_simp; ring
    refine key (i + 1) _ hi ?_ ?_
    · rw [a, sin_sub_pi]; ring
    · rw [a, show 2 * n * (b + ((i + 1 : ℕ) : ℝ) * e - π) = 2 * n * b + (i + 1 : ℕ) * π - n * (2 * π) by
        linear_combination 2 * ((i + 1 : ℕ) : ℝ) * e1, sin_sub_nat_mul_two_pi, sin_add_nat_mul_pi, mul_pow ((-1 : ℝ) ^ (i + 1)), sg, one_mul]
  have part := fe_partition hn x
  have split : ∑ j ∈ range (2 * n), fe n (x - j / (2 * n))
      = ∑ j ∈ range n, fe n (x - j / (2 * n)) + ∑ i ∈ range n, c * (1 / sin (b + ((i + 1 : ℕ) : ℝ) * e) ^ 2) := by
    rw [← sum_range_add_sum_Ico _ (by omega : n ≤ 2 * n)]
    congr 1
    rw [← sum_congr rfl F]
    refine (sum_nbij' (fun i => 2 * n - 1 - i) (fun i => 2 * n - 1 - i) ?_ ?_ ?_ ?_ ?_).symm
    · intro i hi; rw [mem_range] at hi; rw [mem_Ico]; omega
    · intro i hi; rw [mem_Ico] at hi; rw [mem_range]; omega
    · intro i hi; rw [mem_range] at hi; omega
    · intro i hi; rw [mem_Ico] at hi; omega
    · intro i _; rfl
  have low := lower_nodes hn b0 b1
  rw [sum_range_succ'] at low
  have O : ∑ i ∈ range n, sin ((2 * (i : ℝ) + 1) * (2 * π * x)) = sin (2 * n * b) ^ 2 / sin (2 * b) := by
    rw [show 2 * (n : ℝ) * b = n * (2 * b) by ring, ← odd, mul_div_cancel_left₀ _ s2.ne']
    refine sum_congr rfl fun i _ => ?_
    congr 1; rw [hb]; ring
  rw [tpoly_eq hn, O, F0]
  have c0 : 0 ≤ c := by positivity
  have := mul_le_mul_of_nonneg_left low c0
  rw [mul_add, mul_sum] at this
  have e3 : c * (2 / (sin (2 * b) * sin e)) = 2 / ((2 * n) ^ 2 * sin e) * (sin (2 * n * b) ^ 2 / sin (2 * b)) := by
    rw [hc]; field_simp
  rw [split] at part
  linarith

lemma continuous_wave (k : ℕ) (c : ℝ) : Continuous fun x : ℝ => wave k (c * x) := by
  unfold wave
  split_ifs <;> fun_prop

lemma continuous_tpoly (n : ℕ) : Continuous (tpoly n) := by
  have h : Continuous fun x : ℝ => ∑ k ∈ Ico 1 (2 * n), coef n k * wave k (2 * π * k * x) :=
    continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_wave k _)
  exact continuous_const.add h

/-- **The minorant is nonpositive to the left of the jump.** -/
theorem tpoly_nonpos {n : ℕ} (hn : 0 < n) {x : ℝ} (h0 : -(1 / 2) ≤ x) (h1 : x ≤ 0) : tpoly n x ≤ 0 := by
  have hc : IsClosed {x | tpoly n x ≤ 0} := isClosed_le (continuous_tpoly n) continuous_const
  have hs : Set.Ioo (-(1 / 2 : ℝ)) 0 ⊆ {x | tpoly n x ≤ 0} := fun y hy => by
    have := tpoly_neg_of_pos hn (x := -y) (by linarith [hy.2]) (by linarith [hy.1])
    rwa [neg_neg] at this
  have := hc.closure_subset_iff.2 hs
  rw [closure_Ioo (by norm_num)] at this
  exact this ⟨h0, h1⟩

lemma tpoly_add_int (n : ℕ) (x : ℝ) (m : ℤ) : tpoly n (x + m) = tpoly n x := by
  have h : ∀ k ∈ Ico 1 (2 * n), coef n k * wave k (2 * π * k * (x + m)) = coef n k * wave k (2 * π * k * x) := fun k _ => by
    have : 2 * π * k * (x + m) = 2 * π * k * x + ((k * m : ℤ) : ℝ) * (2 * π) := by push_cast; ring
    rw [this]; simp only [wave, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  rw [tpoly, tpoly, sum_congr rfl h]

/-- **The minorant is at most one everywhere.** -/
theorem tpoly_le_one {n : ℕ} (hn : 0 < n) (x : ℝ) : tpoly n x ≤ 1 := by
  have pos : ∀ y ∈ Set.Icc (0 : ℝ) (1 / 2), tpoly n y ≤ 1 := by
    have hc : IsClosed {x | tpoly n x ≤ 1} := isClosed_le (continuous_tpoly n) continuous_const
    have hs : Set.Ioo (0 : ℝ) (1 / 2) ⊆ {x | tpoly n x ≤ 1} := fun y hy => tpoly_le_of_pos hn hy.1 hy.2
    have := hc.closure_subset_iff.2 hs
    rwa [closure_Ioo (by norm_num)] at this
  have h := tpoly_add_int n (x - ⌊x + 1 / 2⌋) ⌊x + 1 / 2⌋
  rw [sub_add_cancel] at h
  rw [h]
  have f1 := Int.floor_le (x + 1 / 2)
  have f2 := Int.lt_floor_add_one (x + 1 / 2)
  rcases le_total (x - ⌊x + 1 / 2⌋) 0 with h' | h'
  · exact (tpoly_nonpos hn (by linarith) h').trans zero_le_one
  · exact pos _ ⟨h', by linarith⟩

end KSums
