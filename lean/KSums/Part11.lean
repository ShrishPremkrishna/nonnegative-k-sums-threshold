import KSums.Part5
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Part 11: small balls

One proof for all weights, by a Fourier integral. The kernel `∫ t in 0..1, (1 - t) cos (t y)` is nonnegative and at least `1/4` for
`|y| ≤ 1`, so the probability of the ball is at most four times the integral of the size of the characteristic function, which is at
most `exp (- p (1 - p) ∑ (1 - cos (t w)))`. By Jensen's inequality with weights `min (w ^ 2) 1` one weight at a time is enough, and
there the integral is `O(1 / √S)`, both for small and for large weights (periodicity). No antichains are needed.
-/

namespace KSums

open Finset Real intervalIntegral

/-! ### Integrals of one weight -/

lemma int_exp {κ b : ℝ} (hκ : 0 < κ) : ∫ t in (0 : ℝ)..b, exp (1 - 2 * κ * t) ≤ exp 1 / (2 * κ) := by
  have h : ∀ t ∈ Set.uIcc 0 b, HasDerivAt (fun t => -(exp (1 - 2 * κ * t) / (2 * κ))) (exp (1 - 2 * κ * t)) t := fun t _ => by
    have := (((hasDerivAt_id t).const_mul (2 * κ)).const_sub 1).exp.div_const (2 * κ) |>.neg
    refine this.congr_deriv ?_
    simp only [id]; field_simp
  rw [integral_eq_sub_of_hasDerivAt h (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have : 0 < exp (1 - 2 * κ * b) / (2 * κ) := by positivity
  simp only [mul_zero, sub_zero]; linarith

/-- A function below a Gaussian. -/
lemma int_gauss {κ b : ℝ} (hκ : 0 < κ) (hb : 0 ≤ b) {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ t, 0 ≤ t → t ≤ b → f t ≤ exp (-(κ * t) ^ 2)) : ∫ t in (0 : ℝ)..b, f t ≤ exp 1 / (2 * κ) := by
  refine le_trans (integral_mono_on hb (hf.intervalIntegrable _ _) (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_) (int_exp hκ)
  exact (h t ht.1 ht.2).trans (exp_le_exp.2 (by nlinarith [sq_nonneg (κ * t - 1)]))

lemma cos_quad {u : ℝ} (hu : |u| ≤ π) : u ^ 2 / 5 ≤ 1 - cos u := by
  have h := cos_le_one_sub_mul_cos_sq hu
  have h2 : 1 / 5 ≤ 2 / π ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith [pi_lt_d2, pi_pos]
  nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg u)]

lemma exp_one_le : exp 1 ≤ 2.72 := by linarith [exp_one_lt_d9]

/-- The integral over a period. -/
lemma int_period {A : ℝ} (hA : 0 < A) : ∫ u in (0 : ℝ)..(2 * π), exp (-(A * (1 - cos u))) ≤ 6.8 / √A := by
  have sA := sqrt_pos.2 hA
  have hc : Continuous fun u => exp (-(A * (1 - cos u))) := by fun_prop
  have per : Function.Periodic (fun u => exp (-(A * (1 - cos u)))) (2 * π) := fun u => by simp
  have half : ∫ u in (0 : ℝ)..π, exp (-(A * (1 - cos u))) ≤ 3.4 / √A := by
    refine (int_gauss (κ := 2 / 5 * √A) (by positivity) pi_pos.le hc fun t h0 h1 => exp_le_exp.2 ?_).trans ?_
    · have := cos_quad (u := t) (by rwa [abs_of_nonneg h0])
      have e : (2 / 5 * √A * t) ^ 2 = 4 / 25 * A * t ^ 2 := by rw [mul_pow, mul_pow, sq_sqrt hA.le]; ring
      rw [e]; nlinarith [mul_le_mul_of_nonneg_left this hA.le, mul_nonneg hA.le (sq_nonneg t)]
    · rw [div_le_div_iff₀ (by positivity) sA]; nlinarith [exp_one_le]
  have e := per.intervalIntegral_add_eq 0 (-π)
  rw [zero_add, show -π + 2 * π = π by ring] at e
  rw [e, ← integral_add_adjacent_intervals (hc.intervalIntegrable (-π) 0) (hc.intervalIntegrable 0 π)]
  have n := integral_comp_neg (a := 0) (b := π) fun u => exp (-(A * (1 - cos u)))
  simp only [cos_neg, neg_zero] at n
  rw [← n]
  calc _ ≤ 3.4 / √A + 3.4 / √A := add_le_add half half
    _ = _ := by ring

/-- One weight. -/
lemma int_weight {A : ℝ} (hA : 0 < A) (w : ℝ) :
    min (w ^ 2) 1 * ∫ t in (0 : ℝ)..1, exp (-(A * (1 - cos (t * w)) / min (w ^ 2) 1)) ≤ min (w ^ 2) 1 * (9 / √A) := by
  have sA := sqrt_pos.2 hA
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have w2 : 0 < w ^ 2 := by positivity
  rcases le_total (w ^ 2) 1 with h | h
  · rw [min_eq_left h]
    have hw1 : |w| ≤ 1 := by rwa [← sq_le_one_iff_abs_le_one]
    refine (int_gauss (κ := 2 / 5 * √A) (by positivity) zero_le_one (by fun_prop) fun t h0 h1 => exp_le_exp.2 ?_).trans ?_
    · have := cos_quad (u := t * w) (by
        rw [abs_mul, abs_of_nonneg h0]; nlinarith [pi_gt_three, abs_nonneg w])
      have e : (2 / 5 * √A * t) ^ 2 = 4 / 25 * A * t ^ 2 := by rw [mul_pow, mul_pow, sq_sqrt hA.le]; ring
      rw [e, neg_le_neg_iff, le_div_iff₀ w2]
      nlinarith [mul_le_mul_of_nonneg_left this hA.le, mul_nonneg hA.le (sq_nonneg (t * w))]
    · rw [div_le_div_iff₀ (by positivity) sA]; nlinarith [exp_one_le]
  · rw [min_eq_right h]
    have hw1 : 1 ≤ |w| := by rwa [← one_le_sq_iff_one_le_abs]
    have hc : Continuous fun u => exp (-(A * (1 - cos u))) := by fun_prop
    have per : Function.Periodic (fun u => exp (-(A * (1 - cos u)))) (2 * π) := fun u => by simp
    have e1 : ∫ t in (0 : ℝ)..1, exp (-(A * (1 - cos (t * w)) / 1)) = |w|⁻¹ * ∫ u in (0 : ℝ)..|w|, exp (-(A * (1 - cos u))) := by
      have := integral_comp_mul_right (a := 0) (b := 1) (fun u => exp (-(A * (1 - cos u)))) (c := |w|) (by positivity)
      rw [zero_mul, one_mul, smul_eq_mul] at this
      rw [← this]
      refine integral_congr fun t _ => ?_
      have : cos (t * |w|) = cos (t * w) := by rcases abs_choice w with e | e <;> rw [e]; rw [mul_neg, cos_neg]
      simp only [div_one, this]
    have hn : |w| / (2 * π) ≤ ⌈|w| / (2 * π)⌉ := Int.le_ceil _
    have hn' := (Int.ceil_lt_add_one (|w| / (2 * π))).le
    set n : ℤ := ⌈|w| / (2 * π)⌉
    have hle : |w| ≤ n * (2 * π) := by rwa [div_le_iff₀ (by positivity)] at hn
    have hn0 : (0 : ℝ) ≤ n := (by positivity : 0 ≤ |w| / (2 * π)).trans hn
    have e2 : ∫ u in (0 : ℝ)..|w|, exp (-(A * (1 - cos u))) ≤ n * ∫ u in (0 : ℝ)..(2 * π), exp (-(A * (1 - cos u))) := by
      have := per.intervalIntegral_add_zsmul_eq n 0 fun a b => hc.intervalIntegrable a b
      rw [zero_add, zero_add, zsmul_eq_mul, zsmul_eq_mul] at this
      rw [← this]
      exact integral_mono_interval le_rfl (abs_nonneg w) hle (Filter.Eventually.of_forall fun u => (exp_pos _).le) (hc.intervalIntegrable _ _)
    have e3 : |w|⁻¹ * n ≤ 7 / 6 := by
      rw [inv_mul_le_iff₀ (by positivity)]
      have : |w| / (2 * π) ≤ |w| / 6 := by gcongr; nlinarith [pi_gt_three]
      linarith
    rw [e1]
    calc _ ≤ |w|⁻¹ * (n * (6.8 / √A)) := by gcongr; exact e2.trans (by gcongr; exact int_period hA)
      _ = (|w|⁻¹ * n) * (6.8 / √A) := by ring
      _ ≤ 7 / 6 * (6.8 / √A) := by gcongr
      _ ≤ 9 / √A := by rw [mul_div_assoc', div_le_div_iff_of_pos_right sA]; norm_num

/-! ### The kernel -/

/-- The kernel. -/
noncomputable def ker (y : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, (1 - t) * cos (t * y)

lemma ker_nonneg (y : ℝ) : 0 ≤ ker y := by
  unfold ker
  rcases eq_or_ne y 0 with rfl | hy
  · exact integral_nonneg zero_le_one fun t ht => by simpa using ht.2
  · have h : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t => (1 - t) * (sin (t * y) / y) - cos (t * y) / y ^ 2) ((1 - t) * cos (t * y)) t := fun t _ => by
      have h1 := ((hasDerivAt_id t).const_sub 1).mul ((((hasDerivAt_id t).mul_const y).sin).div_const y)
      have h2 := (((hasDerivAt_id t).mul_const y).cos).div_const (y ^ 2)
      refine (h1.sub h2).congr_deriv ?_
      simp only [id]; field_simp; ring
    rw [integral_eq_sub_of_hasDerivAt h (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have : 0 ≤ (1 - cos y) / y ^ 2 := div_nonneg (by linarith [cos_le_one y]) (sq_nonneg y)
    simp only [sub_self, zero_mul, one_mul, sin_zero, zero_div, cos_zero, sub_zero, mul_zero]
    rw [sub_div] at this; linarith

lemma ker_ge {y : ℝ} (hy : |y| ≤ 1) : 1 / 4 ≤ ker y := by
  have e : ∫ t in (0 : ℝ)..1, (1 - t) * (1 / 2) = 1 / 4 := by
    rw [integral_mul_const, integral_sub (by simp) (by simp)]; norm_num
  rw [← e]
  refine integral_mono_on zero_le_one (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_
  refine mul_le_mul_of_nonneg_left ?_ (by linarith [ht.2])
  have h1 := cos_lower (t * y)
  have h2 : (t * y) ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one, abs_mul, abs_of_nonneg ht.1]; nlinarith [ht.1, ht.2, abs_nonneg y]
  linarith

lemma ex_cont (p : ℝ) {F : ℝ → ℝ → ℝ} (hF : ∀ y, Continuous fun t => F t y) (l : List ℝ) (z : ℝ) :
    Continuous fun t => ex p (F t) l z := by
  induction l generalizing z with
  | nil => exact hF z
  | cons w l ih => simp only [ex, smul_eq_mul]; exact (continuous_const.mul (ih _)).add (continuous_const.mul (ih _))

lemma ex_int (p : ℝ) {F : ℝ → ℝ → ℝ} (hF : ∀ y, Continuous fun t => F t y) (l : List ℝ) (z : ℝ) :
    ex p (fun y => ∫ t in (0 : ℝ)..1, F t y) l z = ∫ t in (0 : ℝ)..1, ex p (F t) l z := by
  induction l generalizing z with
  | nil => rfl
  | cons w l ih =>
    simp only [ex, smul_eq_mul, ih]
    rw [integral_add (((ex_cont p hF l _).const_mul _).intervalIntegrable _ _) (((ex_cont p hF l _).const_mul _).intervalIntegrable _ _),
      integral_const_mul, integral_const_mul]

lemma ex_cos_le (p t : ℝ) (l : List ℝ) (z : ℝ) :
    ex p (fun y => cos (t * y)) l z ≤ exp (-(p * (1 - p) * (l.map fun w => 1 - cos (t * w)).sum)) := by
  have h1 : ex p (fun y => cos (t * y)) l z = Complex.re (ex p (fun y => Complex.exp ((t * y : ℝ) * Complex.I)) l z) := by
    have := ex_map p Complex.reLm (fun y => Complex.exp ((t * y : ℝ) * Complex.I)) l z
    simp only [Complex.reLm_coe, Complex.exp_ofReal_mul_I_re] at this
    exact this.symm
  rw [h1, ex_cexp]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  clear h1
  induction l with
  | nil => simp [cprod]
  | cons w l ih =>
    have hc : cprod p t (w :: l) = cf p (t * w) * cprod p t l := by simp [cprod]
    rw [hc, norm_mul, List.map_cons, List.sum_cons, mul_add, neg_add, exp_add]
    exact mul_le_mul (norm_cf_le _) ih (norm_nonneg _) (exp_pos _).le

/-! ### The bound -/

lemma ball_one {p : ℝ} (h0 : 1 / 4 ≤ p) (h1 : p ≤ 1 / 2) (l : List ℝ) (z : ℝ) (hS : 0 < (l.map fun w => min (w ^ 2) 1).sum) :
    ex p (ind (Set.Icc (-1) 1)) l z ≤ 84 / √(l.map fun w => min (w ^ 2) 1).sum := by
  set S := (l.map fun w => min (w ^ 2) 1).sum with hSd
  have hv : 3 / 16 ≤ p * (1 - p) := by nlinarith
  set v := p * (1 - p)
  have hA : 0 < v * S := by positivity
  let s : Fin l.length → ℝ := fun i => min (l[i.1] ^ 2) 1
  have s0 : ∀ i, 0 ≤ s i := fun i => by positivity
  have hs : ∑ i, s i = S := Fin.sum_univ_fun_getElem l fun w => min (w ^ 2) 1
  have jensen : ∀ t : ℝ, exp (-(v * (l.map fun w => 1 - cos (t * w)).sum)) ≤
      ∑ i, s i / S * exp (-(v * S * (1 - cos (t * l[i.1])) / s i)) := fun t => by
    have := convexOn_exp.map_sum_le (t := univ) (w := fun i => s i / S) (p := fun i => -(v * S * (1 - cos (t * l[i.1])) / s i))
      (fun i _ => div_nonneg (s0 i) hS.le) (by rw [← sum_div, hs, div_self hS.ne']) (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at this
    refine le_trans (le_of_eq ?_) this
    congr 1
    rw [← Fin.sum_univ_fun_getElem l fun w => 1 - cos (t * w), mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases eq_or_ne (l[i.1]) 0 with h | h
    · simp [s, h]
    · have : 0 < s i := lt_min (by positivity) one_pos
      field_simp
  calc ex p (ind (Set.Icc (-1) 1)) l z ≤ ex p (fun y => 4 * ker y) l z := by
        refine ex_mono (by linarith) (by linarith) (fun y => ?_) l z
        unfold ind; split_ifs with h
        · linarith [ker_ge (abs_le.2 h)]
        · linarith [ker_nonneg y]
    _ = 4 * ∫ t in (0 : ℝ)..1, (1 - t) * ex p (fun y => cos (t * y)) l z := by
        rw [ex_mul]; unfold ker; rw [ex_int p (fun y => by fun_prop)]; simp only [ex_mul]
    _ ≤ 4 * ∫ t in (0 : ℝ)..1, ∑ i, s i / S * exp (-(v * S * (1 - cos (t * l[i.1])) / s i)) := by
        have c1 := ex_cont p (F := fun t y => cos (t * y)) (fun y => by fun_prop) l z
        refine mul_le_mul_of_nonneg_left (integral_mono_on zero_le_one (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_) (by norm_num)
        have h := (ex_cos_le p t l z).trans (jensen t)
        have pos : 0 ≤ ∑ i, s i / S * exp (-(v * S * (1 - cos (t * l[i.1])) / s i)) := (exp_pos _).le.trans (jensen t)
        nlinarith [mul_le_mul_of_nonneg_left h (sub_nonneg.2 ht.2), mul_nonneg ht.1 pos]
    _ = 4 * ∑ i, (s i * ∫ t in (0 : ℝ)..1, exp (-(v * S * (1 - cos (t * l[i.1])) / s i))) / S := by
        rw [integral_finsetSum fun i _ => Continuous.intervalIntegrable (by fun_prop) _ _]
        congr 1; refine sum_congr rfl fun i _ => ?_
        rw [integral_const_mul]; ring
    _ ≤ 4 * ∑ i, (s i * (9 / √(v * S))) / S := by
        gcongr 4 * ∑ i, ?_ / S with i _; exact int_weight hA _
    _ = 36 / √(v * S) := by rw [← sum_div, ← sum_mul, hs]; field_simp; norm_num
    _ ≤ 84 / √S := by
        have h3 : 3 / 7 * √S ≤ √(v * S) := by
          refine le_sqrt_of_sq_le ?_
          rw [mul_pow, sq_sqrt hS.le]; nlinarith
        rw [div_le_div_iff₀ (sqrt_pos.2 hA) (sqrt_pos.2 hS)]; linarith

lemma ex_smul (p : ℝ) (f : ℝ → ℝ) (c : ℝ) (l : List ℝ) (z : ℝ) : ex p f (l.map (c * ·)) (c * z) = ex p (fun y => f (c * y)) l z := by
  induction l generalizing z with
  | nil => rfl
  | cons w l ih =>
    simp only [List.map_cons, ex, ← ih]
    ring_nf

theorem part11 : Part11 := by
  intro ε hε
  refine ⟨(84 / ε) ^ 2, by positivity, fun p lam z l h0 h1 hl hM => ?_⟩
  have e1 : ex p (ind (Set.Icc (-lam) lam)) l z = ex p (ind (Set.Icc (-1) 1)) (l.map (lam⁻¹ * ·)) (lam⁻¹ * z) := by
    rw [ex_smul]
    refine congrArg (fun f => ex p f l z) (funext fun y => ?_)
    have : y ∈ Set.Icc (-lam) lam ↔ lam⁻¹ * y ∈ Set.Icc (-1) 1 := by
      rw [Set.mem_Icc, Set.mem_Icc, inv_mul_le_iff₀ hl, le_inv_mul_iff₀ hl]; simp
    unfold ind; split_ifs <;> tauto
  have e2 : ((l.map (lam⁻¹ * ·)).map fun w => min (w ^ 2) 1).sum = (lam ^ 2)⁻¹ * (l.map fun w => min (w ^ 2) (lam ^ 2)).sum := by
    rw [List.map_map, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun w _ => ?_)
    simp only [Function.comp]
    rw [mul_min_of_nonneg _ _ (by positivity), inv_mul_cancel₀ (by positivity), mul_pow, inv_pow]
  have h : (84 / ε) ^ 2 ≤ ((l.map (lam⁻¹ * ·)).map fun w => min (w ^ 2) 1).sum := by
    rw [e2, le_inv_mul_iff₀ (by positivity)]; linarith
  have hp : 0 < (84 / ε) ^ 2 := by positivity
  rw [e1]
  refine (ball_one h0 h1 _ _ (hp.trans_le h)).trans ?_
  rw [div_le_iff₀ (sqrt_pos.2 (hp.trans_le h)), ← div_le_iff₀' hε]
  exact le_sqrt_of_sq_le h

end KSums
