import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The characteristic function of a centred two-point variable
-/

open Real

namespace KSums

/-! ### Taylor bounds for sine and cosine -/

lemma le_of_deriv_nonneg {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x) (h0 : 0 ≤ f 0)
    (hf : ∀ x, 0 ≤ x → 0 ≤ f' x) : ∀ x, 0 ≤ x → 0 ≤ f x := by
  intro x hx
  have hm : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt) fun y hy => ?_
    rw [(hd y).deriv]
    exact hf y (interior_subset hy)
  exact h0.trans (hm (Set.self_mem_Ici) hx hx)

lemma cos_lower (x : ℝ) : 1 - x ^ 2 / 2 ≤ cos x := by
  have h2 := cos_two_mul (x / 2)
  have h3 := sin_sq_add_cos_sq (x / 2)
  have h4 : sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := sin_sq_le_sq
  rw [show 2 * (x / 2) = x by ring] at h2
  nlinarith

lemma sin_lower {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ sin x := by
  have := le_of_deriv_nonneg (f := fun y => sin y - (y - y ^ 3 / 6)) (f' := fun y => cos y - (1 - y ^ 2 / 2))
    (fun y => by
      have h := (hasDerivAt_sin y).sub ((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 6))
      refine h.congr_deriv ?_
      simp; ring) (by simp) (fun y _ => by have := cos_lower y; linarith) x hx
  linarith

lemma cos_upper (x : ℝ) : cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have key : ∀ y : ℝ, 0 ≤ y → cos y ≤ 1 - y ^ 2 / 2 + y ^ 4 / 24 := fun x hx => by
    have := le_of_deriv_nonneg (f := fun y => 1 - y ^ 2 / 2 + y ^ 4 / 24 - cos y)
      (f' := fun y => sin y - (y - y ^ 3 / 6))
      (fun y => by
        have h := (((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_pow 2 y).div_const 2)).add
          ((hasDerivAt_pow 4 y).div_const 24)).sub (hasDerivAt_cos y)
        refine h.congr_deriv ?_
        simp; ring) (by simp) (fun y hy => by have := sin_lower hy; linarith) x hx
    linarith
  have := key |x| (abs_nonneg x)
  rwa [cos_abs, sq_abs, show |x| ^ 4 = x ^ 4 from Even.pow_abs (by decide) x] at this

lemma sin_upper {x : ℝ} (hx : 0 ≤ x) : sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have := le_of_deriv_nonneg (f := fun y => y - y ^ 3 / 6 + y ^ 5 / 120 - sin y)
    (f' := fun y => 1 - y ^ 2 / 2 + y ^ 4 / 24 - cos y)
    (fun y => by
      have h := (((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 6)).add
        ((hasDerivAt_pow 5 y).div_const 120)).sub (hasDerivAt_sin y)
      refine h.congr_deriv ?_
      simp; ring) (by simp) (fun y _ => by have := cos_upper y; linarith) x hx
  linarith

lemma exp_neg_upper {u : ℝ} (hu : 0 ≤ u) : exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  have h1 := quadratic_le_exp_of_nonneg hu
  have h2 : exp (-u) * exp u = 1 := by rw [← exp_add]; simp
  have h3 : 0 < 1 - u + u ^ 2 / 2 := by nlinarith [sq_nonneg (u - 1)]
  have h4 : 1 ≤ (1 - u + u ^ 2 / 2) * exp u :=
    calc (1 : ℝ) ≤ (1 - u + u ^ 2 / 2) * (1 + u + u ^ 2 / 2) := by nlinarith [sq_nonneg (u ^ 2)]
      _ ≤ _ := by gcongr
  exact le_of_mul_le_mul_right (by rw [h2]; exact h4) (exp_pos u)

/-! ### One factor -/

/-- Characteristic function of `B - p`, with `B` a Bernoulli bit of bias `p`. -/
noncomputable def cf (p s : ℝ) : ℂ :=
  ⟨(1 - p) * cos (p * s) + p * cos ((1 - p) * s), -(1 - p) * sin (p * s) + p * sin ((1 - p) * s)⟩

/-- `(1 - cos s) / s ^ 2`. -/
noncomputable def kap (s : ℝ) : ℝ := (1 - cos s) / s ^ 2

/-- The error of one factor, divided by `s ^ 2`. -/
noncomputable def dd (p s : ℝ) : ℝ :=
  (p * (1 - p)) ^ 2 * s ^ 2 / 8 + p * (1 - p) * (1 - 2 * p) * s / 6
    + p * (1 - p) * (p ^ 4 + (1 - p) ^ 4) * s ^ 3 / 120

lemma normSq_cf (p s : ℝ) : Complex.normSq (cf p s) = 1 - 2 * (p * (1 - p)) * (1 - cos s) := by
  have h : cos s = cos (p * s) * cos ((1 - p) * s) - sin (p * s) * sin ((1 - p) * s) := by
    rw [← cos_add]; ring_nf
  rw [Complex.normSq_apply, h]
  simp only [cf]
  have e1 := sin_sq_add_cos_sq (p * s)
  have e2 := sin_sq_add_cos_sq ((1 - p) * s)
  linear_combination (1 - p) ^ 2 * e1 + p ^ 2 * e2

lemma norm_cf_le {p : ℝ} (s : ℝ) : ‖cf p s‖ ≤ exp (-(p * (1 - p) * (1 - cos s))) := by
  have h : ‖cf p s‖ ^ 2 ≤ exp (-(p * (1 - p) * (1 - cos s))) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, normSq_cf, ← exp_natCast_mul]
    have := add_one_le_exp (((2 : ℕ) : ℝ) * -(p * (1 - p) * (1 - cos s)))
    push_cast at this ⊢; linarith
  exact le_of_sq_le_sq h (exp_pos _).le

lemma kap_mul_le {s s₀ : ℝ} (h0 : 0 < s₀) (h1 : s₀ ≤ 2 * π) (hs : |s| ≤ s₀) :
    kap s₀ * s ^ 2 ≤ 1 - cos s := by
  have half : ∀ x : ℝ, 1 - cos x = 2 * sin (x / 2) ^ 2 := fun x => by
    have := cos_sq' (x / 2); have h2 := cos_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring] at h2; linarith
  have conc : |s| / s₀ * sin (s₀ / 2) ≤ sin (|s| / 2) := by
    have hc := strictConcaveOn_sin_Icc.concaveOn.2 (⟨le_rfl, pi_pos.le⟩ : (0 : ℝ) ∈ Set.Icc 0 π)
      (⟨by linarith, by linarith⟩ : s₀ / 2 ∈ Set.Icc 0 π)
      (by rw [sub_nonneg, div_le_one h0]; exact hs : 0 ≤ 1 - |s| / s₀)
      (by positivity : 0 ≤ |s| / s₀) (by ring)
    simp only [smul_eq_mul, sin_zero, mul_zero, zero_add] at hc
    rwa [show |s| / s₀ * (s₀ / 2) = |s| / 2 by field_simp] at hc
  have pos : 0 ≤ |s| / s₀ * sin (s₀ / 2) :=
    mul_nonneg (by positivity) (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  have sq := pow_le_pow_left₀ pos conc 2
  rw [← cos_abs s, half |s|, kap, half s₀]
  rw [mul_pow, div_pow, sq_abs] at sq
  calc 2 * sin (s₀ / 2) ^ 2 / s₀ ^ 2 * s ^ 2 = 2 * (s ^ 2 / s₀ ^ 2 * sin (s₀ / 2) ^ 2) := by ring
    _ ≤ _ := by linarith

lemma kap_le_half {s : ℝ} (h0 : 0 < s) : kap s ≤ 1 / 2 := by
  rw [kap, div_le_iff₀ (by positivity)]
  have := cos_lower s; linarith

lemma kap_nonneg (s : ℝ) : 0 ≤ kap s := div_nonneg (by linarith [cos_le_one s]) (sq_nonneg s)

/-- Real part of a factor against the Gaussian factor. -/
lemma re_cf_bound {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hv : 1 / 6 ≤ p * (1 - p)) (s : ℝ) :
    |(cf p s).re - exp (-(p * (1 - p) * s ^ 2 / 2))| ≤ (p * (1 - p)) ^ 2 * s ^ 4 / 8 := by
  have q0 : 0 ≤ 1 - p := by linarith
  set v := p * (1 - p) with hvd
  have g1 := add_one_le_exp (-(v * s ^ 2 / 2))
  have g2 := exp_neg_upper (u := v * s ^ 2 / 2) (by positivity)
  have l1 := mul_le_mul_of_nonneg_left (cos_lower (p * s)) q0
  have l2 := mul_le_mul_of_nonneg_left (cos_lower ((1 - p) * s)) h0
  have u1 := mul_le_mul_of_nonneg_left (cos_upper (p * s)) q0
  have u2 := mul_le_mul_of_nonneg_left (cos_upper ((1 - p) * s)) h0
  have m2 : (1 - p) * (1 - (p * s) ^ 2 / 2) + p * (1 - ((1 - p) * s) ^ 2 / 2) = 1 - v * s ^ 2 / 2 := by
    rw [hvd]; ring
  have m4 : (1 - p) * (1 - (p * s) ^ 2 / 2 + (p * s) ^ 4 / 24)
      + p * (1 - ((1 - p) * s) ^ 2 / 2 + ((1 - p) * s) ^ 4 / 24)
      = 1 - v * s ^ 2 / 2 + v * (1 - 3 * v) * s ^ 4 / 24 := by rw [hvd]; ring
  have hs : 0 ≤ s ^ 4 := by positivity
  have m5 : v * (1 - 3 * v) * s ^ 4 / 24 ≤ v ^ 2 * s ^ 4 / 8 := by
    have : 0 ≤ v * (6 * v - 1) * s ^ 4 := mul_nonneg (mul_nonneg (by linarith) (by linarith)) hs
    nlinarith
  rw [abs_le]; simp only [cf]
  constructor <;> nlinarith

lemma im_cf_bound {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) {s : ℝ} (hs : 0 ≤ s) :
    |(cf p s).im| ≤ p * (1 - p) * (1 - 2 * p) * s ^ 3 / 6
      + p * (1 - p) * (p ^ 4 + (1 - p) ^ 4) * s ^ 5 / 120 := by
  have q0 : 0 ≤ 1 - p := by linarith
  have a1 := mul_le_mul_of_nonneg_left (sin_lower (mul_nonneg h0 hs)) q0
  have a2 := mul_le_mul_of_nonneg_left (sin_upper (mul_nonneg h0 hs)) q0
  have b1 := mul_le_mul_of_nonneg_left (sin_lower (mul_nonneg q0 hs)) h0
  have b2 := mul_le_mul_of_nonneg_left (sin_upper (mul_nonneg q0 hs)) h0
  have t : 0 ≤ p * (1 - p) * (1 - 2 * p) * s ^ 3 := by
    have : 0 ≤ 1 - 2 * p := by linarith
    positivity
  have t1 : 0 ≤ p * (1 - p) * p ^ 4 * s ^ 5 := by positivity
  have t2 : 0 ≤ p * (1 - p) * (1 - p) ^ 4 * s ^ 5 := by positivity
  rw [abs_le]; simp only [cf]
  constructor <;> nlinarith

lemma cf_sub_bound {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) (hv : 1 / 6 ≤ p * (1 - p)) {s s₀ : ℝ}
    (hs : |s| ≤ s₀) : ‖cf p s - (exp (-(p * (1 - p) * s ^ 2 / 2)) : ℝ)‖ ≤ dd p s₀ * s ^ 2 := by
  have q0 : 0 ≤ 1 - p := by linarith
  have q2 : 0 ≤ 1 - 2 * p := by linarith
  have sym : |(cf p s).im| = |(cf p |s|).im| := by
    rcases abs_choice s with h | h
    · rw [h]
    · rw [h]; simp only [cf, mul_neg, sin_neg]; rw [← abs_neg]; ring_nf
  have hr := re_cf_bound h0 (by linarith) hv s
  have hi := im_cf_bound h0 h1 (abs_nonneg s)
  rw [← sym] at hi
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
  have hA := abs_nonneg s
  have e2 : s ^ 2 = |s| ^ 2 := (sq_abs s).symm
  have e4 : s ^ 4 = |s| ^ 4 := (Even.pow_abs (by decide) s).symm
  rw [e4] at hr
  have mono : dd p |s| ≤ dd p s₀ := by unfold dd; gcongr
  calc _ ≤ dd p |s| * |s| ^ 2 := by unfold dd; nlinarith
    _ ≤ dd p s₀ * |s| ^ 2 := by gcongr
    _ = _ := by rw [e2]

end KSums
