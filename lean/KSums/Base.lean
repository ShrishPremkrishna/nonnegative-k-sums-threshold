import KSums.Minorant
import KSums.CharFn
import KSums.Tail

/-!
# The base bound: a lower bound for a tail of a weighted sum of biased bits, without a Berry–Esseen theorem
-/

open Real Finset

namespace KSums

/-- Sum of squares of a list. -/
noncomputable def sq2 (l : List ℝ) : ℝ := (l.map (· ^ 2)).sum

/-- Characteristic function of the centred sum. -/
noncomputable def cprod (p t : ℝ) (l : List ℝ) : ℂ := (l.map fun w => cf p (t * w)).prod

lemma sq2_nonneg (l : List ℝ) : 0 ≤ sq2 l :=
  List.sum_nonneg fun x hx => by
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 hx; positivity

lemma cf_eq (p s : ℝ) : cf p s = (1 - p : ℝ) * Complex.exp ((-(p * s) : ℝ) * Complex.I)
    + (p : ℝ) * Complex.exp (((1 - p) * s : ℝ) * Complex.I) := by
  apply Complex.ext <;>
    simp [cf, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, -Complex.ofReal_mul, -Complex.ofReal_sub, -Complex.ofReal_neg]
  ring

lemma ex_cexp (p t : ℝ) (l : List ℝ) (x : ℝ) :
    ex p (fun y => Complex.exp ((t * y : ℝ) * Complex.I)) l x = Complex.exp ((t * x : ℝ) * Complex.I) * cprod p t l := by
  induction l generalizing x with
  | nil => simp [ex, cprod]
  | cons w l ih =>
    have hc : cprod p t (w :: l) = cf p (t * w) * cprod p t l := by simp [cprod]
    have e1 : Complex.exp ((t * (x - p * w) : ℝ) * Complex.I)
        = Complex.exp ((t * x : ℝ) * Complex.I) * Complex.exp ((-(p * (t * w)) : ℝ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have e2 : Complex.exp ((t * (x + (1 - p) * w) : ℝ) * Complex.I)
        = Complex.exp ((t * x : ℝ) * Complex.I) * Complex.exp (((1 - p) * (t * w) : ℝ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [ex, ih, ih, hc, e1, e2, cf_eq, Complex.real_smul, Complex.real_smul]
    ring

/-! ### The product against the Gaussian -/

lemma norm_cprod_le {p t c : ℝ} {l : List ℝ} (h : ∀ w ∈ l, ‖cf p (t * w)‖ ≤ exp (-(c * w ^ 2))) :
    ‖cprod p t l‖ ≤ exp (-(c * sq2 l)) := by
  induction l with
  | nil => simp [cprod, sq2]
  | cons w l ih =>
    have h1 := h w (by simp)
    have h2 := ih fun u hu => h u (by simp [hu])
    have hc : cprod p t (w :: l) = cf p (t * w) * cprod p t l := by simp [cprod]
    have hs : sq2 (w :: l) = w ^ 2 + sq2 l := by simp [sq2]
    rw [hc, hs, norm_mul]
    calc _ ≤ exp (-(c * w ^ 2)) * exp (-(c * sq2 l)) := by gcongr
      _ = _ := by rw [← exp_add]; ring_nf

lemma cprod_sub_le {p t c d a ρ : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hca : c ≤ a) {l : List ℝ}
    (h1 : ∀ w ∈ l, ‖cf p (t * w)‖ ≤ exp (-(c * w ^ 2)))
    (h2 : ∀ w ∈ l, ‖cf p (t * w) - (exp (-(a * w ^ 2)) : ℝ)‖ ≤ d * w ^ 2) (h3 : ∀ w ∈ l, w ^ 2 ≤ ρ) :
    ‖cprod p t l - (exp (-(a * sq2 l)) : ℝ)‖ ≤ d * sq2 l * exp (-(c * (sq2 l - ρ))) := by
  induction l with
  | nil => simp [cprod, sq2]
  | cons w l ih =>
    have f1 := h1 w (by simp)
    have f2 := h2 w (by simp)
    have f3 := h3 w (by simp)
    have i := ih (fun u hu => h1 u (by simp [hu])) (fun u hu => h2 u (by simp [hu])) fun u hu => h3 u (by simp [hu])
    have hp : cprod p t (w :: l) = cf p (t * w) * cprod p t l := by simp [cprod]
    have hs : sq2 (w :: l) = w ^ 2 + sq2 l := by simp [sq2]
    have q := sq2_nonneg l
    rw [hp, hs]
    have g : exp (-(a * (w ^ 2 + sq2 l))) = exp (-(a * w ^ 2)) * exp (-(a * sq2 l)) := by rw [← exp_add]; ring_nf
    have e : cf p (t * w) * cprod p t l - (exp (-(a * (w ^ 2 + sq2 l))) : ℝ)
        = cf p (t * w) * (cprod p t l - (exp (-(a * sq2 l)) : ℝ))
          + (cf p (t * w) - (exp (-(a * w ^ 2)) : ℝ)) * (exp (-(a * sq2 l)) : ℝ) := by
      rw [g]; push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    have g2 : exp (-(a * sq2 l)) ≤ exp (-(c * (w ^ 2 + sq2 l - ρ))) := by
      apply exp_le_exp.2; nlinarith
    have g3 : exp (-(c * w ^ 2)) * exp (-(c * (sq2 l - ρ))) = exp (-(c * (w ^ 2 + sq2 l - ρ))) := by
      rw [← exp_add]; ring_nf
    calc _ ≤ exp (-(c * w ^ 2)) * (d * sq2 l * exp (-(c * (sq2 l - ρ))))
          + d * w ^ 2 * exp (-(c * (w ^ 2 + sq2 l - ρ))) := by gcongr
      _ = _ := by rw [← g3]; ring

/-- The error allowed for one frequency `t`, with first norm at least `r`. -/
noncomputable def errk (p r t : ℝ) : ℝ :=
  min (dd p (t / r) * t ^ 2 * exp (-(p * (1 - p) * kap (t / r) * t ^ 2 * (1 - 1 / r ^ 2))))
    (exp (-(p * (1 - p) * kap (t / r) * t ^ 2)) + exp (-(p * (1 - p) * t ^ 2 / 2)))

lemma cprod_bound {p r t : ℝ} (h0 : 0 < p) (h1 : p ≤ 1 / 2) (hv : 1 / 6 ≤ p * (1 - p)) (hr : 1 ≤ r) (ht : 0 < t)
    (htr : t ≤ 2 * π * r) {l : List ℝ} (hl : sq2 l = 1) (hw : ∀ w ∈ l, |w| ≤ 1 / r) :
    ‖cprod p t l - (exp (-(p * (1 - p) * t ^ 2 / 2)) : ℝ)‖ ≤ errk p r t := by
  have r0 : 0 < r := by linarith
  have s0 : 0 < t / r := by positivity
  have s1 : t / r ≤ 2 * π := by rwa [div_le_iff₀ r0]
  have q0 : 0 < 1 - p := by linarith
  have v0 : 0 < p * (1 - p) := by positivity
  have hs : ∀ w ∈ l, |t * w| ≤ t / r := fun w h => by
    rw [abs_mul, abs_of_pos ht, div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (hw w h) ht.le
  have k0 := kap_nonneg (t / r)
  have k1 := kap_le_half s0
  set c := p * (1 - p) * kap (t / r) * t ^ 2 with hc
  set a := p * (1 - p) * t ^ 2 / 2 with ha
  have c0 : 0 ≤ c := by positivity
  have ca : c ≤ a := by
    have := mul_le_mul_of_nonneg_left k1 (by positivity : 0 ≤ p * (1 - p) * t ^ 2)
    rw [hc, ha]; linarith
  have d0 : 0 ≤ dd p (t / r) := by
    have : 0 ≤ 1 - 2 * p := by linarith
    unfold dd; positivity
  have f1 : ∀ w ∈ l, ‖cf p (t * w)‖ ≤ exp (-(c * w ^ 2)) := fun w h => by
    refine (norm_cf_le _).trans (exp_le_exp.2 ?_)
    have := mul_le_mul_of_nonneg_left (kap_mul_le s0 s1 (hs w h)) v0.le
    rw [hc]; nlinarith
  have f2 : ∀ w ∈ l, ‖cf p (t * w) - (exp (-(a * w ^ 2)) : ℝ)‖ ≤ dd p (t / r) * t ^ 2 * w ^ 2 := fun w h => by
    have := cf_sub_bound h0.le h1 hv (hs w h)
    rw [show a * w ^ 2 = p * (1 - p) * (t * w) ^ 2 / 2 by rw [ha]; ring]
    refine this.trans (le_of_eq (by ring))
  have f3 : ∀ w ∈ l, w ^ 2 ≤ 1 / r ^ 2 := fun w h => by
    rw [← sq_abs, ← one_div_pow]; exact pow_le_pow_left₀ (abs_nonneg w) (hw w h) 2
  have A := cprod_sub_le c0 (by positivity) ca f1 f2 f3
  have B := norm_cprod_le f1
  rw [hl, mul_one, mul_one] at A
  rw [hl, mul_one] at B
  refine le_min A ((norm_sub_le _ _).trans ?_)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  gcongr

/-! ### One wave -/

/-- Minus the real part for even `k`, the imaginary part for odd `k`. -/
noncomputable def part (k : ℕ) : ℂ →ₗ[ℝ] ℝ := if Even k then -Complex.reLm else Complex.imLm

lemma part_le (k : ℕ) (u : ℂ) : |part k u| ≤ ‖u‖ := by
  unfold part
  split_ifs
  · simpa using Complex.abs_re_le_norm u
  · simpa using Complex.abs_im_le_norm u

lemma part_exp (k : ℕ) (θ g : ℝ) : part k (Complex.exp ((θ : ℝ) * Complex.I) * (g : ℝ)) = wave k θ * g := by
  unfold part wave
  split_ifs <;> simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

lemma ex_wave (p t : ℝ) (k : ℕ) (l : List ℝ) (z : ℝ) {g E : ℝ} (h : ‖cprod p t l - (g : ℝ)‖ ≤ E) :
    |ex p (fun y => wave k (t * y)) l z - wave k (t * z) * g| ≤ E := by
  have e : (fun y => wave k (t * y)) = fun y => part k (Complex.exp ((t * y : ℝ) * Complex.I)) := by
    funext y; have := part_exp k (t * y) 1; simp only [Complex.ofReal_one, mul_one] at this; exact this.symm
  rw [e, ← ex_map, ex_cexp, ← part_exp, ← map_sub, ← mul_sub]
  refine (part_le k _).trans ?_
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]; exact h

/-! ### The base bound -/

/-- The `k`-th frequency, for period `Λ`. -/
noncomputable def freq (Λ : ℝ) (k : ℕ) : ℝ := 2 * π * k / Λ

/-- The explicit lower bound. -/
noncomputable def base (p r Λ : ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  1 / 2 - 1 / (2 * n)
    + ∑ k ∈ Ico 1 (2 * n), coef n k * (wave k (freq Λ k * z) * exp (-(p * (1 - p) * freq Λ k ^ 2 / 2)))
    - ∑ k ∈ Ico 1 (2 * n), |coef n k| * errk p r (freq Λ k)
    - exp (-(2 * (Λ / 2 + z) ^ 2))

lemma ex_tpoly (p Λ : ℝ) (n : ℕ) (l : List ℝ) (z : ℝ) : ex p (fun y => tpoly n (y / Λ)) l z
    = 1 / 2 - 1 / (2 * n) + ∑ k ∈ Ico 1 (2 * n), coef n k * ex p (fun y => wave k (freq Λ k * y)) l z := by
  have e : (fun y => tpoly n (y / Λ)) = fun y => (1 / 2 - 1 / (2 * n) : ℝ)
      + ∑ k ∈ Ico 1 (2 * n), coef n k * wave k (freq Λ k * y) := by
    funext y
    have : ∀ k ∈ Ico 1 (2 * n), coef n k * wave k (2 * π * k * (y / Λ)) = coef n k * wave k (freq Λ k * y) := fun k _ => by
      rw [freq, show 2 * π * k * (y / Λ) = 2 * π * k / Λ * y by ring]
    rw [tpoly, sum_congr rfl this]
  rw [e, ex_add p (fun _ => (1 / 2 - 1 / (2 * n) : ℝ)) (fun y => ∑ k ∈ Ico 1 (2 * n), coef n k * wave k (freq Λ k * y)),
    ex_const, ex_sum p _ (fun k y => coef n k * wave k (freq Λ k * y))]
  congr 1
  exact sum_congr rfl fun k _ => ex_mul p _ _ l z

/-- **The base bound.** For weights with sum of squares 1 and all sizes at most `1 / r`, of any signs, and independent bits
of the same bias `p` with `1/6 ≤ p (1 - p)`, `p ≤ 1/2`: the probability of `z + ∑ w (B_w - p) ≥ 0` is at least `base`. -/
theorem base_le_pr {p r Λ z : ℝ} {n : ℕ} {l : List ℝ} (h0 : 0 < p) (h1 : p ≤ 1 / 2) (hv : 1 / 6 ≤ p * (1 - p))
    (hr : 1 ≤ r) (hn : 0 < n) (hΛ : 0 < Λ) (hN : 2 * n ≤ Λ * r) (hz : -(Λ / 2) ≤ z)
    (hl : (l.map (· ^ 2)).sum = 1) (hw : ∀ w ∈ l, |w| ≤ 1 / r) : base p r Λ n z ≤ pr p l z := by
  have p1 : p ≤ 1 := by linarith
  -- the pointwise inequality
  have pt : ∀ y : ℝ, tpoly n (y / Λ) ≤ (if 0 ≤ y then (1 : ℝ) else 0) + (if y < -(Λ / 2) then 1 else 0) := fun y => by
    rcases le_or_gt 0 y with h | h
    · rw [ite_eq_left h, ite_eq_right (by linarith)]; simpa using tpoly_le_one hn _
    · rw [ite_eq_right h.not_ge]
      split_ifs with h2
      · simpa using tpoly_le_one hn _
      · rw [add_zero]
        refine tpoly_nonpos hn ?_ (div_nonpos_of_nonpos_of_nonneg h.le hΛ.le)
        rw [le_div_iff₀ hΛ]; linarith
  have m := ex_mono h0.le p1 pt l z
  rw [ex_add] at m
  have tl := tail_le h0.le p1 hl (c := Λ / 2) (z := z) (by linarith)
  -- the mean of the minorant
  have mean := ex_tpoly p Λ n l z
  have waves : ∀ k ∈ Ico 1 (2 * n), coef n k * (wave k (freq Λ k * z) * exp (-(p * (1 - p) * freq Λ k ^ 2 / 2)))
      - |coef n k| * errk p r (freq Λ k) ≤ coef n k * ex p (fun y => wave k (freq Λ k * y)) l z := fun k hk => by
    rw [mem_Ico] at hk
    have k1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
    have k2 : (k : ℝ) ≤ 2 * n := by exact_mod_cast hk.2.le
    have t0 : 0 < freq Λ k := by unfold freq; positivity
    have t1 : freq Λ k ≤ 2 * π * r := by
      rw [freq, div_le_iff₀ hΛ]
      have : 2 * π * k ≤ 2 * π * (Λ * r) := by gcongr; linarith
      linarith
    have b := ex_wave p (freq Λ k) k l z (cprod_bound h0 h1 hv hr t0 t1 hl hw)
    have b2 := mul_le_mul_of_nonneg_left b (abs_nonneg (coef n k))
    rw [← abs_mul] at b2
    have b3 := (abs_le.1 b2).1
    linarith
  have s := sum_le_sum waves
  rw [sum_sub_distrib] at s
  rw [mean] at m
  unfold base pr
  linarith

end KSums
