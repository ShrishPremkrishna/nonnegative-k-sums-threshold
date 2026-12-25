import Mathlib.Probability.Moments.SubGaussian

/-!
# Expectations over independent biased bits, and Hoeffding's bound
-/

open Real

namespace KSums

section
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- `ex p f l x` is the mean of `f (x + ∑ w ∈ l, w * (B_w - p))` over independent bits `B_w` of bias `p`. -/
noncomputable def ex (p : ℝ) (f : ℝ → E) : List ℝ → ℝ → E
  | [], x => f x
  | w :: l, x => (1 - p) • ex p f l (x - p * w) + p • ex p f l (x + (1 - p) * w)

lemma ex_map (p : ℝ) (L : E →ₗ[ℝ] F) (f : ℝ → E) (l : List ℝ) (x : ℝ) :
    L (ex p f l x) = ex p (fun y => L (f y)) l x := by
  induction l generalizing x with
  | nil => rfl
  | cons w l ih => simp only [ex, map_add, map_smul, ih]

lemma ex_const (p : ℝ) (c : E) (l : List ℝ) (x : ℝ) : ex p (fun _ => c) l x = c := by
  induction l generalizing x with
  | nil => rfl
  | cons w l ih => simp only [ex, ih, ← add_smul, sub_add_cancel, one_smul]

lemma ex_add (p : ℝ) (f g : ℝ → E) (l : List ℝ) (x : ℝ) :
    ex p (fun y => f y + g y) l x = ex p f l x + ex p g l x := by
  induction l generalizing x with
  | nil => rfl
  | cons w l ih => simp only [ex, ih, smul_add]; abel

lemma ex_sum {ι : Type*} (p : ℝ) (s : Finset ι) (f : ι → ℝ → E) (l : List ℝ) (x : ℝ) :
    ex p (fun y => ∑ i ∈ s, f i y) l x = ∑ i ∈ s, ex p (f i) l x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ex_const]
  | insert i s hi ih => simp only [Finset.sum_insert hi, ex_add, ih]

end

lemma ex_mul (p c : ℝ) (f : ℝ → ℝ) (l : List ℝ) (x : ℝ) : ex p (fun y => c * f y) l x = c * ex p f l x :=
  (ex_map p (LinearMap.mulLeft ℝ c) f l x).symm

lemma ex_mono {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {f g : ℝ → ℝ} (h : ∀ y, f y ≤ g y) (l : List ℝ) (x : ℝ) :
    ex p f l x ≤ ex p g l x := by
  induction l generalizing x with
  | nil => exact h x
  | cons w l ih =>
    have : 0 ≤ 1 - p := by linarith
    simp only [ex, smul_eq_mul]
    gcongr <;> exact ih _

/-- `pr p l z = Pr(z + ∑ w * (B_w - p) ≥ 0)`; ties count. -/
noncomputable def pr (p : ℝ) (l : List ℝ) (z : ℝ) : ℝ := ex p (fun y => if 0 ≤ y then 1 else 0) l z

open MeasureTheory ProbabilityTheory in
/-- Hoeffding's lemma for one centred bit. -/
lemma hoeffding_bit {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (s : ℝ) :
    (1 - p) * exp (-(p * s)) + p * exp ((1 - p) * s) ≤ exp (s ^ 2 / 8) := by
  have q0 : 0 ≤ 1 - p := by linarith
  let μ : Measure ℝ := ENNReal.ofReal (1 - p) • Measure.dirac (-p) + ENNReal.ofReal p • Measure.dirac (1 - p)
  have : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add q0 h0]; simp⟩
  have int : ∀ f : ℝ → ℝ, Continuous f → ∫ y, f y ∂μ = (1 - p) * f (-p) + p * f (1 - p) := fun f hf => by
    have i1 : ∀ a : ℝ, Integrable f (Measure.dirac a) := fun a => integrable_dirac (by simp)
    simp only [μ]
    rw [integral_add_measure ((i1 _).smul_measure ENNReal.ofReal_ne_top) ((i1 _).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal q0, ENNReal.toReal_ofReal h0]
    rfl
  have hb : ∀ᵐ y ∂μ, (fun y : ℝ => y) y ∈ Set.Icc (-p) (1 - p) := by
    simp only [μ]
    rw [ae_add_measure_iff]
    constructor <;> refine Measure.ae_smul_measure ?_ _
    · exact (ae_dirac_iff (p := fun y => y ∈ Set.Icc (-p) (1 - p)) measurableSet_Icc).2 ⟨le_rfl, by linarith⟩
    · exact (ae_dirac_iff (p := fun y => y ∈ Set.Icc (-p) (1 - p)) measurableSet_Icc).2 ⟨by linarith, le_rfl⟩
  have hc : ∫ y, (fun y : ℝ => y) y ∂μ = 0 := (int (fun y => y) continuous_id).trans (by ring)
  have H := (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero aemeasurable_id' hb hc).mgf_le s
  rw [mgf, int _ (by fun_prop)] at H
  have e : ((((‖(1 - p) - (-p)‖₊ / 2) ^ 2 : NNReal)) : ℝ) * s ^ 2 / 2 = s ^ 2 / 8 := by
    push_cast; rw [show (1 - p) - (-p) = 1 by ring]; simp; ring
  rw [e] at H
  calc _ = (1 - p) * exp (s * -p) + p * exp (s * (1 - p)) := by ring_nf
    _ ≤ _ := H

lemma ex_exp_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (a : ℝ) (l : List ℝ) (x : ℝ) :
    ex p (fun y => exp (-(a * y))) l x ≤ exp (-(a * x) + a ^ 2 * (l.map (· ^ 2)).sum / 8) := by
  have q0 : 0 ≤ 1 - p := by linarith
  induction l generalizing x with
  | nil => simp [ex]
  | cons w l ih =>
    simp only [ex, smul_eq_mul, List.map_cons, List.sum_cons]
    set S := (l.map (· ^ 2)).sum
    calc _ ≤ (1 - p) * exp (-(a * (x - p * w)) + a ^ 2 * S / 8) + p * exp (-(a * (x + (1 - p) * w)) + a ^ 2 * S / 8) := by
          gcongr <;> exact ih _
      _ = exp (-(a * x) + a ^ 2 * S / 8) * ((1 - p) * exp (-(p * (-(a * w)))) + p * exp ((1 - p) * (-(a * w)))) := by
          have e1 : exp (-(a * (x - p * w)) + a ^ 2 * S / 8) = exp (-(a * x) + a ^ 2 * S / 8) * exp (-(p * (-(a * w)))) := by
            rw [← exp_add]; ring_nf
          have e2 : exp (-(a * (x + (1 - p) * w)) + a ^ 2 * S / 8) = exp (-(a * x) + a ^ 2 * S / 8) * exp ((1 - p) * (-(a * w))) := by
            rw [← exp_add]; ring_nf
          rw [e1, e2]; ring
      _ ≤ exp (-(a * x) + a ^ 2 * S / 8) * exp ((-(a * w)) ^ 2 / 8) := by gcongr; exact hoeffding_bit h0 h1 _
      _ = _ := by rw [← exp_add]; ring_nf

/-- Hoeffding's bound for the lower tail. -/
lemma tail_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {l : List ℝ} (hl : (l.map (· ^ 2)).sum = 1) {c z : ℝ}
    (hz : 0 ≤ c + z) : ex p (fun y => if y < -c then (1 : ℝ) else 0) l z ≤ exp (-(2 * (c + z) ^ 2)) := by
  have a0 : 0 ≤ 4 * (c + z) := by linarith
  have h : ∀ y : ℝ, (if y < -c then (1 : ℝ) else 0) ≤ exp (-(4 * (c + z) * c)) * exp (-(4 * (c + z) * y)) := fun y => by
    split_ifs with hy
    · rw [← exp_add]; apply one_le_exp; nlinarith
    · positivity
  refine (ex_mono h0 h1 h l z).trans ?_
  rw [ex_mul]
  refine (mul_le_mul_of_nonneg_left (ex_exp_le h0 h1 _ l z) (exp_pos _).le).trans (le_of_eq ?_)
  rw [hl, ← exp_add]; ring_nf

end KSums
