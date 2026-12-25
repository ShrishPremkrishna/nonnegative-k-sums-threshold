import KSums.Near
import KSums.Part12
import Mathlib.Algebra.Order.Chebyshev

/-!
# Part 17: near a triple the family is that of all sets avoiding it

`y = x - b`, `-H = ∑ i ∈ J, y i`, and `j` is the member of `J` with the largest `y j ≥ -H / 3`. On the points outside `J`: `u` is the
density of the losing `k`-sets, `v` that of the `(k - 1)`-sets that win with `j`. The count gives `v ≤ u (n - k - 2) / k`. If `S` loses, a
random `(k - 1)`-set off `S` and `J` wins with `j` with probability at least `.331` or `.373` (Cantelli), and `SmallSets` allows only
`β ^ (3/2)`, that is `.312` or `.354`, plus terms of higher order in `u`.
-/

namespace KSums

open Finset Real

lemma choose_half {N k : ℕ} (h : 2 * k ≤ N + 1) (hk : 1 ≤ k) : ((N + 1).choose k : ℝ) ≤ 2 * N.choose k := by
  have h1 := choose_down N k (by omega)
  have h2 : (2 * k : ℝ) ≤ N + 1 := by exact_mod_cast h
  have c : (0 : ℝ) ≤ (N + 1).choose k := Nat.cast_nonneg _
  push_cast at h1
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < N + 1)
  nlinarith [mul_le_mul_of_nonneg_right h2 c]

/-- Cantelli's bound against the last term of `SmallSets`, in two ranges of `β`. -/
lemma margin {β : ℝ} (h1 : 31 / 69 ≤ β) (h2 : β ≤ 1 / 2) : ∃ s t : ℝ, s - t = 0.019 ∧ 0 < s ∧ s < 1 ∧ 0 < t ∧ β ^ 3 ≤ t ^ 2 ∧
    s * (0.1001 * (β * (1 - β))) ≤ (1 - s) * (β - 1 / 3 - 1 / 200) ^ 2 := by
  rcases le_total β 0.46 with h | h
  · refine ⟨0.331, 0.312, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · exact (pow_le_pow_left₀ (by linarith) h 3).trans (by norm_num)
    · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h1)]
  · refine ⟨0.373, 0.354, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · exact (pow_le_pow_left₀ (by linarith) h2 3).trans (by norm_num)
    · nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h)]

lemma size_ok {n : ℝ} (h : 3000 ≤ n) : n / 10 ≤ (n / 100 - 1) ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h)]

theorem part17 : Part17 := by
  classical
  intro ⟨C, hC, small⟩
  set u₀ : ℝ := (0.019 / (3 * (1 + C))) ^ 2 with hu₀
  have u₀0 : 0 < u₀ := by positivity
  refine ⟨u₀ / 16, by positivity, 1000, fun k hk n n3 n31 x b J hx hJ hneg hsq hcount hd => ?_⟩
  obtain ⟨κ, rfl⟩ : ∃ κ, k = κ + 1 := ⟨k - 1, by omega⟩
  set Ω : Finset (Fin n) := Jᶜ with hΩ
  have cΩ : #Ω = n - 3 := by rw [card_compl, hJ, Fintype.card_fin]
  let y : Fin n → ℝ := fun i => x i - b
  obtain ⟨j, hj, hjm⟩ := exists_max_image J y (card_pos.1 (by omega))
  have jΩ : j ∉ Ω := by simp [hΩ, hj]
  let win : Finset (Fin n) → Prop := fun S => 0 ≤ ∑ i ∈ S, x i
  let U : Finset (Fin n) → Prop := fun S => ¬win S
  let V : Finset (Fin n) → Prop := fun T => win (insert j T)
  set u := lmean Ω (κ + 1) (chi U) with hu
  set v := lmean Ω κ (chi V) with hv
  have a1 : κ ≤ #Ω := by omega
  have a2 : κ + 1 ≤ #Ω := by omega
  have u0 : 0 ≤ u := lmean_nonneg fun S _ _ => chi_nonneg _ _
  have v0 : 0 ≤ v := lmean_nonneg fun S _ _ => chi_nonneg _ _
  have u1 : u ≤ 1 := by rw [← lmean_const a2 1]; exact lmean_mono fun S _ _ => chi_le_one _ _
  have cp : (0 : ℝ) < (n - 3).choose κ := choose_cast_pos (by omega)
  have cp' : (0 : ℝ) < (n - 3).choose (κ + 1) := choose_cast_pos (by omega)
  have nR : (3 * κ + 4 : ℝ) ≤ n := by exact_mod_cast (by omega : 3 * κ + 4 ≤ n)
  have nR' : (31 * n : ℝ) ≤ 100 * (κ + 1) := by exact_mod_cast n31
  have kR : (999 : ℝ) ≤ κ := by exact_mod_cast (by omega : 999 ≤ κ)
  have n0 : (0 : ℝ) < n := by linarith
  -- the count
  have hv1 : v * (κ + 1) ≤ u * (n - 3 - κ) := by
    have w : v * (n - 3).choose κ + (1 - u) * (n - 3).choose (κ + 1) ≤ #(wins (κ + 1) x) := by
      have h1 : ∑ S ∈ powersetCard (κ + 1) (insert j Ω), chi win S ≤ #(wins (κ + 1) x) := by
        rw [card_wins]
        exact sum_le_sum_of_subset_of_nonneg (powersetCard_mono (subset_univ _)) fun S _ _ => chi_nonneg _ _
      rw [sum_layer_insert jΩ, sum_eq_lmean a2, sum_eq_lmean a1, cΩ] at h1
      have : lmean Ω (κ + 1) (chi win) = lmean Ω (κ + 1) (fun S => 1 + (-1) * chi U S) :=
        lmean_congr fun S _ _ => by by_cases h : win S <;> simp [chi, U, h]
      rw [this, lmean_add, lmean_const a2, lmean_mul] at h1
      have e : lmean Ω κ (fun A => chi win (insert j A)) = v := rfl
      rw [e] at h1; linarith
    have h1 : (#(wins (κ + 1) x) : ℝ) ≤ (n - 3).choose (κ + 1) := by exact_mod_cast hcount
    have h2 : v * (n - 3).choose κ ≤ u * (n - 3).choose (κ + 1) := by linarith
    have h3 : ((n - 3).choose (κ + 1) : ℝ) * (κ + 1) = (n - 3).choose κ * (n - 3 - κ) := by
      have := Nat.choose_succ_right_eq (n - 3) κ
      have : (((n - 3).choose (κ + 1) * (κ + 1) : ℕ) : ℝ) = ((n - 3).choose κ * (n - 3 - κ) : ℕ) := by exact_mod_cast this
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at this
      push_cast at this; exact this
    refine le_of_mul_le_mul_right ?_ cp
    calc _ = v * (n - 3).choose κ * (κ + 1) := by ring
      _ ≤ u * (n - 3).choose (κ + 1) * (κ + 1) := by gcongr
      _ = _ := by rw [mul_assoc u, h3]; ring
  have hv2 : v ≤ 3 * u := by
    have : u * (n - 3 - κ) ≤ u * (3 * (κ + 1)) := mul_le_mul_of_nonneg_left (by linarith) u0
    exact le_of_mul_le_mul_right (by linarith) (by positivity : (0 : ℝ) < κ + 1)
  -- the losing sets are few
  have hsmall : u < u₀ := by
    have e : u * (n - 3).choose (κ + 1) = dens (κ + 1) (fun S => ¬0 ≤ ∑ i ∈ S, x i ∧ Disjoint J S) * n.choose (κ + 1) := by
      have h1 : (κ + 1) ≤ #(univ : Finset (Fin n)) := by simp; omega
      have := sum_eq_lmean h1 (chi fun S => ¬0 ≤ ∑ i ∈ S, x i ∧ Disjoint J S)
      rw [card_univ, Fintype.card_fin] at this
      rw [dens_eq]
      refine Eq.trans ?_ (this.trans ?_)
      · rw [hu, ← cΩ, ← sum_eq_lmean a2, ← sum_subset (powersetCard_mono (subset_univ Ω)) fun S hS hS' => ?_]
        · refine sum_congr rfl fun S hS => ?_
          have : Disjoint J S := subset_compl_iff_disjoint_left.1 (mem_powersetCard.1 hS).1
          simp [chi, U, win, this]
        · have : ¬Disjoint J S := fun h => hS' (mem_powersetCard.2 ⟨subset_compl_iff_disjoint_left.2 h, (mem_powersetCard.1 hS).2⟩)
          simp [chi, this]
      · congr 2; funext S; simp only [chi]; congr!
    have c : (n.choose (κ + 1) : ℝ) ≤ 8 * (n - 3).choose (κ + 1) := by
      obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 + 1 + 1 := ⟨n - 3, by omega⟩
      have b1 := choose_half (N := N + 1 + 1) (k := κ + 1) (by omega) (by omega)
      have b2 := choose_half (N := N + 1) (k := κ + 1) (by omega) (by omega)
      have b3 := choose_half (N := N) (k := κ + 1) (by omega) (by omega)
      simp only [Nat.reduceSubDiff] at *
      linarith
    have : u * (n - 3).choose (κ + 1) ≤ (u₀ / 2) * (n - 3).choose (κ + 1) := by
      rw [e]
      calc _ ≤ u₀ / 16 * n.choose (κ + 1) := by gcongr
        _ ≤ u₀ / 16 * (8 * (n - 3).choose (κ + 1)) := by gcongr
        _ = _ := by ring
    have := le_of_mul_le_mul_right this cp'
    linarith
  -- the constants
  set M : ℝ := n - 4 - κ with hM
  have M0 : 0 < M := by linarith
  set β : ℝ := κ / M with hβ
  have βM : β * M = κ := by rw [hβ]; field_simp
  have β1 : 31 / 69 ≤ β := by rw [hβ, div_le_div_iff₀ (by norm_num) M0]; linarith
  have β2 : β ≤ 1 / 2 := by rw [hβ, div_le_div_iff₀ M0 (by norm_num)]; linarith
  obtain ⟨s, t, hst, s0, s1, t0, ht, hs⟩ := margin β1 β2
  obtain ⟨H, hH⟩ : ∃ H, H = -∑ i ∈ J, y i := ⟨_, rfl⟩
  have H0 : 0 < H := by rw [hH]; linarith
  have hsq' : ∑ i ∈ Ω, y i ^ 2 ≤ H ^ 2 / 10 := by rw [hH, neg_sq]; linarith
  have sy : ∑ i, y i = -(n * b) := by simp only [y]; rw [sum_sub_distrib, hx]; simp
  have sΩ : ∑ i ∈ Ω, y i = H - n * b := by have := sum_add_sum_compl J y; rw [sy] at this; rw [hH]; linarith
  have yj : -(H / 3) ≤ y j := by
    have := sum_le_card_nsmul J y (y j) hjm
    rw [hJ, nsmul_eq_mul] at this; push_cast at this; linarith
  have hb : |b| ≤ H / 100 := by
    have h1 : (∑ i ∈ Ω, y i) ^ 2 ≤ ((n / 100 - 1) * H) ^ 2 := by
      have h2 := sq_sum_le_card_mul_sum_sq (s := Ω) (f := y)
      have h3 : (#Ω : ℝ) ≤ n := by rw [cΩ]; exact_mod_cast Nat.sub_le n 3
      calc _ ≤ (#Ω : ℝ) * ∑ i ∈ Ω, y i ^ 2 := h2
        _ ≤ n * (H ^ 2 / 10) := mul_le_mul h3 hsq' (sum_nonneg fun _ _ => sq_nonneg _) n0.le
        _ = n / 10 * H ^ 2 := by ring
        _ ≤ (n / 100 - 1) ^ 2 * H ^ 2 := mul_le_mul_of_nonneg_right (size_ok (by linarith)) (sq_nonneg H)
        _ = _ := by ring
    have h2 := abs_le_of_sq_le_sq h1 (mul_nonneg (by linarith) H0.le)
    rw [sΩ, abs_le] at h2
    rw [abs_le]
    constructor <;> refine le_of_mul_le_mul_left ?_ n0 <;> linarith [h2.1, h2.2]
  -- the lower bound
  have lower : s * u ≤ lmean Ω (κ + 1) (fun S => chi U S * lmean (Ω \ S) κ (chi V)) := by
    rw [hu, ← lmean_mul]
    refine lmean_mono fun S hS hcS => ?_
    by_cases hU : U S
    · have hc : #(Ω \ S) = n - 4 - κ := by rw [card_sdiff_of_subset hS, cΩ, hcS]; omega
      have hcR : (#(Ω \ S) : ℝ) = M := by rw [hc, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num [hM]
      have hκ : κ ≤ #(Ω \ S) := by omega
      let Z : Finset (Fin n) → ℝ := fun T => ∑ i ∈ T, y i + (y j + (κ + 1) * b)
      have lose : ∑ i ∈ S, y i < -((κ + 1) * b) := by
        have : ∑ i ∈ S, x i < 0 := not_le.1 hU
        simp only [y]; rw [sum_sub_distrib, sum_const, hcS, nsmul_eq_mul]; push_cast; linarith
      have hm : lmean (Ω \ S) κ Z = β * ∑ i ∈ Ω \ S, y i + (y j + (κ + 1) * b) := by
        rw [lmean_add, lmean_const hκ, mean_lin y hκ, hcR]
      have sR : H - n * b + (κ + 1) * b ≤ ∑ i ∈ Ω \ S, y i := by
        have := sum_sdiff hS (f := y); rw [sΩ] at this; linarith
      have hμ : (β - 1 / 3 - 1 / 200) * H ≤ β * ∑ i ∈ Ω \ S, y i + (y j + (κ + 1) * b) := by
        have h1 := mul_le_mul_of_nonneg_left sR (by linarith : 0 ≤ β)
        have h2 : β * (H - n * b + (κ + 1) * b) + (κ + 1) * b = β * H + (1 - 3 * β) * b := by
          have : (n : ℝ) = M + 4 + κ := by rw [hM]; ring
          rw [this]; linear_combination (-b) * βM
        have h3 : -(H / 200) ≤ (1 - 3 * β) * b := by
          have : |(1 - 3 * β) * b| ≤ 1 / 2 * (H / 100) := by
            rw [abs_mul]; exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) hb (abs_nonneg _) (by norm_num)
          linarith [(abs_le.1 this).1]
        linarith
      have hv : lmean (Ω \ S) κ (fun T => (Z T - (β * ∑ i ∈ Ω \ S, y i + (y j + (κ + 1) * b))) ^ 2) ≤ 0.1001 * (β * (1 - β)) * H ^ 2 := by
        have h1 := var_le (Ω := Ω \ S) (a := κ) y hκ (by omega)
        rw [hcR] at h1
        have h2 : ∑ i ∈ Ω \ S, y i ^ 2 ≤ H ^ 2 / 10 := (sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => sq_nonneg _).trans hsq'
        have h3 : κ * (M - κ) / (M * (M - 1)) ≤ 1.001 * (β * (1 - β)) := by
          have : β * (1 - β) = κ * (M - κ) / (M * M) := by rw [hβ]; field_simp
          rw [this, mul_div_assoc', div_le_div_iff₀ (mul_pos M0 (by linarith)) (by positivity)]
          have : 0 ≤ κ * (M - κ) * M := mul_nonneg (mul_nonneg (by linarith) (by linarith)) M0.le
          linear_combination mul_nonneg this (by linarith : 0 ≤ 0.001 * M - 1.001)
        have h4 : 0 ≤ β * (1 - β) := mul_nonneg (by linarith) (by linarith)
        calc _ = lmean (Ω \ S) κ (fun T => (∑ i ∈ T, y i - κ / M * ∑ i ∈ Ω \ S, y i) ^ 2) :=
              lmean_congr fun T _ _ => by simp only [Z]; rw [← hβ]; ring
          _ ≤ _ := h1
          _ ≤ 1.001 * (β * (1 - β)) * (H ^ 2 / 10) := mul_le_mul h3 h2 (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
          _ = _ := by ring
      have d0 : 0 < (β - 1 / 3 - 1 / 200) * H := mul_pos (by linarith) H0
      have w0 : 0 ≤ 0.1001 * (β * (1 - β)) * H ^ 2 := by
        have : 0 ≤ β * (1 - β) := mul_nonneg (by linarith) (by linarith)
        positivity
      have cant := cantelli_layer hκ Z d0 hμ w0 hm hv
      have e : lmean (Ω \ S) κ (chi fun T => 0 ≤ Z T) = lmean (Ω \ S) κ (chi V) := lmean_congr fun T hT hcT => by
        have jT : j ∉ T := fun h => jΩ (sdiff_subset (hT h))
        have : ∑ i ∈ insert j T, x i = Z T := by
          simp only [Z, y]; rw [sum_insert jT, sum_sub_distrib, sum_const, hcT, nsmul_eq_mul]; ring
        simp only [chi, V, win, this]
      rw [e] at cant
      have : s ≤ lmean (Ω \ S) κ (chi V) := by
        refine le_trans ?_ cant
        rw [le_div_iff₀ (by positivity)]
        linear_combination mul_le_mul_of_nonneg_right hs (sq_nonneg H)
      have c1 : chi U S = 1 := by simp only [chi, hU, ite_true]
      rw [c1]; linarith
    · have c1 : chi U S = 0 := by simp only [chi, hU, ite_false]
      rw [c1]; simp
  have upper := small_on small Ω (κ + 1) κ U V (by omega) (by omega) (by omega) (by omega) (by omega)
  -- the last term
  have θ : sing2 #Ω (κ + 1) κ * √(u * v) ≤ (s - 0.019) * u := by
    have hs' : s - 0.019 = t := by linarith
    have cN : (#Ω : ℝ) = M + 1 + κ := by rw [cΩ, Nat.cast_sub (by omega), hM]; push_cast; ring
    rw [hs', sing2, ← sqrt_mul' _ (mul_nonneg u0 v0), sqrt_le_iff, cN]
    refine ⟨by positivity, ?_⟩
    push_cast
    have M1 : 0 < M - 1 := by linarith
    have hv3 : v ≤ u * ((M + 1) / (κ + 1)) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]; rw [show M + 1 = n - 3 - κ by rw [hM]; ring]; exact hv1
    have r : (κ - 1) / (M - 1) ≤ β := by rw [hβ, div_le_div_iff₀ M1 M0]; linarith
    have r0 : 0 ≤ ((κ : ℝ) - 1) / (M - 1) := div_nonneg (by linarith) M1.le
    have q0 : 0 ≤ ((κ : ℝ) + 1) * (κ + 1 - 1) * (κ * (κ - 1)) / ((M + 1 + κ - (κ + 1)) * (M + 1 + κ - (κ + 1) - 1) * ((M + 1 + κ - κ) * (M + 1 + κ - κ - 1))) := by
      have e1 : (M + 1 + κ - (κ + 1) : ℝ) = M := by ring
      have e2 : (M + 1 + κ - κ : ℝ) = M + 1 := by ring
      rw [e1, e2]
      exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith))) (mul_nonneg (mul_nonneg M0.le M1.le) (mul_nonneg (by linarith) (by linarith)))
    calc _ ≤ _ * (u * (u * ((M + 1) / (κ + 1)))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv3 u0) q0
      _ = β ^ 2 * ((κ - 1) / (M - 1)) * u ^ 2 := by
        have e1 : (M + 1 + κ - (κ + 1) : ℝ) = M := by ring
        have e2 : (M + 1 + κ - κ : ℝ) = M + 1 := by ring
        have e3 : (κ + 1 - 1 : ℝ) = κ := by ring
        have e4 : (M + 1 - 1 : ℝ) = M := by ring
        rw [e1, e2, e3, e4, hβ]; field_simp
      _ ≤ β ^ 2 * β * u ^ 2 := by gcongr
      _ = β ^ 3 * u ^ 2 := by ring
      _ ≤ t ^ 2 * u ^ 2 := by gcongr
      _ = _ := by ring
  have z : u = 0 := small_gap hC (by norm_num) u0 u1 v0 hv2 (lower.trans upper) θ hsmall
  -- the end
  intro S hS
  obtain ⟨hS1, hS2⟩ := mem_filter.1 hS
  refine mem_filter.2 ⟨hS1, ?_⟩
  have := chi_zero z (mem_powersetCard.2 ⟨subset_compl_iff_disjoint_left.2 hS2, (mem_powersetCard.1 hS1).2⟩)
  simpa only [U, win, not_not] using this

end KSums
