import KSums.Part14

/-!
# Part 15: disjoint pairs from two families of small density

The indicator of `U` is `u + X + f`, with `X S = ∑ i ∈ S, y i` of total 0 and `f` orthogonal to all functions of degree at most 1. The
coefficients are explicit: `y i` is a multiple of the covariance of `U` with `i ∈ S`. A family of density `u` has a linear part of
size at most `C ^ (1/4) u ^ (3/4)`, by the fourth moment.
-/

namespace KSums

open Finset Real Layer

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma pair_left {a b : ℕ} (f g : Finset ι → ℝ) :
    pairMean a b f g = lmean univ a (fun S => f S * lmean Sᶜ b g) := by
  unfold pairMean
  change _ = (∑ S ∈ powersetCard a univ, f S * lmean Sᶜ b g) / ((Fintype.card ι).choose a : ℝ)
  rw [mul_comm ((Fintype.card ι).choose a : ℝ), ← div_div, sum_div]
  congr 1
  refine sum_congr rfl fun S hS => ?_
  have e : (powersetCard b univ).filter (fun T => Disjoint S T) = powersetCard b Sᶜ := by
    ext T; simp only [mem_filter, mem_powersetCard, subset_univ, true_and, subset_compl_iff_disjoint_left]; tauto
  rw [← sum_filter, e, ← mul_sum, lmean, card_compl, (mem_powersetCard.1 hS).2, mul_div_assoc]

lemma choose_sym {N a b : ℕ} (_ : a + b ≤ N) : (N.choose a : ℝ) * (N - a).choose b = N.choose b * (N - b).choose a := by
  have h1 := Nat.choose_mul (n := N) (k := a + b) (s := a) (by omega)
  have h2 := Nat.choose_mul (n := N) (k := a + b) (s := b) (by omega)
  rw [Nat.add_sub_cancel_left] at h1
  rw [Nat.add_sub_cancel] at h2
  rw [Nat.choose_symm_add, h2] at h1
  exact_mod_cast h1.symm

lemma pair_symm {a b : ℕ} (h : a + b ≤ Fintype.card ι) (f g : Finset ι → ℝ) : pairMean a b f g = pairMean b a g f := by
  unfold pairMean
  rw [choose_sym h, sum_comm]
  congr 1
  exact sum_congr rfl fun T _ => sum_congr rfl fun S _ => by simp only [disjoint_comm (a := S), mul_comm (f S)]

lemma pair_right {a b : ℕ} (h : a + b ≤ Fintype.card ι) (f g : Finset ι → ℝ) :
    pairMean a b f g = lmean univ b (fun T => g T * lmean Tᶜ a f) := by rw [pair_symm h, pair_left]

omit [Fintype ι] [DecidableEq ι] in
lemma lmean_cs {Ω : Finset ι} {a : ℕ} (f g : Finset ι → ℝ) :
    lmean Ω a (fun S => f S * g S) ^ 2 ≤ lmean Ω a (fun S => f S ^ 2) * lmean Ω a (fun S => g S ^ 2) := by
  unfold lmean
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq _ _ _) (sq_nonneg _)

/-- The covariance of two linear functions, one of them a membership. -/
lemma mean_mem_lin {y : ι → ℝ} {a : ℕ} (hy : ∑ i, y i = 0) (h : a ≤ Fintype.card ι) (h2 : 2 ≤ Fintype.card ι) (i : ι) :
    lmean univ a (fun S => mm i S * ∑ j ∈ S, y j) = a * (Fintype.card ι - a) / (Fintype.card ι * (Fintype.card ι - 1)) * y i := by
  set N := Fintype.card ι with hN
  have hu : #(univ : Finset ι) = N := rfl
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  let e : ι → ℝ := fun j => (if j = i then 1 else 0) - 1 / N
  have he : ∑ j, e j = 0 := by simp only [e]; rw [sum_sub_distrib]; simp [← hN]; field_simp; ring
  have hs : ∑ j, (y j + e j) = 0 := by rw [sum_add_distrib, hy, he, add_zero]
  have v1 := var_lin (Ω := univ) (a := a) hs h h2
  have v2 := var_lin (Ω := univ) (a := a) hy h h2
  have v3 := var_lin (Ω := univ) (a := a) he h h2
  have l1 := mean_lin (Ω := univ) (a := a) y h
  rw [hu] at v1 v2 v3 l1
  rw [hy, mul_zero] at l1
  have s1 : ∑ j, (y j + e j) ^ 2 = ∑ j, y j ^ 2 + ∑ j, e j ^ 2 + 2 * y i := by
    have : ∑ j, y j * e j = y i := by simp only [e, mul_sub, sum_sub_distrib]; rw [← sum_mul, hy]; simp
    rw [← this, mul_sum, ← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
  have s2 : lmean univ a (fun S => (∑ j ∈ S, (y j + e j)) ^ 2) = lmean univ a (fun S => (∑ j ∈ S, y j) ^ 2) +
      lmean univ a (fun S => (∑ j ∈ S, e j) ^ 2) + (2 * lmean univ a (fun S => mm i S * ∑ j ∈ S, y j) + (-(2 * a / N)) * lmean univ a (fun S => ∑ j ∈ S, y j)) := by
    rw [← lmean_mul, ← lmean_mul, ← lmean_add, ← lmean_add, ← lmean_add]
    refine lmean_congr fun S _ hS => ?_
    have : ∑ j ∈ S, e j = mm i S - a / N := by
      simp only [e, sum_sub_distrib, sum_const, hS, nsmul_eq_mul, mm, sum_ite_eq']; ring
    rw [sum_add_distrib, this]; ring
  rw [v1, v2, v3, l1, s1] at s2
  linarith

lemma four_of_two {e u m f K : ℝ} (h1 : e ^ 2 ≤ u * m) (h2 : m ^ 2 ≤ u * f) (h3 : f ≤ K) (u0 : 0 ≤ u) : e ^ 4 ≤ u ^ 3 * K := by
  calc e ^ 4 = (e ^ 2) ^ 2 := by ring
    _ ≤ (u * m) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = u ^ 2 * m ^ 2 := by ring
    _ ≤ u ^ 2 * (u * f) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ ≤ u ^ 2 * (u * K) := by gcongr
    _ = _ := by ring

/-- A family of density `u` has small covariance with a linear function. -/
lemma indicator_lin {C : ℝ} {a : ℕ} {y : ι → ℝ} {U : Finset (Finset ι)}
    (h4 : lmean univ a (fun S => (∑ i ∈ S, y i) ^ 4) ≤ C * lmean univ a (fun S => (∑ i ∈ S, y i) ^ 2) ^ 2) :
    lmean univ a (fun S => (if S ∈ U then 1 else 0) * ∑ i ∈ S, y i) ^ 4 ≤
      lmean univ a (fun S => if S ∈ U then 1 else 0) ^ 3 * (C * lmean univ a (fun S => (∑ i ∈ S, y i) ^ 2) ^ 2) := by
  have key : ∀ F X : Finset ι → ℝ, (∀ S, F S ^ 2 = F S) → (∀ S, 0 ≤ F S) →
      lmean univ a (fun S => X S ^ 4) ≤ C * lmean univ a (fun S => X S ^ 2) ^ 2 →
      lmean univ a (fun S => F S * X S) ^ 4 ≤ lmean univ a F ^ 3 * (C * lmean univ a (fun S => X S ^ 2) ^ 2) := fun F X F2 F0 h4 => by
    have c1 := lmean_cs (Ω := univ) (a := a) F (fun S => F S * X S)
    have c2 := lmean_cs (Ω := univ) (a := a) F (fun S => X S ^ 2)
    have e1 : (fun S => F S * (F S * X S)) = fun S => F S * X S := funext fun S => by rw [← mul_assoc, ← sq, F2]
    have e2 : (fun S => (F S * X S) ^ 2) = fun S => F S * X S ^ 2 := funext fun S => by rw [mul_pow, F2]
    have e3 : (fun S => (X S ^ 2) ^ 2) = fun S => X S ^ 4 := funext fun S => by ring
    have e4 : (fun S => F S ^ 2) = F := funext F2
    rw [e1, e2, e4] at c1
    rw [e3, e4] at c2
    exact four_of_two c1 c2 h4 (lmean_nonneg fun S _ _ => F0 S)
  exact key (fun S => if S ∈ U then 1 else 0) (fun S => ∑ i ∈ S, y i) (fun S => by split_ifs <;> norm_num)
    (fun S => by split_ifs <;> norm_num) h4

theorem part15 : Part15 := by
  intro h13 ⟨C, hC, h14⟩
  refine ⟨√C, sqrt_pos.2 hC, fun ι _ _ a b U V u v ha hb hab ha5 hb5 hu hv => ?_⟩
  simp only [layerMean_eq] at hu hv h14
  set N := Fintype.card ι with hN
  have hcard : #(univ : Finset ι) = N := rfl
  have a1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have b1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have ab : (a : ℝ) + b ≤ N := by exact_mod_cast hab
  have h2 : 2 ≤ N := by omega
  have haN : a ≤ N := by omega
  have hbN : b ≤ N := by omega
  have hNb : (0 : ℝ) < N - b := by linarith
  have hden : (0 : ℝ) < N * (N - 1) := mul_pos (by linarith) (by linarith)
  set F : Finset ι → ℝ := fun S => if S ∈ U then 1 else 0
  set G : Finset ι → ℝ := fun T => if T ∈ V then 1 else 0
  have F2 : ∀ S, F S ^ 2 = F S := fun S => by simp only [F]; split_ifs <;> norm_num
  have G2 : ∀ S, G S ^ 2 = G S := fun S => by simp only [G]; split_ifs <;> norm_num
  have u0 : 0 ≤ u := hu ▸ lmean_nonneg fun S _ _ => by simp only [F]; split_ifs <;> norm_num
  have v0 : 0 ≤ v := hv ▸ lmean_nonneg fun S _ _ => by simp only [G]; split_ifs <;> norm_num
  -- the linear part
  set c : ℝ := a * (N - a) / (N * (N - 1)) with hc
  have c0 : 0 < c := div_pos (mul_pos (by linarith) (by linarith)) hden
  let m : ι → ℝ := fun i => lmean univ a (fun S => mm i S * F S)
  let y : ι → ℝ := fun i => (m i - a / N * u) / c
  have hm : ∑ i, m i = a * u := by
    rw [← lmean_sum, hu, ← lmean_mul]
    refine lmean_congr fun S _ hS => ?_
    rw [← sum_mul]; congr 1; simp [mm, hS]
  have hy : ∑ i, y i = 0 := by
    simp only [y]; rw [← sum_div, sum_sub_distrib, hm, sum_const, card_univ, ← hN, nsmul_eq_mul]
    have : (N : ℝ) ≠ 0 := by linarith
    field_simp; ring
  let X : Finset ι → ℝ := fun S => ∑ i ∈ S, y i
  set P := lmean univ a (fun S => X S ^ 2) with hP
  have P0 : 0 ≤ P := lmean_nonneg fun _ _ _ => sq_nonneg _
  have hPv : P = c * ∑ i, y i ^ 2 := var_lin (Ω := univ) hy haN h2
  have EX : lmean univ a X = 0 := by have := mean_lin (Ω := univ) (a := a) y haN; rw [hy, mul_zero] at this; exact this
  have EFX : lmean univ a (fun S => F S * X S) = P := by
    have e1 : lmean univ a (fun S => F S * X S) = ∑ i, y i * m i := by
      rw [sum_congr rfl fun i _ => (lmean_mul (y i) fun S => mm i S * F S).symm, ← lmean_sum]
      refine lmean_congr fun S _ _ => ?_
      simp only [X]; rw [sum_mm, mul_sum]; exact sum_congr rfl fun i _ => by ring
    have e2 : ∀ i, y i * m i = c * y i ^ 2 + a / N * u * y i := fun i => by
      have : m i = c * y i + a / N * u := by simp only [y]; field_simp; ring
      rw [this]; ring
    rw [e1, sum_congr rfl fun i _ => e2 i, sum_add_distrib, ← mul_sum, ← mul_sum, hy, mul_zero, add_zero, hPv]
  -- the rest
  let f : Finset ι → ℝ := fun S => F S - u - X S
  have f0 : lmean univ a f = 0 := by
    have : lmean univ a F = lmean univ a (fun S => f S + (u + X S)) := lmean_congr fun S _ _ => by simp only [f]; ring
    rw [lmean_add, lmean_add, lmean_const haN, EX, ← hu] at this; linarith
  have f1 : ∀ i, lmean univ a (fun S => if i ∈ S then f S else 0) = 0 := fun i => by
    have : lmean univ a (fun S => mm i S * F S) = lmean univ a (fun S => (if i ∈ S then f S else 0) + (u * mm i S + mm i S * X S)) :=
      lmean_congr fun S _ _ => by simp only [f, mm]; split_ifs <;> ring
    have mi : lmean univ a (fun S => mm i S) = a / N := mean_mem (mem_univ i) haN
    rw [lmean_add, lmean_add, lmean_mul, mi, show lmean univ a (fun S => mm i S * X S) = c * y i from mean_mem_lin hy haN h2 i] at this
    have : c * y i = m i - a / N * u := by simp only [y]; field_simp
    linarith [show m i = lmean univ a (fun S => mm i S * F S) from rfl]
  have f2 : lmean univ a (fun S => f S ^ 2) ≤ u := by
    have : lmean univ a (fun S => f S ^ 2 + 2 * (F S * X S)) = lmean univ a (fun S => (1 - 2 * u) * F S + (u ^ 2 + (2 * u * X S + X S ^ 2))) :=
      lmean_congr fun S _ _ => by simp only [f]; linear_combination F2 S
    rw [lmean_add, lmean_add, lmean_add, lmean_add, lmean_mul, lmean_mul, lmean_mul, lmean_const haN, EFX, EX, ← hu, ← hP] at this
    nlinarith
  -- the three terms
  have t3 := h13 ι a b f G ha hb hab f0 f1
  simp only [layerMean_eq, G2, ← hN] at t3
  rw [← hv] at t3
  have t3' : pairMean a b f G ≤ sing2 N a b * √(u * v) :=
    (le_abs_self _).trans (t3.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (mul_le_mul_of_nonneg_right f2 v0)) (sqrt_nonneg _)))
  have t1 : pairMean a b (fun _ => u) G = u * v := by
    rw [pair_right hab, hv, ← lmean_mul]
    refine lmean_congr fun T _ hT => ?_
    rw [lmean_const (by rw [card_compl, hT]; omega)]; ring
  set Q := lmean univ b (fun T => G T * X T) with hQ
  have t2 : pairMean a b X G = -(a / (N - b)) * Q := by
    rw [pair_right hab, hQ, ← lmean_mul]
    refine lmean_congr fun T _ hT => ?_
    have hT' : #Tᶜ = N - b := by rw [card_compl, hT]
    rw [show lmean Tᶜ a X = _ from mean_lin y (by omega), hT', Nat.cast_sub hbN,
      show ∑ i ∈ Tᶜ, y i = -X T by have := sum_add_sum_compl T y; simp only [X]; linarith]
    ring
  have split : pairMean a b F G = pairMean a b (fun _ => u) G + pairMean a b X G + pairMean a b f G := by
    simp only [pair_left]
    rw [← lmean_add, ← lmean_add]
    exact lmean_congr fun S _ _ => by simp only [f]; ring
  -- the linear term
  have PU : P ^ 2 ≤ C * u ^ 3 := by
    have := indicator_lin (U := U) (h14 ι a y ha5 (by omega) hy)
    change lmean univ a (fun S => F S * X S) ^ 4 ≤ lmean univ a F ^ 3 * (C * P ^ 2) at this
    rw [EFX, ← hu] at this
    rcases P0.eq_or_lt with h | h
    · rw [← h, zero_pow two_ne_zero]; positivity
    · refine le_of_mul_le_mul_right ?_ (by positivity : 0 < P ^ 2); nlinarith
  have QV : (-(a / (N - b)) * Q) ^ 4 ≤ (√C * (u * v) ^ (3 / 4 : ℝ)) ^ 4 := by
    have h1 := indicator_lin (U := V) (h14 ι b y hb5 (by omega) hy)
    change Q ^ 4 ≤ lmean univ b G ^ 3 * (C * lmean univ b (fun T => X T ^ 2) ^ 2) at h1
    rw [show lmean univ b (fun T => X T ^ 2) = _ from var_lin (Ω := univ) hy hbN h2, ← hv, hcard] at h1
    set S2 := ∑ i, y i ^ 2
    have S0 : 0 ≤ S2 := sum_nonneg fun _ _ => sq_nonneg _
    have h3 : (a / (N - b) : ℝ) ^ 2 * (b * (N - b) / (N * (N - 1)) * S2) ≤ P := by
      rw [hPv, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ S0
      rw [hc, div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) hden]
      have : (a : ℝ) * b ≤ (N - a) * (N - b) := by nlinarith
      have h' : (a : ℝ) ^ 2 * (b * (N - b)) ≤ a * (N - a) * (N - b) ^ 2 := by
        have := mul_le_mul_of_nonneg_left this (mul_nonneg (by linarith : (0 : ℝ) ≤ a) hNb.le)
        nlinarith
      calc _ = (a : ℝ) ^ 2 * (b * (N - b)) * (N * (N - 1)) := by ring
        _ ≤ a * (N - a) * (N - b) ^ 2 * (N * (N - 1)) := mul_le_mul_of_nonneg_right h' hden.le
        _ = _ := by ring
    have h30 : 0 ≤ (a / (N - b) : ℝ) ^ 2 * (b * (N - b) / (N * (N - 1)) * S2) := by positivity
    have w : ((u * v) ^ (3 / 4 : ℝ)) ^ 4 = (u * v) ^ 3 := by
      rw [← rpow_natCast, ← rpow_mul (mul_nonneg u0 v0), ← rpow_natCast]; norm_num
    calc (-(a / (N - b)) * Q) ^ 4 = (a / (N - b) : ℝ) ^ 4 * Q ^ 4 := by ring
      _ ≤ (a / (N - b) : ℝ) ^ 4 * (v ^ 3 * (C * (b * (N - b) / (N * (N - 1)) * S2) ^ 2)) := by gcongr
      _ = v ^ 3 * (C * ((a / (N - b) : ℝ) ^ 2 * (b * (N - b) / (N * (N - 1)) * S2)) ^ 2) := by ring
      _ ≤ v ^ 3 * (C * P ^ 2) := by gcongr
      _ ≤ v ^ 3 * (C * (C * u ^ 3)) := by gcongr
      _ = (√C ^ 2) ^ 2 * (u * v) ^ 3 := by rw [sq_sqrt hC.le]; ring
      _ = _ := by rw [mul_pow (√C), w]; ring
  have t2' : pairMean a b X G ≤ √C * (u * v) ^ (3 / 4 : ℝ) := by
    rw [t2]
    refine (le_abs_self _).trans (le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) ?_)
    rw [Even.pow_abs (by decide)]; exact QV
  rw [split, t1]
  linarith

end

end KSums
