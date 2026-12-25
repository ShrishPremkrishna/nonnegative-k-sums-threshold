import KSums.Near

/-!
# Part 18: the examples, binomial identities, and the cubic

The first crossing is at least `k / p` by the cubic, and at most `⌈k / p⌉ + 6` by a direct estimate (`crossed_of_large`).
-/

namespace KSums

open Finset Real Filter

lemma avoid_eq {n : ℕ} (k : ℕ) (J : Finset (Fin n)) : avoid k J = powersetCard k Jᶜ := by
  ext S; simp only [avoid, mem_filter, mem_powersetCard, subset_univ, true_and, subset_compl_iff_disjoint_left]; tauto

lemma card_avoid {n : ℕ} (k : ℕ) (J : Finset (Fin n)) (hJ : #J = 3) : #(avoid k J) = (n - 3).choose k := by
  rw [avoid_eq, card_powersetCard, card_compl, Fintype.card_fin, hJ]

lemma card_star {n : ℕ} (k : ℕ) (i : Fin n) (hk : 1 ≤ k) : #(star k i) = (n - 1).choose (k - 1) := by
  obtain ⟨κ, rfl⟩ : ∃ κ, k = κ + 1 := ⟨k - 1, by omega⟩
  have hi : i ∉ univ.erase i := notMem_erase i _
  have h := sum_layer_insert hi κ (fun S => if i ∈ S then 1 else 0)
  rw [insert_erase (mem_univ i), sum_eq_zero (s := powersetCard (κ + 1) (univ.erase i)) fun S hS => ite_eq_right fun h => hi ((mem_powersetCard.1 hS).1 h),
    zero_add, sum_congr rfl fun A _ => ite_eq_left (mem_insert_self i A), ← sum_filter, sum_const, sum_const, card_powersetCard,
    card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one] at h
  exact_mod_cast h

lemma star_frac {k n : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) : ((n - 1).choose (k - 1) : ℝ) = k / n * n.choose k := by
  obtain ⟨κ, rfl⟩ : ∃ κ, k = κ + 1 := ⟨k - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have : ((m + 1 : ℕ) : ℝ) * m.choose κ = (m + 1).choose (κ + 1) * (κ + 1 : ℕ) := by exact_mod_cast Nat.add_one_mul_choose_eq m κ
  have p : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [Nat.add_sub_cancel]
  rw [div_mul_eq_mul_div, eq_div_iff p]; linarith

/-- Three steps down, as an equation. -/
lemma triple_eq {k m : ℕ} (h : k ≤ m) : ((m : ℝ) + 3) * (m + 2) * (m + 1) * m.choose k =
    (m + 3 - k) * (m + 2 - k) * (m + 1 - k) * (m + 3).choose k := by
  have h1 := choose_down m k h
  have h2 := choose_down (m + 1) k (by omega)
  have h3 := choose_down (m + 1 + 1) k (by omega)
  push_cast at h1 h2 h3
  rw [show m + 1 + 1 + 1 = m + 3 from rfl] at h3
  linear_combination ((m : ℝ) + 3) * (m + 2) * h1 + ((m : ℝ) + 3) * (m + 1 - k) * h2 + ((m : ℝ) + 2 - k) * (m + 1 - k) * h3

lemma triple_frac {k n : ℕ} (h : 3 * k < n) (hk : 1 ≤ k) : ((n - 3).choose k : ℝ) ≤ (1 - k / n) ^ 3 * n.choose k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have e := triple_eq (k := k) (m := m) (by omega)
  have c : (0 : ℝ) < (m + 3).choose k := choose_cast_pos (by omega)
  have mR : (3 * k + 1 : ℝ) ≤ m + 3 := by exact_mod_cast (by omega : 3 * k + 1 ≤ m + 3)
  have kR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  simp only [Nat.add_sub_cancel]
  push_cast
  have q : (1 : ℝ) - k / (m + 3) = (m + 3 - k) / (m + 3) := by field_simp
  rw [q, div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have g1 : ((m : ℝ) + 3) * (m + 2 - k) ≤ (m + 3 - k) * (m + 2) := by nlinarith
  have g2 : ((m : ℝ) + 3) * (m + 1 - k) ≤ (m + 3 - k) * (m + 1) := by nlinarith
  have g := mul_le_mul g1 g2 (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith))
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < (m + 2) * (m + 1))
  calc _ = (((m : ℝ) + 3) * (m + 2) * (m + 1) * m.choose k) * (m + 3) ^ 2 := by ring
    _ = (m + 3 - k) * (m + 3).choose k * (((m : ℝ) + 3) * (m + 2 - k) * ((m + 3) * (m + 1 - k))) := by rw [e]; ring
    _ ≤ (m + 3 - k) * (m + 3).choose k * ((m + 3 - k) * (m + 2) * ((m + 3 - k) * (m + 1))) :=
        mul_le_mul_of_nonneg_left g (mul_nonneg (by linarith) c.le)
    _ = _ := by ring

/-- `Crossed` in real numbers. -/
lemma crossed_real {k m : ℕ} (h : k ≤ m + 1) : Crossed (m + 3) k ↔ (k : ℝ) * (m + 2) * (m + 1) ≤ (m + 3 - k) * (m + 2 - k) * (m + 1 - k) := by
  unfold Crossed
  rw [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - k - 1 = m + 2 - k by omega, show m + 3 - k - 2 = m + 1 - k by omega,
    ← Nat.cast_le (α := ℝ)]
  push_cast [Nat.cast_sub (show k ≤ m + 3 by omega), Nat.cast_sub (show k ≤ m + 2 by omega), Nat.cast_sub h]
  rfl

lemma crossed_iff' {k n : ℕ} (hk : 1 ≤ k) (h : 3 * k < n) : Crossed n k ↔ (n - 1).choose (k - 1) ≤ (n - 3).choose k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [crossed_real (by omega), ← Nat.cast_le (α := ℝ), star_frac hk (by omega)]
  have e := triple_eq (k := k) (m := m) (by omega)
  have c : (0 : ℝ) < (m + 3).choose k := choose_cast_pos (by omega)
  simp only [Nat.add_sub_cancel]
  push_cast
  have p : (0 : ℝ) < (m + 3) * (m + 2) * (m + 1) := by positivity
  rw [← mul_le_mul_iff_of_pos_left (a := ((m : ℝ) + 3) * (m + 2) * (m + 1)) (b := k / (m + 3) * _) p, e, ← mul_le_mul_iff_of_pos_right c]
  have : ((m : ℝ) + 3) * (m + 2) * (m + 1) * (k / (m + 3) * (m + 3).choose k) = k * (m + 2) * (m + 1) * (m + 3).choose k := by field_simp
  rw [this]

lemma crossed_cubic' {k n : ℕ} (hk : 1 ≤ k) (h : 3 * k < n) (hc : Crossed n k) : (k / n : ℝ) ≤ (1 - k / n) ^ 3 := by
  have h1 : ((n - 1).choose (k - 1) : ℝ) ≤ (n - 3).choose k := by exact_mod_cast (crossed_iff' hk h).1 hc
  rw [star_frac hk (by omega)] at h1
  exact le_of_mul_le_mul_right (h1.trans (triple_frac h hk)) (choose_cast_pos (by omega))

lemma crossed_succ {k n : ℕ} (h : 3 * k < n) (hc : Crossed n k) : Crossed (n + 1) k := by
  rcases Nat.lt_or_ge n 3 with h3 | h3
  · obtain rfl : k = 0 := by omega
    unfold Crossed; simp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [crossed_real (by omega)] at hc
  rw [show m + 3 + 1 = m + 1 + 3 by omega, crossed_real (by omega)]
  push_cast
  have mR : (3 * k + 1 : ℝ) ≤ m + 3 := by exact_mod_cast (by omega : 3 * k + 1 ≤ m + 3)
  have kR : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have key : 2 * (k * ((m : ℝ) + 2)) ≤ 3 * ((m + 3 - k) * (m + 2 - k)) := by nlinarith
  linarith

/-- A sufficient condition for the crossing, six steps above the cubic. -/
lemma crossed_of_large {k n : ℕ} (hk : 3 ≤ k) {x : ℝ} (h3 : 3 * k ≤ x) (hx : k * x ^ 2 ≤ (x - k) ^ 3) (hn : x + 6 ≤ n) (hn' : n ≤ x + 7) : Crossed n k := by
  have kR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by
    have : (3 : ℝ) ≤ n := by linarith
    have : 3 ≤ n := by exact_mod_cast this
    omega⟩
  push_cast at hn hn'
  rw [crossed_real (by
    have : (k : ℝ) ≤ m + 1 := by linarith
    exact_mod_cast this)]
  have up : (k : ℝ) * (m + 2) * (m + 1) ≤ k * (x + 6) ^ 2 := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  have d0 : 0 ≤ x - k + 4 := by linarith
  have lo : (x - k + 4) ^ 3 ≤ ((m : ℝ) + 3 - k) * (m + 2 - k) * (m + 1 - k) := by
    have g1 := mul_le_mul (by linarith : x - k + 4 ≤ (m : ℝ) + 3 - k) (by linarith : x - k + 4 ≤ (m : ℝ) + 2 - k) d0 (by linarith)
    have g2 := mul_le_mul g1 (by linarith : x - k + 4 ≤ (m : ℝ) + 1 - k) d0 (mul_nonneg (by linarith) (by linarith))
    calc _ = (x - k + 4) * (x - k + 4) * (x - k + 4) := by ring
      _ ≤ _ := g2
  refine up.trans (le_trans ?_ lo)
  have d1 : 6 ≤ x - k := by linarith
  have a1 : (k : ℝ) * x ≤ 3 / 4 * (x - k) ^ 2 := by nlinarith
  nlinarith

/-- The two sides of the cubic. -/
lemma cubic_root : ∃ p : ℝ, 0 < p ∧ p < 1 / 3 ∧ p = (1 - p) ^ 3 ∧ (∀ x : ℝ, x ≤ (1 - x) ^ 3 → x ≤ p) ∧ ∀ x : ℝ, x ≤ p → x ≤ (1 - x) ^ 3 := by
  have hc : ContinuousOn (fun x : ℝ => (1 - x) ^ 3 - x) (Set.Icc 0 (1 / 3)) := by fun_prop
  obtain ⟨p, hp, h⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 3) hc (show (0 : ℝ) ∈ Set.Icc _ _ by norm_num)
  have h : (1 - p) ^ 3 - p = 0 := h
  have mono : ∀ a b : ℝ, a < b → (1 - b) ^ 3 - b < (1 - a) ^ 3 - a := fun a b hab => by
    have : (1 - b) ^ 3 ≤ (1 - a) ^ 3 := (Odd.pow_le_pow (by decide : Odd 3)).2 (by linarith)
    linarith
  refine ⟨p, ?_, ?_, by linarith, fun x hx => ?_, fun x hx => ?_⟩
  · rcases hp.1.eq_or_lt with h0 | h0
    · rw [← h0] at h; norm_num at h
    · exact h0
  · rcases hp.2.eq_or_lt with h0 | h0
    · rw [h0] at h; norm_num at h
    · exact h0
  · by_contra hlt; have := mono p x (not_le.1 hlt); linarith
  · rcases hx.eq_or_lt with h0 | h0
    · rw [h0]; linarith
    · have := mono x p h0; linarith

theorem part18 : Part18 where
  exStar k n hk hn := by
    let i : Fin n := ⟨0, by omega⟩
    let x : Fin n → ℝ := fun j => (if j = i then (n : ℝ) else 0) - 1
    have s : ∀ S : Finset (Fin n), ∑ j ∈ S, x j = (if i ∈ S then (n : ℝ) else 0) - #S := fun S => by
      simp only [x]; rw [sum_sub_distrib, sum_ite_eq', sum_const, nsmul_eq_mul, mul_one]
    refine ⟨x, by rw [s]; simp, ?_⟩
    rw [← card_star k i hk]
    congr 1
    refine filter_congr fun S hS => ?_
    rw [s, (mem_powersetCard.1 hS).2]
    have k1 : (0 : ℝ) < k := by exact_mod_cast hk
    have k2 : (k : ℝ) ≤ n := by exact_mod_cast hn.le
    split_ifs with h
    · simp only [h, iff_true]; linarith
    · simp only [h, iff_false]; linarith
  exTriple k n hk hn := by
    obtain ⟨J, -, hJ⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := 3) (by rw [card_univ, Fintype.card_fin]; omega)
    let x : Fin n → ℝ := fun j => 3 - n * (if j ∈ J then (1 : ℝ) else 0)
    have s : ∀ S : Finset (Fin n), ∑ j ∈ S, x j = 3 * #S - n * #(S ∩ J) := fun S => by
      simp only [x]
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul]; ring
    refine ⟨x, by rw [s, univ_inter, hJ, card_univ, Fintype.card_fin]; push_cast; linarith, ?_⟩
    rw [← card_avoid k J hJ]
    congr 1
    refine filter_congr fun S hS => ?_
    rw [s, (mem_powersetCard.1 hS).2, disjoint_comm, disjoint_iff_inter_eq_empty, ← card_eq_zero]
    have n3 : (3 * k : ℝ) < n := by exact_mod_cast hn
    constructor
    · intro h
      by_contra h0
      have : (1 : ℝ) ≤ #(S ∩ J) := by exact_mod_cast Nat.pos_of_ne_zero h0
      nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    · intro h; rw [h]; simp
  cardStar k n i hk := card_star k i hk
  cardAvoid k n J hJ := card_avoid k J hJ
  starFrac k n hk hn := star_frac hk hn
  tripleFrac k n h hk := triple_frac h hk
  crossed_iff k n hk h := crossed_iff' hk h
  crossed_cubic k n hk h hc := crossed_cubic' hk h hc
  tail := by
    refine ⟨fun k n h hc => crossed_succ h hc, ?_⟩
    obtain ⟨p, p0, p1, hp, below, above⟩ := cubic_root
    refine ⟨p, p0, by linarith, fun x _ _ => ⟨fun h => ?_, fun h => h ▸ hp⟩, ?_⟩
    · refine le_antisymm (below x h.le) (not_lt.1 fun hlt => ?_)
      have : (1 - p) ^ 3 ≤ (1 - x) ^ 3 := (Odd.pow_le_pow (by decide : Odd 3)).2 (by linarith)
      linarith
    · -- the crossing set at `k`, for `k ≥ 3`
      have mem : ∀ k : ℕ, 3 ≤ k → ⌈(k : ℝ) / p⌉₊ + 6 ∈ {n : ℕ | 3 * k < n ∧ Crossed n k} := fun k hk => by
        have kR : (3 : ℝ) ≤ k := by exact_mod_cast hk
        have h1 : 3 * (k : ℝ) ≤ k / p := by rw [le_div_iff₀ p0]; nlinarith
        have h2 := Nat.le_ceil ((k : ℝ) / p)
        have h3 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (k : ℝ) / p)).le
        constructor
        · have : 3 * (k : ℝ) < (⌈(k : ℝ) / p⌉₊ + 6 : ℕ) := by push_cast; linarith
          exact_mod_cast this
        · refine crossed_of_large hk h1 ?_ (by push_cast; linarith) (by push_cast; linarith)
          have e1 : (k : ℝ) / p - k = (k / p) * (1 - p) := by field_simp
          rw [e1, mul_pow, ← hp]
          refine le_of_eq ?_; field_simp
      have lower : ∀ k : ℕ, 3 ≤ k → 1 / p ≤ ((sInf {n : ℕ | 3 * k < n ∧ Crossed n k} : ℕ) : ℝ) / k := fun k hk => by
        obtain ⟨h1, h2⟩ := Nat.sInf_mem ⟨_, mem k hk⟩
        set N := sInf {n : ℕ | 3 * k < n ∧ Crossed n k}
        have kR : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
        have NR : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
        have := below _ (crossed_cubic' (by omega) h1 h2)
        rw [div_le_iff₀ NR] at this
        rw [div_le_div_iff₀ p0 kR]; linarith
      have upper : ∀ k : ℕ, 3 ≤ k → ((sInf {n : ℕ | 3 * k < n ∧ Crossed n k} : ℕ) : ℝ) / k ≤ 1 / p + 7 / k := fun k hk => by
        have kR : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
        have h1 : ((sInf {n : ℕ | 3 * k < n ∧ Crossed n k} : ℕ) : ℝ) ≤ (⌈(k : ℝ) / p⌉₊ + 6 : ℕ) := by exact_mod_cast Nat.sInf_le (mem k hk)
        have h3 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (k : ℝ) / p)).le
        push_cast at h1
        rw [div_le_iff₀ kR]
        have : (1 / p + 7 / k) * k = k / p + 7 := by field_simp
        linarith
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => 1 / p) (h := fun k : ℕ => 1 / p + 7 / (k : ℝ)) tendsto_const_nhds ?_ ?_ ?_
      · have := (tendsto_const_div_atTop_nhds_zero_nat (7 : ℝ)).const_add (1 / p)
        rwa [add_zero] at this
      · filter_upwards [eventually_ge_atTop 3] with k hk using lower k hk
      · filter_upwards [eventually_ge_atTop 3] with k hk using upper k hk

end KSums
