import KSums.Near
import KSums.Part12

/-!
# Part 16: near a star the family is a full star

On the points other than `i`: `u` is the density of the `(k - 1)`-sets that lose together with `i`, `v` that of the winning `k`-sets. The
count gives `v ≤ u k / (n - k)`. The complement of a losing `k`-set has positive total, so at least a fifth of its `k`-subsets win.
-/

namespace KSums

open Finset Real

/-- `HalfSlice` on a subset of the ground set. -/
lemma half_on {m n k : ℕ} (h : ∀ x : Fin m → ℝ, 0 ≤ ∑ i, x i → 1 / 5 ≤ dens k (fun S => 0 ≤ ∑ i ∈ S, x i)) {Ω : Finset (Fin n)} (hΩ : #Ω = m)
    (x : Fin n → ℝ) (hx : 0 ≤ ∑ i ∈ Ω, x i) : 1 / 5 ≤ lmean Ω k (chi fun S => 0 ≤ ∑ i ∈ S, x i) := by
  classical
  let e : Fin m ↪ Fin n := (Ω.orderEmbOfFin hΩ).toEmbedding
  have he : univ.map e = Ω := map_orderEmbOfFin_univ Ω hΩ
  have := h (fun j => x (e j)) (by rw [← he, sum_map] at hx; exact hx)
  rw [dens_eq] at this
  rw [← he, lmean_map]
  refine this.trans (le_of_eq (lmean_congr fun S _ _ => ?_))
  simp only [chi, sum_map]

theorem part16 : Part16 := by
  classical
  intro ⟨C, hC, small⟩ P hP ⟨K₀, half⟩
  set u₀ : ℝ := (0.02 / (3 * (1 + C))) ^ 2 with hu₀
  have u₀0 : 0 < u₀ := by positivity
  refine ⟨u₀ / 8, by positivity, max K₀ 3, fun k hk n hn4 hnP x i hx hcount hd => ?_⟩
  have k3 : 3 ≤ k := (le_max_right _ _).trans hk
  have n3 : 3 * k < n := by
    have : (3 * k : ℝ) < n := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact_mod_cast this
  obtain ⟨κ, rfl⟩ : ∃ κ, k = κ + 1 := ⟨k - 1, by omega⟩
  set Ω : Finset (Fin n) := univ.erase i with hΩ
  have cΩ : #Ω = n - 1 := by rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  have iΩ : i ∉ Ω := notMem_erase i _
  have eΩ : (univ : Finset (Fin n)) = insert i Ω := (insert_erase (mem_univ i)).symm
  let win : Finset (Fin n) → Prop := fun S => 0 ≤ ∑ j ∈ S, x j
  let U : Finset (Fin n) → Prop := fun A => ¬win (insert i A)
  set u := lmean Ω κ (chi U) with hu
  set v := lmean Ω (κ + 1) (chi win) with hv
  have a1 : κ ≤ #Ω := by omega
  have a2 : κ + 1 ≤ #Ω := by omega
  have u0 : 0 ≤ u := lmean_nonneg fun S _ _ => chi_nonneg _ _
  have v0 : 0 ≤ v := lmean_nonneg fun S _ _ => chi_nonneg _ _
  have u1 : u ≤ 1 := by rw [← lmean_const a1 1]; exact lmean_mono fun S _ _ => chi_le_one _ _
  have cp : (0 : ℝ) < (n - 1).choose κ := choose_cast_pos (by omega)
  have nR : (3 * (κ + 1) + 1 : ℝ) ≤ n := by exact_mod_cast (by omega : 3 * (κ + 1) + 1 ≤ n)
  have kR : (2 : ℝ) ≤ κ := by exact_mod_cast (by omega : 2 ≤ κ)
  -- the count
  have hv1 : v * (n - (κ + 1)) ≤ u * (κ + 1) := by
    have w : (#(wins (κ + 1) x) : ℝ) = v * (n - 1).choose (κ + 1) + (1 - u) * (n - 1).choose κ := by
      rw [card_wins, eΩ, sum_layer_insert iΩ, sum_eq_lmean a2, sum_eq_lmean a1, cΩ]
      congr 2
      have : lmean Ω κ (fun A => chi win (insert i A)) = lmean Ω κ (fun A => 1 + (-1) * chi U A) :=
        lmean_congr fun A _ _ => by
          by_cases h : win (insert i A) <;> simp [chi, U, h]
      rw [show lmean Ω κ (fun A => chi (fun S => 0 ≤ ∑ i ∈ S, x i) (insert i A)) = _ from this, lmean_add, lmean_const a1, lmean_mul]; ring
    have h1 : (#(wins (κ + 1) x) : ℝ) ≤ (n - 1).choose κ := by exact_mod_cast hcount
    have h2 : v * (n - 1).choose (κ + 1) ≤ u * (n - 1).choose κ := by rw [w] at h1; linarith
    have h3 : ((n - 1).choose (κ + 1) : ℝ) * (κ + 1) = (n - 1).choose κ * (n - (κ + 1)) := by
      have := Nat.choose_succ_right_eq (n - 1) κ
      have : (((n - 1).choose (κ + 1) * (κ + 1) : ℕ) : ℝ) = ((n - 1).choose κ * (n - 1 - κ) : ℕ) := by exact_mod_cast this
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at this
      push_cast at this; linarith
    refine le_of_mul_le_mul_right ?_ cp
    calc _ = v * (n - 1).choose (κ + 1) * (κ + 1) := by rw [mul_assoc v _ ((κ : ℝ) + 1), h3]; ring
      _ ≤ u * (n - 1).choose κ * (κ + 1) := by gcongr
      _ = _ := by ring
  have hv2 : v ≤ u / 2 := by
    have : v * (2 * (κ + 1)) ≤ u * (κ + 1) := (mul_le_mul_of_nonneg_left (by linarith) v0).trans hv1
    have p : (0 : ℝ) < κ + 1 := by positivity
    have : 2 * v ≤ u := le_of_mul_le_mul_right (by linarith) p
    linarith
  -- the losing sets are few
  have hsmall : u < u₀ := by
    have e : dens (κ + 1) (fun S => ¬0 ≤ ∑ j ∈ S, x j ∧ i ∈ S) * n.choose (κ + 1) = u * (n - 1).choose κ := by
      have h1 : (κ + 1) ≤ #(univ : Finset (Fin n)) := by simp; omega
      have := sum_eq_lmean h1 (chi fun S => ¬0 ≤ ∑ j ∈ S, x j ∧ i ∈ S)
      rw [card_univ, Fintype.card_fin] at this
      rw [dens_eq]
      refine Eq.trans ?_ (this.symm.trans ?_)
      · congr 2; funext S; simp only [chi]; congr!
      · rw [eΩ, sum_layer_insert iΩ, sum_eq_zero fun S hS => ?_, zero_add, ← cΩ, hu, ← sum_eq_lmean a1]
        · exact sum_congr rfl fun A _ => by simp [chi, U, win]
        · have : i ∉ S := fun h => iΩ ((mem_powersetCard.1 hS).1 h)
          simp [chi, this]
    have c : (n.choose (κ + 1) : ℝ) * (κ + 1) = n * (n - 1).choose κ := by
      have := Nat.add_one_mul_choose_eq (n - 1) κ
      rw [Nat.sub_add_cancel (by omega)] at this; exact_mod_cast this.symm
    have n4R : (n : ℝ) ≤ 4 * (κ + 1) := by exact_mod_cast hn4.le
    have c2 : (n.choose (κ + 1) : ℝ) ≤ 4 * (n - 1).choose κ := by
      refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < κ + 1)
      rw [c]; nlinarith
    have : u * (n - 1).choose κ ≤ (u₀ / 2) * (n - 1).choose κ := by
      rw [← e]
      calc _ ≤ u₀ / 8 * n.choose (κ + 1) := by gcongr
        _ ≤ u₀ / 8 * (4 * (n - 1).choose κ) := by gcongr
        _ = _ := by ring
    have := le_of_mul_le_mul_right this cp
    linarith
  -- the lower bound
  have lower : 1 / 5 * u ≤ lmean Ω κ (fun S => chi U S * lmean (Ω \ S) (κ + 1) (chi win)) := by
    rw [hu, ← lmean_mul]
    refine lmean_mono fun A hA hcA => ?_
    by_cases hU : U A
    · have hc : #(Ω \ A) = n - (κ + 1) := by rw [card_sdiff_of_subset hA, cΩ, hcA]; omega
      have hs : 0 ≤ ∑ j ∈ Ω \ A, x j := by
        have h1 := sum_sdiff hA (f := x)
        have h2 := add_sum_erase univ x (mem_univ i)
        have h3 : ∑ j ∈ insert i A, x j < 0 := not_le.1 hU
        rw [sum_insert fun h => iΩ (hA h)] at h3
        linarith
      have e : ((κ + 1 : ℕ) : ℝ) / ((n - (κ + 1) + (κ + 1) : ℕ) : ℝ) = (κ + 1 : ℕ) / n := by rw [Nat.sub_add_cancel (by omega)]
      have n0 : (0 : ℝ) < n := by linarith
      have := half_on (half (κ + 1) ((le_max_left _ _).trans hk) (n - (κ + 1)) (by
        rw [e, div_le_div_iff₀ (by norm_num) n0]; exact_mod_cast (by omega : 1 * n ≤ (κ + 1) * 4)) (by rw [e, div_lt_iff₀ n0]; exact hnP)) hc x hs
      simp only [chi, hU, ite_true] at this ⊢
      linarith
    · simp [chi, hU]
  have upper := small_on small Ω κ (κ + 1) U win (by omega) (by omega) (by omega) (by omega) (by omega)
  -- the last term
  have θ : sing2 #Ω κ (κ + 1) * √(u * v) ≤ (1 / 5 - 0.02) * u := by
    have s : sing2 #Ω κ (κ + 1) ≤ 1 / 4 := by
      rw [cΩ, sing2, sqrt_le_left (by norm_num), Nat.cast_sub (by omega)]
      push_cast
      have p1 : 2 * (κ : ℝ) ≤ n - 1 - κ := by linarith
      have p2 : 2 * ((κ : ℝ) - 1) ≤ n - 1 - κ - 1 := by linarith
      have p3 : 2 * ((κ : ℝ) + 1) ≤ n - 1 - (κ + 1) := by linarith
      have p4 : 2 * (κ : ℝ) ≤ n - 1 - (κ + 1) - 1 := by linarith
      have q1 := mul_le_mul p1 p2 (by linarith) (by linarith)
      have q2 := mul_le_mul p3 p4 (by linarith) (by linarith)
      have q := mul_le_mul q1 q2 (by positivity) ((mul_nonneg (by linarith) (by linarith)).trans q1)
      rw [div_le_iff₀ (mul_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith)))]
      linarith
    have r : √(u * v) ≤ 0.7072 * u := sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    calc _ ≤ 1 / 4 * (0.7072 * u) := mul_le_mul s r (sqrt_nonneg _) (by norm_num)
      _ ≤ _ := by linarith
  have z : u = 0 := small_gap hC (by norm_num) u0 u1 v0 (by linarith) (lower.trans upper) θ hsmall
  -- the end
  intro S hS
  obtain ⟨hS1, hS2⟩ := mem_filter.1 hS
  refine mem_filter.2 ⟨hS1, ?_⟩
  have : S.erase i ∈ powersetCard κ Ω := mem_powersetCard.2 ⟨erase_subset_erase _ (subset_univ S), by
    rw [card_erase_of_mem hS2, (mem_powersetCard.1 hS1).2]; rfl⟩
  have := chi_zero z this
  simp only [U, win, not_not, insert_erase hS2] at this
  exact this

end KSums
