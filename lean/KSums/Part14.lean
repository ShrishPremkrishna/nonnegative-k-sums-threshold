import KSums.Part13
import KSums.Layers

/-!
# Part 14: fourth moments of linear functions on a layer, with constant 15

`N X(S)` is half the sum of the changes of `X` under all exchanges `j ↔ l` (`swap_sum`). So `N ∑ X ^ 4` is a sum of products
`(x - x') (x ^ 3 - x' ^ 3) ≤ (3/2) (x - x') ^ 2 (x ^ 2 + x' ^ 2)`.
-/

namespace KSums

open Finset Real Layer

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma layerMean_eq (a : ℕ) (f : Finset ι → ℝ) : layerMean a f = lmean univ a f := rfl

/-- The indicator of membership. -/
def mm (i : ι) (S : Finset ι) : ℝ := if i ∈ S then 1 else 0

lemma sum_mm (y : ι → ℝ) (S : Finset ι) : ∑ i ∈ S, y i = ∑ i, y i * mm i S := by simp [mm]

lemma swap_diff (y : ι → ℝ) (S : Finset ι) (j l : ι) :
    ∑ i ∈ S, y i - ∑ i ∈ sw j l S, y i = (y j - y l) * (mm j S - mm l S) := by
  rcases eq_or_ne j l with rfl | hjl
  · have : sw j j S = S := by ext x; rw [mem_sw]; simp
    rw [this]; ring
  have e : ∑ i ∈ sw j l S, y i = ∑ i, y (Equiv.swap j l i) * mm i S := by
    rw [sum_mm, ← Equiv.sum_comp (Equiv.swap j l)]
    exact sum_congr rfl fun i _ => by simp [mm, mem_sw]
  rw [sum_mm, e, ← sum_sub_distrib, ← sum_subset (subset_univ {j, l}) fun i _ hi => ?_, sum_pair hjl]
  · simp; ring
  · simp only [mem_insert, mem_singleton, not_or] at hi
    rw [Equiv.swap_apply_of_ne_of_ne hi.1 hi.2, sub_self]

/-- A linear function of total 0 is an eigenvector of the sum of all changes. -/
lemma swap_sum {y : ι → ℝ} (hy : ∑ i, y i = 0) (S : Finset ι) :
    ∑ j, ∑ l, (∑ i ∈ S, y i - ∑ i ∈ sw j l S, y i) = 2 * Fintype.card ι * ∑ i ∈ S, y i := by
  have : ∀ j, ∑ l, (∑ i ∈ S, y i - ∑ i ∈ sw j l S, y i) = Fintype.card ι * (y j * mm j S) + ∑ i ∈ S, y i - y j * ∑ l, mm l S := fun j => by
    rw [sum_mm y S, mul_sum, ← nsmul_eq_mul, ← card_univ, ← sum_const, ← sum_add_distrib, ← sum_sub_distrib]
    have h0 : ∑ l, y l * mm j S = 0 := by rw [← sum_mul, hy, zero_mul]
    rw [← sub_zero (∑ x, (y j * mm j S + y x * mm x S - y j * mm x S)), ← h0, ← sum_sub_distrib]
    exact sum_congr rfl fun l _ => by rw [← sum_mm, swap_diff]; ring
  rw [sum_congr rfl fun j _ => this j, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, hy, sum_const, ← sum_mm, card_univ, nsmul_eq_mul]
  ring

/-- Reindexing by an exchange inside a layer. -/
lemma sum_sw (a : ℕ) (j l : ι) (F : Finset ι → ℝ) :
    ∑ S ∈ powersetCard a univ, F (sw j l S) = ∑ S ∈ powersetCard a univ, F S :=
  sum_equiv (sw j l) (fun _ => (sw_mem (mem_univ j) (mem_univ l)).symm) fun _ _ => rfl

theorem part14 : Part14 := by
  refine ⟨15, by norm_num, fun ι _ _ a y h1 h2 hy => ?_⟩
  simp only [layerMean_eq]
  set N := Fintype.card ι
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 h0
    simp [lmean, Subsingleton.elim _ (∅ : Finset ι)]
  have hN : (0 : ℝ) < N := by exact_mod_cast h0
  have hu : #(univ : Finset ι) = N := rfl
  have a5 : (N : ℝ) ≤ 5 * a := by exact_mod_cast h1
  have a4 : 5 * (a : ℝ) ≤ 4 * N := by exact_mod_cast h2
  have ha : a ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  let X : Finset ι → ℝ := fun S => ∑ i ∈ S, y i
  set S2 := ∑ i, y i ^ 2
  have S0 : 0 ≤ S2 := sum_nonneg fun _ _ => sq_nonneg _
  set L := powersetCard a (univ : Finset ι)
  -- the changes at one set
  have hc : ∀ S ∈ L, ∑ j, ∑ l, (X S - X (sw j l S)) ^ 2 ≤ 16 / 5 * N * S2 := fun S hS => by
    have hcard := (mem_powersetCard.1 hS).2
    have q : ∀ i, mm i S = 0 ∨ mm i S = 1 := fun i => by unfold mm; split_ifs <;> simp
    have m : ∑ l, mm l S = a := by simp [mm, hcard]
    have m1 : ∑ l : ι, (1 : ℝ) = N := by simp [N]
    calc _ ≤ ∑ j, ∑ l, (2 * (y j ^ 2 * (mm j S - mm l S) ^ 2) + 2 * (y l ^ 2 * (mm l S - mm j S) ^ 2)) :=
          sum_le_sum fun j _ => sum_le_sum fun l _ => by
            rw [show X S - X (sw j l S) = _ from swap_diff y S j l]
            nlinarith [mul_nonneg (sq_nonneg (y j + y l)) (sq_nonneg (mm j S - mm l S))]
      _ = 4 * ∑ j, y j ^ 2 * ∑ l, (mm j S - mm l S) ^ 2 := by
          simp only [sum_add_distrib]
          rw [sum_comm (f := fun j l => 2 * (y l ^ 2 * (mm l S - mm j S) ^ 2))]
          simp only [mul_sum]; rw [← sum_add_distrib]
          exact sum_congr rfl fun j _ => by rw [← sum_add_distrib]; exact sum_congr rfl fun l _ => by ring
      _ ≤ 4 * ∑ j, y j ^ 2 * (4 / 5 * N) := by
          gcongr with j _
          have : ∑ l, (mm j S - mm l S) ^ 2 = mm j S * N + (1 - 2 * mm j S) * a := by
            rw [← m, ← m1, mul_sum, mul_sum, ← sum_add_distrib]
            exact sum_congr rfl fun l _ => by rcases q j with h | h <;> rcases q l with h' | h' <;> rw [h, h'] <;> norm_num
          rw [this]; rcases q j with h | h <;> rw [h] <;> linarith
      _ = _ := by rw [← sum_mul]; ring
  have h4 : 2 * N * ∑ S ∈ L, X S ^ 4 ≤ 3 / 2 * (16 / 5 * N * S2) * ∑ S ∈ L, X S ^ 2 := by
    calc 2 * N * ∑ S ∈ L, X S ^ 4 = ∑ S ∈ L, ∑ j, ∑ l, (X S - X (sw j l S)) * X S ^ 3 := by
          rw [mul_sum]
          refine sum_congr rfl fun S _ => ?_
          simp only [← sum_mul]
          rw [show ∑ j, ∑ l, (X S - X (sw j l S)) = 2 * N * X S from swap_sum hy S]; ring
      _ = ∑ j, ∑ l, ∑ S ∈ L, (X S - X (sw j l S)) * X S ^ 3 := by
          rw [sum_comm]; exact sum_congr rfl fun j _ => sum_comm
      _ ≤ ∑ j, ∑ l, ∑ S ∈ L, 3 / 2 * ((X S - X (sw j l S)) ^ 2 * X S ^ 2) := by
          refine sum_le_sum fun j _ => sum_le_sum fun l _ => ?_
          have r1 := sum_sw a j l fun S => (X S - X (sw j l S)) * X S ^ 3
          have r2 := sum_sw a j l fun S => 3 / 2 * ((X S - X (sw j l S)) ^ 2 * X S ^ 2)
          simp only [sw_sw] at r1 r2
          have : ∑ S ∈ L, ((X S - X (sw j l S)) * X S ^ 3 + (X (sw j l S) - X S) * X (sw j l S) ^ 3) ≤
              ∑ S ∈ L, (3 / 2 * ((X S - X (sw j l S)) ^ 2 * X S ^ 2) + 3 / 2 * ((X (sw j l S) - X S) ^ 2 * X (sw j l S) ^ 2)) :=
            sum_le_sum fun S _ => by
              nlinarith [mul_nonneg (sq_nonneg (X S - X (sw j l S))) (sq_nonneg (X S - X (sw j l S)))]
          rw [sum_add_distrib, sum_add_distrib, r1, r2] at this
          linarith
      _ = 3 / 2 * ∑ S ∈ L, (∑ j, ∑ l, (X S - X (sw j l S)) ^ 2) * X S ^ 2 := by
          simp only [← mul_sum]; congr 1
          rw [sum_congr rfl fun j _ => sum_comm, sum_comm]
          exact sum_congr rfl fun S _ => by rw [sum_mul]; exact sum_congr rfl fun j _ => by rw [sum_mul]
      _ ≤ 3 / 2 * ∑ S ∈ L, (16 / 5 * N * S2) * X S ^ 2 := by
          gcongr with S hS; exact hc S hS
      _ = _ := by rw [← mul_sum]; ring
  have cp : (0 : ℝ) < N.choose a := choose_cast_pos ha
  have v := var_lin (Ω := univ) (a := a) hy ha hN2
  rw [hu] at v
  set E2 := lmean univ a (fun S => (∑ i ∈ S, y i) ^ 2)
  have E0 : 0 ≤ E2 := lmean_nonneg fun _ _ _ => sq_nonneg _
  have s2 : S2 ≤ 25 / 4 * E2 := by
    rw [v]
    have a0 : (0 : ℝ) < a := by linarith
    have : 4 / 25 ≤ a * ((N : ℝ) - a) / (N * (N - 1)) := by
      rw [div_le_div_iff₀ (by norm_num) (mul_pos hN (by linarith))]
      nlinarith [mul_nonneg (sub_nonneg.2 a5) (sub_nonneg.2 a4)]
    nlinarith [mul_le_mul_of_nonneg_right this S0]
  have e4 : lmean univ a (fun S => (∑ i ∈ S, y i) ^ 4) ≤ 12 / 5 * S2 * E2 := by
    change (∑ S ∈ L, X S ^ 4) / N.choose a ≤ 12 / 5 * S2 * ((∑ S ∈ L, X S ^ 2) / N.choose a)
    rw [mul_div_assoc', div_le_div_iff_of_pos_right cp]
    refine le_of_mul_le_mul_left ?_ (by linarith : (0 : ℝ) < 2 * N)
    linarith
  calc _ ≤ 12 / 5 * S2 * E2 := e4
    _ ≤ 12 / 5 * (25 / 4 * E2) * E2 := by gcongr
    _ = _ := by ring

end

end KSums
