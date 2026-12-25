import KSums.SineData
import KSums.SineDataU

/-!
# The two sine tables: lengths 1920 (grid 128) and 3840 (grid 256)
-/

namespace KSums

open Real

lemma sin_consts' {x : ℝ} {c₁ s₀ : ℕ} (x0 : 0 ≤ x) (x1 : x ≤ 0.0032725) (h1 : |(1 - (c₁ : ℝ) / DD) - (1 - x ^ 2 / 2 + x ^ 4 / 24)| ≤ 1 / 10 ^ 14)
    (h2 : |(s₀ : ℝ) / DD - (x - x ^ 3 / 6)| ≤ 1 / 10 ^ 14) : |(1 - (c₁ : ℝ) / DD) - cos x| ≤ 5 / 10 ^ 12 ∧ |(s₀ : ℝ) / DD - sin x| ≤ 5 / 10 ^ 12 := by
  have x4 : x ^ 4 ≤ 0.0032725 ^ 4 := by gcongr
  have x5 : x ^ 5 ≤ 0.0032725 ^ 5 := by gcongr
  have l1 := cos_lower x
  have l2 := cos_upper x
  have l3 := sin_lower x0
  have l4 := sin_upper x0
  rw [abs_le] at h1 h2
  norm_num at x4 x5
  constructor <;> rw [abs_le] <;> constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The error of the sine table of length 1920, in the form that `BD.ok_of` asks for. -/
lemma sinT_err {et : ℕ} (h : 1920 * (2 * 3 + 4 * (5 * DD / 10 ^ 12 + 1)) ≤ et) {D : ℝ} (hD : IsD D) (m : ℕ) :
    |sv sinT DD (m % 1920) - sin (2 * π * m / (1920 : ℕ))| * D ≤ et := by
  have a := pi_gt_d20
  have b := pi_lt_d20
  have x1 : 2 * 3.14159265358979323846 / 1920 ≤ 2 * π / 1920 := by gcongr
  have x2 : 2 * π / 1920 ≤ 2 * 3.14159265358979323847 / 1920 := by gcongr
  have c := sin_consts' (x := 2 * π / 1920) (c₁ := 6173431532707) (s₀ := 3772920066910281) (by positivity) (x2.trans (by norm_num)) (by
      generalize 2 * π / 1920 = x at *
      have y1 := pow_le_pow_left₀ (by norm_num) x1 2
      have y2 := pow_le_pow_left₀ ((by norm_num : (0 : ℝ) ≤ 2 * 3.14159265358979323846 / 1920).trans x1) x2 2
      have y3 := pow_le_pow_left₀ (by norm_num) x1 4
      have y4 := pow_le_pow_left₀ ((by norm_num : (0 : ℝ) ≤ 2 * 3.14159265358979323846 / 1920).trans x1) x2 4
      norm_num [DD] at *
      rw [abs_le]; constructor <;> linarith) (by
      generalize 2 * π / 1920 = x at *
      have y1 := pow_le_pow_left₀ (by norm_num) x1 3
      have y2 := pow_le_pow_left₀ ((by norm_num : (0 : ℝ) ≤ 2 * 3.14159265358979323846 / 1920).trans x1) x2 3
      norm_num [DD] at *
      rw [abs_le]; constructor <;> linarith)
  have k := sinOK_le sinT_ok (by norm_num [DD]) (by norm_num) (d := 5 / 10 ^ 12) (by exact_mod_cast c.1) (by exact_mod_cast c.2) (by norm_num [DD]) m
  have k := mul_le_mul_of_nonneg_right k hD.pos.le
  push_cast at k ⊢
  refine k.trans ?_
  have h' : ((1920 * (2 * 3 + 4 * (5 * DD / 10 ^ 12 + 1)) : ℕ) : ℝ) ≤ et := by exact_mod_cast h
  refine le_trans ?_ h'
  rw [hD.eq]; norm_num [DD]

/-- The error of the sine table of length 3840, in the form that `BD.ok_of` asks for. -/
lemma sinU_err {et : ℕ} (h : 3840 * (2 * 3 + 4 * (5 * DD / 10 ^ 12 + 1)) ≤ et) {D : ℝ} (hD : IsD D) (m : ℕ) :
    |sv sinU DD (m % 3840) - sin (2 * π * m / (3840 : ℕ))| * D ≤ et := by
  have a := pi_gt_d20
  have b := pi_lt_d20
  have x1 : 2 * 3.14159265358979323846 / 3840 ≤ 2 * π / 3840 := by gcongr
  have x2 : 2 * π / 3840 ≤ 2 * 3.14159265358979323847 / 3840 := by gcongr
  have c := sin_consts' (x := 2 * π / 3840) (c₁ := 1543358916186) (s₀ := 1886462558769135) (by positivity) (x2.trans (by norm_num)) (by
      generalize 2 * π / 3840 = x at *
      have y1 := pow_le_pow_left₀ (by norm_num) x1 2
      have y2 := pow_le_pow_left₀ ((by norm_num : (0 : ℝ) ≤ 2 * 3.14159265358979323846 / 3840).trans x1) x2 2
      have y3 := pow_le_pow_left₀ (by norm_num) x1 4
      have y4 := pow_le_pow_left₀ ((by norm_num : (0 : ℝ) ≤ 2 * 3.14159265358979323846 / 3840).trans x1) x2 4
      norm_num [DD] at *
      rw [abs_le]; constructor <;> linarith) (by
      generalize 2 * π / 3840 = x at *
      have y1 := pow_le_pow_left₀ (by norm_num) x1 3
      have y2 := pow_le_pow_left₀ ((by norm_num : (0 : ℝ) ≤ 2 * 3.14159265358979323846 / 3840).trans x1) x2 3
      norm_num [DD] at *
      rw [abs_le]; constructor <;> linarith)
  have k := sinOK_le sinU_ok (by norm_num [DD]) (by norm_num) (d := 5 / 10 ^ 12) (by exact_mod_cast c.1) (by exact_mod_cast c.2) (by norm_num [DD]) m
  have k := mul_le_mul_of_nonneg_right k hD.pos.le
  push_cast at k ⊢
  refine k.trans ?_
  have h' : ((3840 * (2 * 3 + 4 * (5 * DD / 10 ^ 12 + 1)) : ℕ) : ℝ) ≤ et := by exact_mod_cast h
  refine le_trans ?_ h'
  rw [hD.eq]; norm_num [DD]

/-- The table of `d` is one of the two. -/
def BD.table (d : BD) : Prop := (d.M = 1920 ∧ d.T = sinT ∨ d.M = 3840 ∧ d.T = sinU) ∧ Nat.ble (d.M * (2 * 3 + 4 * (5 * DD / 10 ^ 12 + 1))) d.et = true

lemma BD.table.err {d : BD} (h : d.table) {D : ℝ} (hD : IsD D) (m : ℕ) : |sv d.T DD (m % d.M) - sin (2 * π * m / d.M)| * D ≤ d.et := by
  obtain ⟨⟨a, b⟩ | ⟨a, b⟩, c⟩ := h
  · have c := Nat.le_of_ble_eq_true c
    rw [a] at c ⊢; rw [b]; exact sinT_err c hD m
  · have c := Nat.le_of_ble_eq_true c
    rw [a] at c ⊢; rw [b]; exact sinU_err c hD m

end KSums
