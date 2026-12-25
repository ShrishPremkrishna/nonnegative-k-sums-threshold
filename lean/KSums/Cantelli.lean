import KSums.TableSound

/-!
# Cantelli's bound
-/

namespace KSums

open Real

lemma ex_sq (p c : ℝ) (l : List ℝ) (z : ℝ) : ex p (fun y => (y - c) ^ 2) l z = (z - c) ^ 2 + p * (1 - p) * sq2 l := by
  induction l generalizing z with
  | nil => simp [ex, sq2]
  | cons w l ih => simp only [ex, smul_eq_mul]; rw [ih, ih, sq2_cons]; ring

theorem cantelli {p z : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hz : 0 < z) (l : List ℝ) : z ^ 2 / (z ^ 2 + p * (1 - p) * sq2 l) ≤ pr p l z := by
  have q0 : 0 ≤ 1 - p := by linarith
  set V := p * (1 - p) * sq2 l with hV
  have V0 : 0 ≤ V := mul_nonneg (mul_nonneg h0 q0) (sq2_nonneg l)
  have z2 : 0 < z ^ 2 + V := by positivity
  set c := (z ^ 2 + V) / z with hc
  have c0 : 0 < c := by positivity
  have pt : ∀ y : ℝ, 1 + -(1 / c ^ 2) * (y - c) ^ 2 ≤ (if 0 ≤ y then (1 : ℝ) else 0) := fun y => by
    split_ifs with h
    · have : 0 ≤ 1 / c ^ 2 * (y - c) ^ 2 := by positivity
      linarith
    · have : c ^ 2 ≤ (y - c) ^ 2 := by nlinarith [not_le.1 h]
      have : 1 ≤ 1 / c ^ 2 * (y - c) ^ 2 := by rw [one_div, inv_mul_eq_div, one_le_div (by positivity)]; exact this
      linarith
  have m := ex_mono h0 h1 pt l z
  rw [ex_add, ex_const, ex_mul, ex_sq] at m
  refine le_trans (le_of_eq ?_) m
  have e : z - c = -(V / z) := by rw [hc]; field_simp; ring
  rw [← hV, e, hc]; field_simp; ring

lemma var_bounds {p₁ p₂ : ℕ} {p S : ℝ} (hb : Bias p₁ p₂ p S) (half : 2 * p₂ ≤ SS) :
    ((p₁ * (SS - p₁) : ℕ) : ℝ) ≤ p * (1 - p) * (S * S) ∧ p * (1 - p) * (S * S) ≤ ((p₂ * (SS - p₂) : ℕ) : ℝ) := by
  obtain ⟨S0, -, eS, lo, hi, one⟩ := hb
  have p12 : p₁ ≤ p₂ := by exact_mod_cast lo.trans hi
  have half' : (2 * p₂ : ℝ) ≤ S := by rw [eS]; exact_mod_cast half
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub one, Nat.cast_sub (p12.trans one), ← eS]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.2 lo) (by linarith : 0 ≤ S - p * S - p₁)]
  · nlinarith [mul_nonneg (sub_nonneg.2 hi) (by linarith : 0 ≤ S - p * S - p₂)]

/-- Cantelli's bound for one entry `v` in column `i`. -/
def cantOK (g : Grid) (p₂ i v : ℕ) : Bool :=
  Nat.blt g.I₀ i && frc (Nat.mul (Nat.sub i g.I₀) (Nat.sub i g.I₀)) fun a =>
    Nat.ble (Nat.mul v (Nat.mul a (Nat.mul SS SS) + Nat.mul (Nat.mul p₂ (Nat.sub SS p₂)) (Nat.mul g.G g.G))) (Nat.mul 65536 (Nat.mul a (Nat.mul SS SS)))

lemma cantOK_le {p₁ p₂ : ℕ} {p S : ℝ} (hb : Bias p₁ p₂ p S) (half : 2 * p₂ ≤ SS) (h0 : 0 ≤ p) (h1 : p ≤ 1) {g : Grid} (hG : 0 < g.G) {i v : ℕ}
    (h : cantOK g p₂ i v = true) {l : List ℝ} (hl : sq2 l = 1) : (v : ℝ) / 65536 ≤ pr p l (((i : ℝ) - g.I₀) / g.G) := by
  have vb := (var_bounds hb half).2
  have S0 := hb.S0
  have eS := hb.eS
  unfold cantOK at h
  simp only [frc_eq, Bool.and_eq_true, ble_iff] at h
  obtain ⟨a1, a2⟩ := h
  have a1 : g.I₀ < i := Nat.le_of_ble_eq_true a1
  have G0 : (0 : ℝ) < g.G := by exact_mod_cast hG
  have d0 : (0 : ℝ) < (i : ℝ) - g.I₀ := sub_pos.2 (by exact_mod_cast a1)
  have k : (v : ℝ) * (((i : ℝ) - g.I₀) * (i - g.I₀) * (S * S) + ((p₂ * (SS - p₂) : ℕ) : ℝ) * (g.G * g.G)) ≤
      65536 * (((i : ℝ) - g.I₀) * (i - g.I₀) * (S * S)) := by
    have : ((v * ((i - g.I₀) * (i - g.I₀) * (SS * SS) + p₂ * (SS - p₂) * (g.G * g.G)) : ℕ) : ℝ) ≤
        ((65536 * ((i - g.I₀) * (i - g.I₀) * (SS * SS)) : ℕ) : ℝ) := by exact_mod_cast a2
    rw [eS, ← Nat.cast_sub a1.le]
    generalize p₂ * (SS - p₂) = X at this ⊢
    generalize SS = N at this ⊢
    exact_mod_cast this
  refine le_trans ?_ (cantelli h0 h1 (by positivity) l)
  rw [hl, mul_one]
  set d := (i : ℝ) - g.I₀
  have q0 : 0 ≤ 1 - p := by linarith
  have v0 : 0 ≤ p * (1 - p) := mul_nonneg h0 q0
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  have w : (v : ℝ) * (d * d * (S * S) + p * (1 - p) * (S * S) * (g.G * g.G)) ≤ 65536 * (d * d * (S * S)) := by
    refine le_trans ?_ k; gcongr
  have P : (0 : ℝ) < S * S * (g.G * g.G) := by positivity
  refine le_of_mul_le_mul_right ?_ P
  have e1 : (v : ℝ) * ((d / g.G) ^ 2 + p * (1 - p)) * (S * S * (g.G * g.G))
      = v * (d * d * (S * S) + p * (1 - p) * (S * S) * (g.G * g.G)) := by field_simp
  have e2 : (d / g.G) ^ 2 * 65536 * (S * S * (g.G * g.G)) = 65536 * (d * d * (S * S)) := by field_simp
  rw [e1, e2]; exact w

end KSums
