import KSums.Interface

/-!
# The star zone of a box from four inequalities between rational numbers
-/

namespace KSums

open Real

lemma root_le {B β b L U : ℝ} (hβ : B ≤ β ^ 2) (β0 : 0 ≤ β) (L' : 0 < L) (L1 : L ≤ 1) (UB : U ≤ B * L) (UB2 : B * L ≤ 1 / 4)
    (bB : b ≤ B) (b0 : 0 ≤ b) (G0 : 0 ≤ 1 - (1 + b) * L / 2) (bL : b * L ≤ 1 / 4) :
    √((1 - L) * U * (1 - U) / L) ≤ β * (1 - (1 + b) * L / 2) := by
  rw [sqrt_le_left (mul_nonneg β0 G0), div_le_iff₀ L']
  have B0 : 0 ≤ B := b0.trans bB
  have u1 : U * (1 - U) ≤ B * L * (1 - b * L) := by
    rcases le_total U (b * L) with c | c
    · have : U * (1 - U) ≤ b * L * (1 - b * L) := by
        have : 0 ≤ (b * L - U) * (1 - U - b * L) := mul_nonneg (by linarith) (by linarith)
        linarith
      exact this.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right bB L'.le) (by linarith))
    · exact mul_le_mul UB (by linarith) (by linarith) (mul_nonneg B0 L'.le)
  have l1 : 0 ≤ 1 - L := by linarith
  have l2 : (1 - L) * (1 - b * L) ≤ (1 - (1 + b) * L / 2) ^ 2 := by
    have e : (1 - (1 + b) * L / 2) ^ 2 - (1 - L) * (1 - b * L) = ((1 - b) * L / 2) ^ 2 := by ring
    linarith [sq_nonneg ((1 - b) * L / 2)]
  have l3 : 0 ≤ (1 - L) * (1 - b * L) := mul_nonneg l1 (by linarith)
  calc (1 - L) * U * (1 - U) = (1 - L) * (U * (1 - U)) := by ring
    _ ≤ (1 - L) * (B * L * (1 - b * L)) := mul_le_mul_of_nonneg_left u1 l1
    _ = B * ((1 - L) * (1 - b * L)) * L := by ring
    _ ≤ β ^ 2 * (1 - (1 + b) * L / 2) ^ 2 * L := mul_le_mul_of_nonneg_right (mul_le_mul hβ l2 l3 (sq_nonneg _)) L'.le
    _ = _ := by ring

lemma cube_le {B b L : ℝ} (b0 : 0 ≤ b) (bB : b ≤ B) (B2 : B ≤ 1 / 2) (L2 : L ≤ 1 / 2) :
    b * (1 + b) * (1 - (1 + b) * L / 2) ≤ B * (1 + B) * (1 - (1 + B) * L / 2) := by
  have B0 : 0 ≤ B := b0.trans bB
  have e : B * (1 + B) * (1 - (1 + B) * L / 2) - b * (1 + b) * (1 - (1 + b) * L / 2) =
      (B - b) * (1 + B + b - L / 2 * (1 + 2 * (B + b) + (B * B + B * b + b * b))) := by ring
  have s1 : B * B ≤ 1 / 2 * (1 / 2) := mul_le_mul B2 B2 B0 (by norm_num)
  have s2 : B * b ≤ 1 / 2 * (1 / 2) := mul_le_mul B2 (bB.trans B2) b0 (by norm_num)
  have s3 : b * b ≤ 1 / 2 * (1 / 2) := mul_le_mul (bB.trans B2) (bB.trans B2) b0 (by norm_num)
  have m : L / 2 * (1 + 2 * (B + b) + (B * B + B * b + b * b)) ≤ 1 / 4 * (15 / 4) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
  have := mul_nonneg (sub_nonneg.2 bB) (by linarith : 0 ≤ 1 + B + b - L / 2 * (1 + 2 * (B + b) + (B * B + B * b + b * b)))
  linarith

set_option maxHeartbeats 1000000 in
/-- For biases up to `p₂` with `p₂ / (1 - p₂) < B ≤ β ^ 2`: the bound is linear in `L`, so it is enough to check it at `0` and at `L₁`. -/
theorem starOK_of {p₂ B β L₁ h : ℝ} (h2 : p₂ ≤ 1 / 3) (hB : p₂ < B * (1 - p₂)) (B2 : B ≤ 1 / 2) (β0 : 0 ≤ β) (hβ : B ≤ β ^ 2) (L2 : L₁ ≤ 1 / 2)
    (e0 : B * (1 + B) / 2 * β < h) (e1 : (1 + B * (1 - B) / 2) * (B * L₁) + B * (1 + B) / 2 * β * (1 - (1 + B) * L₁ / 2) < h) :
    ∀ δ > 0, ∃ η > 0, ∀ p, 1 / 4 ≤ p → p ≤ p₂ → StarOK p h L₁ δ η := by
  intro δ δ0
  set F0 := B * (1 + B) / 2 * β with hF0
  set F1 := (1 + B * (1 - B) / 2) * (B * L₁) + B * (1 + B) / 2 * β * (1 - (1 + B) * L₁ / 2) with hF1
  have q2 : 0 < 1 - p₂ := by linarith
  have b2 : p₂ / (1 - p₂) < B := by rwa [div_lt_iff₀ q2]
  obtain ⟨γ, γ0, g0, g1⟩ : ∃ γ > 0, F0 + γ ≤ h ∧ F1 + γ ≤ h := ⟨min (h - F0) (h - F1), lt_min (by linarith) (by linarith),
    by linarith [min_le_left (h - F0) (h - F1)], by linarith [min_le_right (h - F0) (h - F1)]⟩
  have r0 : 0 < B - p₂ / (1 - p₂) := by linarith
  refine ⟨min (δ * (B - p₂ / (1 - p₂)) / 2) (γ / 8), lt_min (by positivity) (by positivity), fun p p1 pp => ?_⟩
  generalize hη : min (δ * (B - p₂ / (1 - p₂)) / 2) (γ / 8) = η
  have η1 : η ≤ δ * (B - p₂ / (1 - p₂)) / 2 := hη ▸ min_le_left _ _
  have η2 : η ≤ γ / 8 := hη ▸ min_le_right _ _
  have η0 : 0 < η := hη ▸ lt_min (by positivity) (by positivity)
  intro L U hL hL1 U0 U1 hU
  have L' : 0 < L := by linarith
  have q : 0 < 1 - p := by linarith
  have hb : bb p = p / (1 - p) := rfl
  have b0 : 0 < bb p := by rw [hb]; exact div_pos (by linarith) q
  have bq : bb p * (1 - p) = p := by rw [hb]; field_simp
  have b3 : bb p ≤ p₂ / (1 - p₂) := by rw [hb, div_le_div_iff₀ q q2]; nlinarith
  have hU : U ≤ bb p * L + 2 * η := by
    have t : tgt p ≤ p := min_le_left _ _
    refine le_of_mul_le_mul_right ?_ q
    have : (bb p * L + 2 * η) * (1 - p) = p * L + 2 * η * (1 - p) := by rw [add_mul, mul_right_comm, bq]
    rw [this]; nlinarith
  unfold cC cD
  generalize p₂ / (1 - p₂) = b' at *
  generalize bb p = b at *
  have bB : b ≤ B := by linarith
  have ηδ : 2 * η ≤ (B - b) * L := by
    have : (B - b') * δ ≤ (B - b) * L := mul_le_mul (by linarith) hL δ0.le (by linarith)
    linarith
  have bL : b * L ≤ 1 / 2 * (1 / 2) := mul_le_mul (by linarith) (by linarith) L'.le (by norm_num)
  have UB : U ≤ B * L := by linarith
  have UB2 : B * L ≤ 1 / 4 := by have := mul_le_mul B2 (hL1.trans L2) L'.le (by norm_num : (0 : ℝ) ≤ 1 / 2); linarith
  have G0 : 0 ≤ 1 - (1 + b) * L / 2 := by linarith
  -- the square root
  have R : √((1 - L) * U * (1 - U) / L) ≤ β * (1 - (1 + b) * L / 2) := by
    exact root_le hβ β0 L' (by linarith) UB UB2 bB b0.le G0 (by linarith)
  have c1 : (1 + b * (1 - b) / 2) * U ≤ (1 + B * (1 - B) / 2) * (B * L) + 4 * η := by
    have a1 : 1 + b * (1 - b) / 2 ≤ 1 + B * (1 - B) / 2 := by nlinarith
    have a2 : 1 + B * (1 - B) / 2 ≤ 2 := by nlinarith
    calc _ ≤ (1 + B * (1 - B) / 2) * (B * L) := mul_le_mul a1 UB U0 (by nlinarith)
      _ ≤ _ := by linarith
  have c2 : b * (1 + b) / 2 * √((1 - L) * U * (1 - U) / L) ≤ B * (1 + B) / 2 * β * (1 - (1 + B) * L / 2) := by
    refine (mul_le_mul_of_nonneg_left R (by positivity)).trans ?_
    have k := cube_le (L := L) b0.le bB B2 (hL1.trans L2)
    have := mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ β / 2)
    linarith
  -- linear in L
  have lin : (1 + B * (1 - B) / 2) * (B * L) + B * (1 + B) / 2 * β * (1 - (1 + B) * L / 2) ≤ max F0 F1 := by
    have f : ∀ x, (1 + B * (1 - B) / 2) * (B * x) + B * (1 + B) / 2 * β * (1 - (1 + B) * x / 2) =
        F0 + x * ((1 + B * (1 - B) / 2) * B - B * (1 + B) / 2 * β * ((1 + B) / 2)) := fun x => by rw [hF0]; ring
    have hF1' := hF1.trans (f L₁)
    rw [f L]
    generalize (1 + B * (1 - B) / 2) * B - B * (1 + B) / 2 * β * ((1 + B) / 2) = s at *
    rcases le_total 0 s with c | c
    · exact le_max_of_le_right (by rw [hF1']; gcongr)
    · exact le_max_of_le_left (by nlinarith)
  have : max F0 F1 ≤ h - γ := max_le (by linarith) (by linarith)
  linarith

end KSums
