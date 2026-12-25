import KSums.Zone

/-!
# The star zone of a box above the crossing

For `p ≥ p₁` with `p₁ ≥ (1 - p₁) ^ 3` the target is `(1 - p) ^ 3`, so `U ≤ b L - (b - (1 - p) ^ 2)` up to a small error: below `A L` for `L ≤ L₁`, with `A < b`.
-/

namespace KSums

open Real

set_option maxHeartbeats 1000000 in
/-- `B` bounds `b = p / (1 - p)` from above, `b₁ = p₁ / (1 - p₁)`; `A L` bounds `U`, `β ^ 2 ≥ A`. The bound is linear in `L`: checked at `0` and `L₁`. -/
theorem starOK_above {p₁ p₂ b₁ A B β L₁ h : ℝ} (h1 : 1 / 4 ≤ p₁) (h2 : p₂ ≤ 1 / 3) (hB : p₂ ≤ B * (1 - p₂)) (B2 : B ≤ 1 / 2)
    (hb : b₁ * (1 - p₁) = p₁) (hA : b₁ * L₁ - (b₁ - (1 - p₁) ^ 2) < A * L₁) (cr : (1 - p₁) ^ 2 ≤ b₁) (A0 : 0 ≤ A) (A2 : A ≤ 1 / 2)
    (β0 : 0 ≤ β) (hβ : A ≤ β ^ 2) (L0 : 0 < L₁) (L2 : L₁ ≤ 1 / 2)
    (e0 : B * (1 + B) / 2 * β < h) (e1 : (1 + B * (1 - B) / 2) * (A * L₁) + B * (1 + B) / 2 * β * (1 - (1 + A) * L₁ / 2) < h) :
    ∀ δ > 0, ∃ η > 0, ∀ p, p₁ ≤ p → p ≤ p₂ → StarOK p h L₁ δ η := by
  intro δ δ0
  -- the room in `hA`, per unit of `L`
  set g := A * L₁ - (b₁ * L₁ - (b₁ - (1 - p₁) ^ 2)) with hg
  have g0 : 0 < g := by linarith
  refine ⟨g * δ / 2, by positivity, fun p a1 a2 => ?_⟩
  intro L U hL hL1 U0 U1 hU
  have L' : 0 < L := by linarith
  have q : 0 < 1 - p := by linarith
  have q1 : 0 < 1 - p₁ := by linarith
  have hbp : bb p = p / (1 - p) := rfl
  have b0 : 0 < bb p := by rw [hbp]; exact div_pos (by linarith) q
  have bq : bb p * (1 - p) = p := by rw [hbp]; field_simp
  have bB : bb p ≤ B := by rw [hbp, div_le_iff₀ q]; nlinarith
  have bb1 : b₁ ≤ bb p := by
    refine le_of_mul_le_mul_right ?_ (mul_pos q q1)
    calc b₁ * ((1 - p) * (1 - p₁)) = b₁ * (1 - p₁) * (1 - p) := by ring
      _ = p₁ * (1 - p) := by rw [hb]
      _ ≤ p * (1 - p₁) := by linarith
      _ = bb p * (1 - p) * (1 - p₁) := by rw [bq]
      _ = _ := by ring
  have UA : U ≤ A * L := by
    have t : tgt p ≤ (1 - p) ^ 3 := min_le_right _ _
    have k1 : (1 - p) * U ≤ (1 - p) * ((1 - p) ^ 2 - bb p + bb p * L + g * δ) := by
      have : g * δ / 2 ≤ (1 - p) * (g * δ) := by nlinarith [mul_pos g0 δ0]
      have e : (1 - p) * ((1 - p) ^ 2 - bb p + bb p * L + g * δ) = (1 - p) ^ 3 - bb p * (1 - p) + bb p * (1 - p) * L + (1 - p) * (g * δ) := by ring
      rw [e, bq]; linarith
    have k2 := le_of_mul_le_mul_left k1 q
    have k3 : (1 - p) ^ 2 ≤ (1 - p₁) ^ 2 := by gcongr
    have k4 : bb p * (L - 1) ≤ b₁ * (L - 1) := by nlinarith
    -- at `L₁` there is room `g`, at smaller `L` at least `g L / L₁ ≥ g L`
    have k5 : L₁ * ((1 - p₁) ^ 2 - b₁ + b₁ * L + g * L) ≤ L₁ * (A * L) := by
      have : (b₁ - (1 - p₁) ^ 2) * L ≤ (b₁ - (1 - p₁) ^ 2) * L₁ := mul_le_mul_of_nonneg_left hL1 (by linarith)
      have : g * L * L₁ ≤ g * L * 1 := by gcongr; linarith
      have e : g * L = A * L₁ * L - b₁ * L₁ * L + (b₁ - (1 - p₁) ^ 2) * L := by rw [hg]; ring
      linarith
    have k6 := le_of_mul_le_mul_left k5 L0
    have : g * δ ≤ g * L := by gcongr
    linarith
  have AL : A * L ≤ 1 / 4 := by
    have := mul_le_mul A2 (hL1.trans L2) L'.le (by norm_num : (0 : ℝ) ≤ 1 / 2); linarith
  have G0 : 0 ≤ 1 - (1 + A) * L / 2 := by linarith
  have R : √((1 - L) * U * (1 - U) / L) ≤ β * (1 - (1 + A) * L / 2) := root_le hβ β0 L' (by linarith) UA AL le_rfl A0 G0 AL
  have B0 : 0 < B := b0.trans_le bB
  have M : cC p * U + cD p * √((1 - L) * U * (1 - U) / L) ≤ (1 + B * (1 - B) / 2) * (A * L) + B * (1 + B) / 2 * (β * (1 - (1 + A) * L / 2)) := by
    unfold cC cD
    generalize bb p = b at *
    have a1 : 1 + b * (1 - b) / 2 ≤ 1 + B * (1 - B) / 2 := by nlinarith
    have a2 : b * (1 + b) / 2 ≤ B * (1 + B) / 2 := by nlinarith
    exact add_le_add (mul_le_mul a1 UA U0 (by nlinarith)) (mul_le_mul a2 R (sqrt_nonneg _) (by positivity))
  refine M.trans_lt ?_
  have e : (1 + B * (1 - B) / 2) * (A * L) + B * (1 + B) / 2 * (β * (1 - (1 + A) * L / 2)) =
      (1 - L / L₁) * (B * (1 + B) / 2 * β) + L / L₁ * ((1 + B * (1 - B) / 2) * (A * L₁) + B * (1 + B) / 2 * β * (1 - (1 + A) * L₁ / 2)) := by
    field_simp; ring
  have l0 : 0 < L / L₁ := by positivity
  have l1 : L / L₁ ≤ 1 := by rw [div_le_one L0]; exact hL1
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left e0.le (sub_nonneg.2 l1), mul_lt_mul_of_pos_left e1 l0]

end KSums
