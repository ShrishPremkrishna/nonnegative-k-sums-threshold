import KSums.Zone

/-!
# The triple zone of a box from inequalities between rational numbers
-/

namespace KSums

open Real

set_option maxHeartbeats 1000000 in
/-- For biases in `[p₁, p₂]`: `V ≤ u / b` up to a small error, `x > 1 / b`, and the bound is linear in `u ≤ u₁`, so it is enough to check it at `0` and `u₁`.
`m` is a lower bound of `b p + p - 1/3`, and `w ≥ b (1 - b)`. -/
theorem tripleOK_of {p₁ p₂ B x β s₁ u₁ m : ℝ} (h1 : 1 / 4 ≤ p₁) (h1' : p₁ ≤ 1 / 3) (h2 : p₂ ≤ 1 / 3) (hB : p₂ ≤ B * (1 - p₂)) (B2 : B ≤ 1 / 2) (β0 : 0 ≤ β) (hβ : x ≤ β ^ 2)
    (hx : 1 - p₁ < x * p₁) (s0 : 0 < s₁) (hu : (1 - p₁) * s₁ ≤ u₁ * ((1 - p₁) * s₁ + p₁)) (xu : x * u₁ ≤ 1 / 4)
    (m0 : 0 < m) (hm : (m + 1 / 3) * (1 - p₁) ≤ p₁)
    (e0 : B * (1 + B) / 2 * β < m ^ 2 / (m ^ 2 + s₁ * (B * (1 - B))))
    (e1 : (1 + B * (1 - B) / 2) * (x * u₁) + B * (1 + B) / 2 * β * (1 - (1 + x) * u₁ / 2) < m ^ 2 / (m ^ 2 + s₁ * (B * (1 - B)))) :
    ∀ δ > 0, ∃ η > 0, ∀ p, p₁ ≤ p → p ≤ p₂ → TripleOK p s₁ δ η := by
  intro δ δ0
  have p0 : 0 < p₁ := by linarith
  have hxr : (1 - p₁) / p₁ < x := by rwa [div_lt_iff₀ p0]
  have r0 : 0 < x - (1 - p₁) / p₁ := by linarith
  have x0 : 0 < x := lt_trans (div_pos (by linarith) p0) hxr
  refine ⟨δ * (x - (1 - p₁) / p₁) / 8, by positivity, fun p a1 a2 => ?_⟩
  intro s u V hs hs1 hu0 hu1 hus V0 V1 hV
  have p0' : 0 < p := by linarith
  have q : 0 < 1 - p := by linarith
  have q2 : 0 < 1 - p₂ := by linarith
  have u0 : 0 < u := by linarith
  have B0 : 0 < B := by
    rcases lt_or_ge 0 B with h | h
    · exact h
    · nlinarith
  have hb : bb p = p / (1 - p) := rfl
  have b0 : 0 < bb p := div_pos p0' q
  have bB : bb p ≤ B := by rw [hb, div_le_iff₀ q]; nlinarith
  -- the bound for `V`
  have t : tgt p ≤ (1 - p) ^ 3 := min_le_right _ _
  have VB : V ≤ x * u := by
    have k1 : (1 - p) / p ≤ (1 - p₁) / p₁ := by rw [div_le_div_iff₀ p0' p0]; nlinarith
    have k2 : p * (1 - p) ^ 2 * V ≤ (1 - p) ^ 3 * u + δ * (x - (1 - p₁) / p₁) / 8 := by linarith
    have k3 : 1 / 8 ≤ p * (1 - p) ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.2 (h1.trans a1)) (sub_nonneg.2 (a2.trans h2)), sq_nonneg (p - 1 / 3)]
    have k4 : 0 < p * (1 - p) ^ 2 := by positivity
    refine le_of_mul_le_mul_left (k2.trans ?_) k4
    have k5 : (1 - p) ^ 3 * u = p * (1 - p) ^ 2 * ((1 - p) / p * u) := by field_simp
    have k6 : δ * (x - (1 - p₁) / p₁) / 8 ≤ p * (1 - p) ^ 2 * (u * (x - (1 - p₁) / p₁)) := by
      have : δ * (x - (1 - p₁) / p₁) ≤ u * (x - (1 - p₁) / p₁) := by gcongr
      have := mul_le_mul k3 this (by positivity) k4.le
      linarith
    have k7 : (1 - p) / p * u ≤ (1 - p₁) / p₁ * u := by gcongr
    rw [k5]
    have := mul_le_mul_of_nonneg_left k7 k4.le
    linarith
  -- the bound for `u`
  have uu : u ≤ u₁ := by
    have q1 : 0 < 1 - p₁ := by linarith
    have k1 : u * (p₁ + (1 - p₁) * s₁) ≤ (1 - p₁) * s₁ := by
      have j1 : u * p ≤ (1 - u) * ((1 - p) * s) := by linarith
      have j2 : (1 - u) * ((1 - p) * s) ≤ (1 - u) * ((1 - p₁) * s₁) := by gcongr
      have j3 : u * p₁ ≤ u * p := by gcongr
      linarith
    have k2 : 0 < (1 - p₁) * s₁ + p₁ := by positivity
    refine le_of_mul_le_mul_right ?_ k2
    linarith
  have xu' : x * u ≤ 1 / 4 := le_trans (by gcongr) xu
  have x1 : 1 ≤ x := by
    have : 1 ≤ (1 - p₁) / p₁ := by rw [le_div_iff₀ p0]; linarith
    linarith
  have G0 : 0 ≤ 1 - (1 + x) * u / 2 := by nlinarith
  have R : √((1 - u) * V * (1 - V) / u) ≤ β * (1 - (1 + x) * u / 2) :=
    root_le hβ β0 u0 hu1 VB xu' le_rfl x0.le G0 xu'
  have c0 : 0 ≤ B * (1 + B) / 2 := by positivity
  have L1 : cC p * V + cD p * √((1 - u) * V * (1 - V) / u) ≤ (1 + B * (1 - B) / 2) * (x * u) + B * (1 + B) / 2 * (β * (1 - (1 + x) * u / 2)) := by
    unfold cC cD
    generalize bb p = b at *
    have a1 : 1 + b * (1 - b) / 2 ≤ 1 + B * (1 - B) / 2 := by nlinarith
    have a2 : b * (1 + b) / 2 ≤ B * (1 + B) / 2 := by nlinarith
    have a3 : 0 ≤ 1 + B * (1 - B) / 2 := by nlinarith
    exact add_le_add (mul_le_mul a1 VB V0 a3) (mul_le_mul a2 R (sqrt_nonneg _) c0)
  -- linear in `u`
  set r := m ^ 2 / (m ^ 2 + s₁ * (B * (1 - B))) with hr
  have L2 : (1 + B * (1 - B) / 2) * (x * u) + B * (1 + B) / 2 * (β * (1 - (1 + x) * u / 2)) < r := by
    have u1 : 0 < u₁ := by linarith
    have e : (1 + B * (1 - B) / 2) * (x * u) + B * (1 + B) / 2 * (β * (1 - (1 + x) * u / 2)) =
        (1 - u / u₁) * (B * (1 + B) / 2 * β) + u / u₁ * ((1 + B * (1 - B) / 2) * (x * u₁) + B * (1 + B) / 2 * β * (1 - (1 + x) * u₁ / 2)) := by
      field_simp; ring
    have l0 : 0 < u / u₁ := by positivity
    have l1 : u / u₁ ≤ 1 := by rw [div_le_one u1]; exact uu
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left e0.le (sub_nonneg.2 l1), mul_lt_mul_of_pos_left e1 l0]
  -- the right side
  refine (L1.trans_lt L2).trans_le ?_
  have mp : m ≤ bb p * p + p - 1 / 3 := by
    have q1 : 0 < 1 - p₁ := by linarith
    have k1 : m + 1 / 3 ≤ p₁ / (1 - p₁) := by rwa [le_div_iff₀ q1]
    have k2 : p₁ / (1 - p₁) ≤ bb p := by rw [hb, div_le_div_iff₀ q1 q]; nlinarith
    have k3 : bb p * p + p = bb p := by rw [hb]; field_simp; ring
    linarith
  have w0 : bb p * (1 - bb p) ≤ B * (1 - B) := by nlinarith
  have w1 : 0 ≤ bb p * (1 - bb p) := mul_nonneg b0.le (by linarith)
  generalize bb p * p + p - 1 / 3 = M at mp ⊢
  have M0 : 0 < M := by linarith
  have sw : s * (bb p * (1 - bb p)) ≤ s₁ * (B * (1 - B)) := by gcongr
  have sw0 : 0 ≤ s * (bb p * (1 - bb p)) := mul_nonneg hs.le w1
  generalize s * (bb p * (1 - bb p)) = y at *
  generalize s₁ * (B * (1 - B)) = Y at *
  have Y0 : 0 ≤ Y := sw0.trans sw
  rw [hr, div_le_div_iff₀ (by positivity) (by positivity)]
  have : m ^ 2 ≤ M ^ 2 := by gcongr
  nlinarith [mul_le_mul this sw sw0 (sq_nonneg M)]

/-- No triple zone. -/
theorem tripleOK_neg {p s₁ δ η : ℝ} (h : s₁ ≤ 0) : TripleOK p s₁ δ η := fun _ _ _ a b => absurd (a.trans_le b) (not_lt.2 h)

end KSums
