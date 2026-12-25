import KSums.Table
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A table of sines, checked by one rotation per entry

`T` holds 64-bit fields; field `m < M` is `2 ^ 60 (1 + sin (2 π m / M))` up to an error `η`. `M` is a multiple of 4.
-/

namespace KSums

open Real

noncomputable section

/-- Field `m` of a number with 64-bit fields. -/
def fld64 (T m : ℕ) : ℕ := Nat.mod (Nat.shiftRight T (Nat.mul 64 m)) 18446744073709551616

/-- One rotation: `s' ≈ s c₀ + c s₀` and `c' ≈ c c₀ - s s₀`, all entries raised by `B`; `c₀ = B - c₁`, error at most `e B`. -/
def rotOK (B c₁ s₀ e s c s' c' : ℕ) : Bool :=
  frc s fun s => frc c fun c => frc s' fun s' => frc c' fun c' =>
    Nat.ble (s' * B + s * c₁ + B * s₀) (s * B + B * c₁ + c * s₀ + e * B) && Nat.ble (s * B + B * c₁ + c * s₀) (s' * B + s * c₁ + B * s₀ + e * B) &&
    Nat.ble (c' * B + c * c₁ + s * s₀) (c * B + B * c₁ + B * s₀ + e * B) && Nat.ble (c * B + B * c₁ + B * s₀) (c' * B + c * c₁ + s * s₀ + e * B)

/-- The check of the whole table: start, and all rotations. `q = M / 4`. -/
def sinOK (T M q B c₁ s₀ e : ℕ) : Bool :=
  Nat.beq (fld64 T 0) B && Nat.beq (fld64 T q) (2 * B) && Nat.beq (4 * q) M &&
    allBelow M fun m => rotOK B c₁ s₀ e (fld64 T m) (fld64 T (Nat.mod (m + q) M)) (fld64 T (Nat.mod (m + 1) M)) (fld64 T (Nat.mod (m + 1 + q) M))

/-- The value of an entry. -/
def sv (T B m : ℕ) : ℝ := (fld64 T m : ℝ) / B - 1

lemma rotOK_real {B c₁ s₀ e s c s' c' : ℕ} (h : rotOK B c₁ s₀ e s c s' c' = true) (B0 : 0 < B) :
    |((s' : ℝ) / B - 1) - (((s : ℝ) / B - 1) * (1 - c₁ / B) + ((c : ℝ) / B - 1) * (s₀ / B))| ≤ e / B ∧
    |((c' : ℝ) / B - 1) - (((c : ℝ) / B - 1) * (1 - c₁ / B) - ((s : ℝ) / B - 1) * (s₀ / B))| ≤ e / B := by
  unfold rotOK at h
  simp only [frc_eq, Bool.and_eq_true, ble_iff] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have b : (0 : ℝ) < B := by exact_mod_cast B0
  have h1' : (s' * B + s * c₁ + B * s₀ : ℝ) ≤ s * B + B * c₁ + c * s₀ + e * B := by exact_mod_cast h1
  have h2' : (s * B + B * c₁ + c * s₀ : ℝ) ≤ s' * B + s * c₁ + B * s₀ + e * B := by exact_mod_cast h2
  have h3' : (c' * B + c * c₁ + s * s₀ : ℝ) ≤ c * B + B * c₁ + B * s₀ + e * B := by exact_mod_cast h3
  have h4' : (c * B + B * c₁ + B * s₀ : ℝ) ≤ c' * B + c * c₁ + s * s₀ + e * B := by exact_mod_cast h4
  have k : ∀ X : ℝ, |X * (B * B)| ≤ e * B → |X| ≤ e / B := fun X h => by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < B * B)] at h
    rw [le_div_iff₀ b]
    refine le_of_mul_le_mul_right ?_ b
    linarith [show |X| * B * B = |X| * (B * B) by ring]
  constructor <;> refine k _ ?_
  · have : ((s' : ℝ) / B - 1 - ((s / B - 1) * (1 - c₁ / B) + (c / B - 1) * (s₀ / B))) * (B * B)
        = (s' * B + s * c₁ + B * s₀) - (s * B + B * c₁ + c * s₀) := by field_simp; ring
    rw [this, abs_le]; constructor <;> linarith
  · have : ((c' : ℝ) / B - 1 - ((c / B - 1) * (1 - c₁ / B) - (s / B - 1) * (s₀ / B))) * (B * B)
        = (c' * B + c * c₁ + s * s₀) - (c * B + B * c₁ + B * s₀) := by field_simp; ring
    rw [this, abs_le]; constructor <;> linarith

/-- One rotation adds the error of the rounding and of the two constants. -/
lemma rot_step {s c S C s' c' c₀ s₀ cd sd E e d : ℝ} (hSC : S ^ 2 + C ^ 2 = 1) (hd : cd ^ 2 + sd ^ 2 = 1)
    (h0 : (s - S) ^ 2 + (c - C) ^ 2 ≤ E ^ 2) (E0 : 0 ≤ E) (E1 : E ≤ 1)
    (hc : |c₀ - cd| ≤ d) (hs : |s₀ - sd| ≤ d)
    (h1 : |s' - (s * c₀ + c * s₀)| ≤ e) (h2 : |c' - (c * c₀ - s * s₀)| ≤ e) :
    (s' - (S * cd + C * sd)) ^ 2 + (c' - (C * cd - S * sd)) ^ 2 ≤ (E + (2 * e + 4 * d)) ^ 2 := by
  -- in the plane: `z' - Z w = (z' - z w₀) + z (w₀ - w) + (z - Z) w`
  let z : ℂ := ⟨c, s⟩; let Z : ℂ := ⟨C, S⟩; let w : ℂ := ⟨cd, sd⟩; let w0 : ℂ := ⟨c₀, s₀⟩; let z' : ℂ := ⟨c', s'⟩
  have nn : ∀ a b : ℝ, ‖(⟨a, b⟩ : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := fun a b => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk]; ring
  have nl : ∀ a b r : ℝ, |a| ≤ r → |b| ≤ r → ‖(⟨a, b⟩ : ℂ)‖ ≤ 2 * r := fun a b r ha hb => by
    have := Complex.norm_le_abs_re_add_abs_im (⟨a, b⟩ : ℂ)
    simp only at this; linarith
  have w1 : ‖w‖ = 1 := by
    have : ‖w‖ ^ 2 = 1 := by rw [nn, hd]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) two_ne_zero).1 this
  have Z1 : ‖Z‖ = 1 := by
    have : ‖Z‖ ^ 2 = 1 := by rw [nn, ← hSC]; ring
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg Z) two_ne_zero).1 this
  have zZ : ‖z - Z‖ ≤ E := by
    have e : z - Z = ⟨c - C, s - S⟩ := rfl
    refine (abs_le_of_sq_le_sq' ?_ E0).2
    rw [e, nn]; linarith
  have z2 : ‖z‖ ≤ 2 := by
    have := norm_add_le (z - Z) Z; rw [sub_add_cancel] at this; linarith
  have a1 : ‖z' - z * w0‖ ≤ 2 * e := by
    have e' : z' - z * w0 = ⟨c' - (c * c₀ - s * s₀), s' - (s * c₀ + c * s₀)⟩ := by
      apply Complex.ext
      · simp [z', z, w0]
      · simp [z', z, w0]; ring
    rw [e']; exact nl _ _ _ h2 h1
  have a2 : ‖w0 - w‖ ≤ 2 * d := by
    have e' : w0 - w = ⟨c₀ - cd, s₀ - sd⟩ := rfl
    rw [e']; exact nl _ _ _ hc hs
  have d0 : 0 ≤ d := (abs_nonneg _).trans hc
  have tot : ‖z' - Z * w‖ ≤ E + (2 * e + 4 * d) := by
    have e' : z' - Z * w = (z' - z * w0) + (z * (w0 - w) + (z - Z) * w) := by ring
    rw [e']
    refine (norm_add_le _ _).trans ?_
    have b1 := norm_add_le (z * (w0 - w)) ((z - Z) * w)
    rw [norm_mul, norm_mul, w1, mul_one] at b1
    have b2 : ‖z‖ * ‖w0 - w‖ ≤ 2 * (2 * d) := by gcongr
    linarith
  have e' : z' - Z * w = ⟨c' - (C * cd - S * sd), s' - (S * cd + C * sd)⟩ := by
    apply Complex.ext
    · simp [z', Z, w]
    · simp [z', Z, w]; ring
  have := pow_le_pow_left₀ (norm_nonneg _) tot 2
  rw [e', nn] at this; linarith

/-- **The table is right.** `d` bounds the errors of the two constants of the rotation. -/
theorem sinOK_le {T M q B c₁ s₀ e : ℕ} (h : sinOK T M q B c₁ s₀ e = true) (B0 : 0 < B) (M0 : 0 < M) {d : ℝ}
    (hc : |(1 - (c₁ : ℝ) / B) - cos (2 * π / M)| ≤ d) (hs : |(s₀ : ℝ) / B - sin (2 * π / M)| ≤ d)
    (small : M * (2 * (e / B : ℝ) + 4 * d) ≤ 1) (m : ℕ) :
    |sv T B (m % M) - sin (2 * π * m / M)| ≤ M * (2 * (e / B : ℝ) + 4 * d) := by
  unfold sinOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h1 := Nat.eq_of_beq_eq_true h1
  have h2 := Nat.eq_of_beq_eq_true h2
  have h3 := Nat.eq_of_beq_eq_true h3
  have h4 := allBelow_iff.1 h4
  have b : (0 : ℝ) < B := by exact_mod_cast B0
  have M' : (0 : ℝ) < M := by exact_mod_cast M0
  set E := 2 * (e / B : ℝ) + 4 * d with hE
  have d0 : 0 ≤ d := (abs_nonneg _).trans hc
  have E0 : 0 ≤ E := by positivity
  set δ := 2 * π / M with hδ
  have H : ∀ m ≤ M, (sv T B (m % M) - sin (m * δ)) ^ 2 + (sv T B ((m + q) % M) - cos (m * δ)) ^ 2 ≤ (m * E) ^ 2 := by
    intro m
    induction m with
    | zero =>
      intro _
      have q1 : q % M = q := Nat.mod_eq_of_lt (by omega)
      have b' := b.ne'
      simp [sv, h1, h2, q1, b']; norm_num
    | succ m ih =>
      intro hm
      have r := rotOK_real (h4 m (by omega)) B0
      have r2 := rot_step (e := (e : ℝ) / B) (sin_sq_add_cos_sq (m * δ)) (cos_sq_add_sin_sq δ) (ih (by omega)) (by positivity)
        (le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : m ≤ M)) E0) small) hc hs
        (by rw [Nat.mod_eq_of_lt (by omega : m < M)]; exact r.1) (by rw [Nat.mod_eq_of_lt (by omega : m < M)]; exact r.2)
      have a1 : ((m + 1 : ℕ) : ℝ) * δ = m * δ + δ := by push_cast; ring
      rw [a1, sin_add, cos_add]
      refine r2.trans (le_of_eq ?_)
      push_cast; ring
  have key : ∀ m < M, |sv T B (m % M) - sin (m * δ)| ≤ M * E := fun m hm => by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have := H m hm.le
    have : (m * E) ^ 2 ≤ (M * E) ^ 2 := by gcongr
    nlinarith [sq_nonneg (sv T B ((m + q) % M) - cos (m * δ))]
  have k := key (m % M) (Nat.mod_lt _ M0)
  rw [Nat.mod_mod] at k
  have p : sin (2 * π * m / M) = sin ((m % M : ℕ) * δ) := by
    have : (m : ℝ) = (m % M : ℕ) + M * (m / M : ℕ) := by exact_mod_cast (Nat.mod_add_div m M).symm
    have e1 : 2 * π * m / M = (m % M : ℕ) * δ + (m / M : ℕ) * (2 * π) := by
      rw [this, hδ]; field_simp
    rw [e1, sin_add_nat_mul_two_pi]
  rw [p]; exact k

end

end KSums
