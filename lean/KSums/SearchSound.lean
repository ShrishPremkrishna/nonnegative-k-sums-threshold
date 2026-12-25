import KSums.Search
import KSums.Three

/-!
# Soundness of the search
-/

namespace KSums

open Real

noncomputable section

/-- The signed weight. -/
def sg (w : WI) (a : ℝ) : ℝ := if w.s = true then a else -a

/-- The signed list. -/
def sgs : List WI → List ℝ → List ℝ
  | w :: ws, a :: as => sg w a :: sgs ws as
  | _, _ => []

/-- Sizes in their intervals. -/
def Bd (S : ℝ) : List WI → List ℝ → Prop
  | [], [] => True
  | w :: ws, a :: as => 0 ≤ a ∧ (w.lo : ℝ) ≤ a * S ∧ a * S ≤ w.hi ∧ Bd S ws as
  | _, _ => False

/-- Sizes in their intervals, increasing from the head, all between `b` and 1. -/
def Ch (S : ℝ) : List WI → List ℝ → ℝ → Prop
  | [], [], b => b ≤ 1
  | w :: ws, a :: as, b => b ≤ a ∧ (w.lo : ℝ) ≤ a * S ∧ a * S ≤ w.hi ∧ Ch S ws as a
  | _, _, _ => False

lemma Ch.mono {S : ℝ} {ws : List WI} {as : List ℝ} {b b' : ℝ} (h : Ch S ws as b) (hb : b' ≤ b) : Ch S ws as b' := by
  cases ws <;> cases as <;> simp only [Ch] at h ⊢
  · linarith
  · exact ⟨hb.trans h.1, h.2⟩

lemma Ch.bd {S : ℝ} {ws : List WI} : ∀ {as : List ℝ} {b : ℝ}, 0 ≤ b → Ch S ws as b → Bd S ws as := by
  induction ws with
  | nil => intro as b _ h; cases as <;> simp only [Ch, Bd] at h ⊢
  | cons w ws ih =>
    intro as b b0 h
    cases as with
    | nil => exact h
    | cons a as => exact ⟨b0.trans h.1, h.2.1, h.2.2.1, ih (b0.trans h.1) h.2.2.2⟩

/-! ### Normal form -/

lemma normH_ok {S : ℝ} (S0 : 0 < S) (eS : S = (SS : ℕ)) {ws : List WI} : ∀ {k : List WI → ℕ → Bool} {as : List ℝ} {b : ℝ}, normH ws k = true → Ch S ws as b →
    ∃ ws' x, k ws' x = true ∧ Ch S ws' as b ∧ b * S ≤ (x : ℕ) ∧ sgs ws' as = sgs ws as := by
  induction ws with
  | nil =>
    intro k as b h c
    cases as with
    | nil => exact ⟨[], SS, h, c, by rw [← eS]; exact mul_le_of_le_one_left S0.le c, rfl⟩
    | cons => exact c.elim
  | cons w ws ih =>
    intro k as b h c
    cases as with
    | nil => exact c.elim
    | cons a as =>
      obtain ⟨c1, c2, c3, c4⟩ := c
      obtain ⟨ws', x, h', d1, d2, d3⟩ := ih (k := fun ws x => frc (bif Nat.ble x w.hi then x else w.hi) fun x => k (⟨w.s, w.lo, x⟩ :: ws) x) h c4
      rw [frc_eq, bif_ble] at h'
      have key : a * S ≤ ((if x ≤ w.hi then x else w.hi : ℕ) : ℝ) := by split_ifs <;> assumption
      exact ⟨_, _, h', ⟨c1, c2, key, d1⟩, (mul_le_mul_of_nonneg_right c1 S0.le).trans key, by simp only [sgs, sg, d3]⟩

lemma normL_ok {S : ℝ} (S0 : 0 < S) {ws : List WI} : ∀ {y : ℕ} {k : List WI → Bool} {as : List ℝ} {b : ℝ}, normL ws y k = true → (y : ℝ) ≤ b * S →
    Ch S ws as b → ∃ ws', k ws' = true ∧ Ch S ws' as b ∧ sgs ws' as = sgs ws as := by
  induction ws with
  | nil =>
    intro y k as b h _ c
    cases as with
    | nil => exact ⟨[], h, c, rfl⟩
    | cons => exact c.elim
  | cons w ws ih =>
    intro y k as b h hy c
    cases as with
    | nil => exact c.elim
    | cons a as =>
      obtain ⟨c1, c2, c3, c4⟩ := c
      change frc (bif Nat.ble w.lo y then y else w.lo) (fun y => normL ws y fun ws => k (⟨w.s, y, w.hi⟩ :: ws)) = true at h
      rw [frc_eq, bif_ble] at h
      have key : ((if w.lo ≤ y then y else w.lo : ℕ) : ℝ) ≤ a * S := by
        split_ifs
        · exact hy.trans (mul_le_mul_of_nonneg_right c1 S0.le)
        · exact c2
      obtain ⟨ws', h', d1, d3⟩ := ih h key c4
      exact ⟨_, h', ⟨c1, key, c3, d1⟩, by simp only [sgs, sg, d3]⟩

lemma pull_ok {S : ℝ} {ws : List WI} : ∀ {i : ℕ} {k : WI → List WI → Bool} {as : List ℝ}, pull ws i k = true → Bd S ws as →
    ∃ v ws' a as', k v ws' = true ∧ 0 ≤ a ∧ (v.lo : ℝ) ≤ a * S ∧ Bd S ws' as' ∧ (sgs ws as).Perm (sg v a :: sgs ws' as') := by
  induction ws with
  | nil => intro i k as h; cases i <;> cases h
  | cons w ws ih =>
    intro i k as h c
    cases as with
    | nil => exact c.elim
    | cons a as =>
      cases i with
      | zero => exact ⟨w, ws, a, as, h, c.1, c.2.1, c.2.2.2, List.Perm.refl _⟩
      | succ i =>
        obtain ⟨v, ws', a', as', h', d1, d2, d3, d4⟩ := ih (i := i) (k := fun v ws => k v (w :: ws)) h c.2.2.2
        exact ⟨v, _, a', a :: as', h', d1, d2, ⟨c.1, c.2.1, c.2.2.1, d3⟩, (d4.cons _).trans (List.Perm.swap _ _ _)⟩

lemma cut_ok {S : ℝ} {ws : List WI} : ∀ {i : ℕ} {k : List WI → List WI → Bool} {as : List ℝ} {b : ℝ}, cut ws i k = true → Ch S ws as b →
    ∃ u v, k u v = true ∧ ((Ch S u as b ∧ sgs u as = sgs ws as) ∨ (Ch S v as b ∧ sgs v as = sgs ws as)) := by
  induction ws with
  | nil => intro i k as b h; cases i <;> cases h
  | cons w ws ih =>
    intro i k as b h c
    cases as with
    | nil => exact c.elim
    | cons a as =>
      obtain ⟨c1, c2, c3, c4⟩ := c
      cases i with
      | zero =>
        change frc (Nat.div (Nat.add w.lo w.hi) 2) (fun x => k (⟨w.s, w.lo, x⟩ :: ws) (⟨w.s, x, w.hi⟩ :: ws)) = true at h
        rw [frc_eq] at h
        refine ⟨_, _, h, ?_⟩
        rcases le_total (a * S) (Nat.div (Nat.add w.lo w.hi) 2 : ℕ) with e | e
        · exact Or.inl ⟨⟨c1, c2, e, c4⟩, rfl⟩
        · exact Or.inr ⟨⟨c1, e, c3, c4⟩, rfl⟩
      | succ i =>
        obtain ⟨u, v, h', d⟩ := ih (i := i) (k := fun a b => k (w :: a) (w :: b)) h c4
        refine ⟨_, _, h', d.imp (fun d => ?_) (fun d => ?_)⟩
        · exact ⟨⟨c1, c2, c3, d.1⟩, by simp only [sgs, d.2]⟩
        · exact ⟨⟨c1, c2, c3, d.1⟩, by simp only [sgs, d.2]⟩

/-! ### The mean over the outcomes -/

/-- The biases and their complements. -/
structure Bias4 (p₁ p₂ q₁ q₂ : ℕ) (p S : ℝ) : Prop where
  b : Bias p₁ p₂ p S
  h0 : 0 ≤ p
  h1 : p ≤ 1
  e1 : q₁ = SS - p₁
  e2 : q₂ = SS - p₂

lemma Bias4.q1 {p₁ p₂ q₁ q₂ : ℕ} {p S : ℝ} (h : Bias4 p₁ p₂ q₁ q₂ p S) : (q₁ : ℝ) = S - p₁ := by
  have : p₁ ≤ p₂ := by exact_mod_cast h.b.lo.trans h.b.hi
  rw [h.e1, Nat.cast_sub (this.trans h.b.one), ← h.b.eS]

lemma Bias4.q2 {p₁ p₂ q₁ q₂ : ℕ} {p S : ℝ} (h : Bias4 p₁ p₂ q₁ q₂ p S) : (q₂ : ℝ) = S - p₂ := by
  rw [h.e2, Nat.cast_sub h.b.one, ← h.b.eS]

lemma mixi_le {p₁ p₂ q₁ q₂ u v : ℕ} {p S A B : ℝ} (hb : Bias4 p₁ p₂ q₁ q₂ p S) (hA : (u : ℝ) / 65536 ≤ A) (hB : (v : ℝ) / 65536 ≤ B) :
    (mixi p₁ p₂ q₁ q₂ u v : ℝ) / 65536 ≤ (1 - p) * A + p * B := by
  have e1 := hb.q1
  have e2 := hb.q2
  obtain ⟨⟨S0, -, eS, lo, hi, one⟩, h0, h1, -, -⟩ := hb
  have main : (mixi p₁ p₂ q₁ q₂ u v : ℝ) ≤ (1 - p) * u + p * v := by
    unfold mixi
    simp only [frc_eq, bif_ble]
    generalize SS = N at *
    have key : ∀ q r : ℕ, (r : ℝ) = S - q → ((Nat.div (Nat.add (Nat.mul u r) (Nat.mul v q)) N : ℕ) : ℝ) * S ≤ u * (S - q) + v * q := fun q r hq => by
      have := Nat.div_mul_le_self (u * r + v * q) N
      have k : (((u * r + v * q) / N : ℕ) : ℝ) * N ≤ u * r + v * q := by exact_mod_cast this
      rw [← hq, eS]; exact k
    refine le_of_mul_le_mul_right ?_ S0
    split_ifs with h
    · have : (u : ℝ) ≤ v := by exact_mod_cast h
      refine (key p₁ q₁ e1).trans ?_
      nlinarith [mul_nonneg (sub_nonneg.2 this) (sub_nonneg.2 lo)]
    · have : (v : ℝ) ≤ u := by exact_mod_cast (not_le.1 h).le
      refine (key p₂ q₂ e2).trans ?_
      nlinarith [mul_nonneg (sub_nonneg.2 this) (sub_nonneg.2 hi)]
  have q0 : 0 ≤ 1 - p := by linarith
  calc (mixi p₁ p₂ q₁ q₂ u v : ℝ) / 65536 ≤ ((1 - p) * u + p * v) / 65536 := by gcongr
    _ = (1 - p) * (u / 65536) + p * (v / 65536) := by ring
    _ ≤ _ := by gcongr

/-- `L` bounds the rest `r` from below. -/
def LOk (L : ℕ → ℕ → ℕ) (p S : ℝ) (r : List ℝ) : Prop := ∀ (P M : ℕ) (z : ℝ), (P : ℝ) - M ≤ z * S * S → (L P M : ℝ) / 65536 ≤ pr p r z

/-- The same for an offset `α - p β`, given at the two ends of the bias. -/
def LOk2 (V : ℕ → ℕ → ℕ → ℕ → ℕ) (p₁ p₂ : ℕ) (p S : ℝ) (r : List ℝ) : Prop := ∀ (P M P' M' : ℕ) (α β : ℝ), (P : ℝ) - M ≤ α * S - p₁ * β →
  (P' : ℝ) - M' ≤ α * S - p₂ * β → (V P M P' M' : ℝ) / 65536 ≤ pr p r ((α - p * β) / S)

lemma ev_le {L : ℕ → ℕ → ℕ} {p₁ p₂ q₁ q₂ : ℕ} {p S : ℝ} (hb : Bias4 p₁ p₂ q₁ q₂ p S) {r : List ℝ} (hL : LOk L p S r) {ws : List WI} :
    ∀ {as : List ℝ}, Bd S ws as → LOk2 (ev L p₁ p₂ q₁ q₂ ws) p₁ p₂ p S (sgs ws as ++ r) := by
  have S0 := hb.b.S0
  have e1 := hb.q1
  have e2 := hb.q2
  induction ws with
  | nil =>
    intro as c P M P' M' α β h h'
    cases as with
    | nil =>
      have k1 := hb.b.lo
      have k2 := hb.b.hi
      have e : (α - p * β) / S * S * S = α * S - p * S * β := by field_simp
      change ((bif Nat.ble (P + M') (P' + M) then L P M else L P' M' : ℕ) : ℝ) / 65536 ≤ _
      rw [bif_ble]
      split_ifs with d
      · have d : (P : ℝ) + M' ≤ P' + M := by exact_mod_cast d
        refine hL _ _ _ ?_
        rw [e]
        rcases le_total 0 β with b | b
        · have := mul_le_mul_of_nonneg_right k2 b; linarith
        · have := mul_le_mul_of_nonpos_right k1 b; linarith
      · have d : (P' : ℝ) + M ≤ P + M' := by exact_mod_cast (not_le.1 d).le
        refine hL _ _ _ ?_
        rw [e]
        rcases le_total 0 β with b | b
        · have := mul_le_mul_of_nonneg_right k2 b; linarith
        · have := mul_le_mul_of_nonpos_right k1 b; linarith
    | cons => exact c.elim
  | cons w ws ih =>
    intro as c P M P' M' α β h h'
    cases as with
    | nil => exact c.elim
    | cons a as =>
      obtain ⟨a0, c1, c2, c3⟩ := c
      have I := ih c3
      have f0 : (0 : ℝ) ≤ p₁ := Nat.cast_nonneg _
      have f0' : (0 : ℝ) ≤ p₂ := Nat.cast_nonneg _
      have g0 : (0 : ℝ) ≤ S - p₁ := by rw [← e1]; exact Nat.cast_nonneg _
      have g0' : (0 : ℝ) ≤ S - p₂ := by rw [← e2]; exact Nat.cast_nonneg _
      have l1 := mul_le_mul_of_nonneg_left c1 f0
      have l1' := mul_le_mul_of_nonneg_left c1 f0'
      have l2 := mul_le_mul_of_nonneg_left c1 g0
      have l2' := mul_le_mul_of_nonneg_left c1 g0'
      have u1 := mul_le_mul_of_nonneg_left c2 f0
      have u1' := mul_le_mul_of_nonneg_left c2 f0'
      have u2 := mul_le_mul_of_nonneg_left c2 g0
      have u2' := mul_le_mul_of_nonneg_left c2 g0'
      rw [sgs, List.cons_append, pr_cons]
      have z0 : ∀ x : ℝ, (α - p * β) / S - p * x = (α - p * (β + x * S)) / S := fun x => by field_simp; ring
      have z1 : ∀ x : ℝ, (α - p * β) / S + (1 - p) * x = (α + x * S - p * (β + x * S)) / S := fun x => by field_simp; ring
      rw [z0, z1]
      obtain ⟨s, lo, hi⟩ := w
      cases s
      · rw [show sg ⟨false, lo, hi⟩ a = -a by simp [sg]]
        change ((mixi p₁ p₂ q₁ q₂ (frc (P + p₁ * lo) fun P => frc (P' + p₂ * lo) fun P' => ev L p₁ p₂ q₁ q₂ ws P M P' M')
          (frc (M + q₁ * hi) fun M => frc (M' + q₂ * hi) fun M' => ev L p₁ p₂ q₁ q₂ ws P M P' M') : ℕ) : ℝ) / 65536 ≤ _
        rw [frc_eq, frc_eq, frc_eq, frc_eq]
        refine mixi_le hb (I _ _ _ _ _ _ ?_ ?_) (I _ _ _ _ _ _ ?_ ?_) <;> rw [Nat.cast_add, Nat.cast_mul] <;> try rw [e1]
        on_goal 4 => rw [e2]
        all_goals dsimp only at *; linarith
      · rw [show sg ⟨true, lo, hi⟩ a = a by simp [sg]]
        change ((mixi p₁ p₂ q₁ q₂ (frc (M + p₁ * hi) fun M => frc (M' + p₂ * hi) fun M' => ev L p₁ p₂ q₁ q₂ ws P M P' M')
          (frc (P + q₁ * lo) fun P => frc (P' + q₂ * lo) fun P' => ev L p₁ p₂ q₁ q₂ ws P M P' M') : ℕ) : ℝ) / 65536 ≤ _
        rw [frc_eq, frc_eq, frc_eq, frc_eq]
        refine mixi_le hb (I _ _ _ _ _ _ ?_ ?_) (I _ _ _ _ _ _ ?_ ?_) <;> rw [Nat.cast_add, Nat.cast_mul] <;> try rw [e1]
        on_goal 4 => rw [e2]
        all_goals dsimp only at *; linarith

/-! ### The table for the rest -/

/-- What the table gives for one bias: row `j` is valid for first norm `√(1 + h j ^ 2)`. -/
structure SC.Ok (C : SC) (p S : ℝ) (t L : ℝ) : Prop where
  b : Bias C.p₁ C.p₂ p S
  p0 : 0 ≤ p
  half : p ≤ 1 / 2
  hg : C.g.I₀ ≤ C.g.I₁
  hG : 0 < C.g.G
  tab : ∀ j n, nth C.W j = 0 ∨ TabVal p C.g n (1 + (nth C.h j / S) ^ 2) (nth C.W j)
  ht : t * 65536 < C.T + 1
  hL : (C.L₁ : ℝ) / 65536 ≤ L

variable {C : SC} {p S t L s₁ : ℝ}

lemma pr_scaled (p : ℝ) {r : List ℝ} {ρ : ℝ} (hρ : 0 < ρ) (z : ℝ) : pr p r z = pr p (r.map (ρ⁻¹ * ·)) (z / ρ) := by
  rw [div_eq_inv_mul, pr_smul p (inv_pos.2 hρ)]

lemma blt_lt {a b : ℕ} (h : Nat.blt a b = true) : a < b := Nat.le_of_ble_eq_true h

lemma fld_zero (i : ℕ) : fld 0 i = 0 := by unfold fld; simp

set_option exponentiation.threshold 2048 in
lemma fldB_eq (w i : ℕ) : fldB w i = fld w i := by
  have h : i = 64 * (i / 64) + i % 64 := (Nat.div_add_mod i 64).symm
  have h' : i % 64 < 64 := Nat.mod_lt _ (by norm_num)
  change (w >>> (1024 * (i / 64)) % 2 ^ 1024) >>> (16 * (i % 64)) % 2 ^ 16 = w >>> (16 * i) % 2 ^ 16
  generalize i / 64 = q at h
  generalize i % 64 = r at h h'
  refine Nat.eq_of_testBit_eq fun k => ?_
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
    show 1024 * q + (16 * r + k) = 16 * i + k by omega]
  by_cases hk : k < 16
  · simp [show 16 * r + k < 1024 by omega]
  · simp [hk]

lemma look_eq (g : Grid) (w r₂ r₁ P M : ℕ) : look g w r₂ r₁ P M = bif Nat.ble M P then up g w (Nat.mul (Nat.mul (Nat.sub P M) r₂) g.G) 120
    else bif Nat.beq r₁ 0 then 0 else dn g w (Nat.mul (Nat.mul (Nat.sub M P) r₁) g.G) 120 := by
  unfold look up dn
  simp only [frc_eq, fldB_eq]

lemma look_le (hC : C.Ok p S t L) {j T₁ T₂ c r₂ r₁ : ℕ} (hp : parOK (nth C.h j) T₁ T₂ c r₂ r₁ = true) {r : List ℝ} (h1 : (T₁ : ℝ) ≤ sq2 r * S)
    (h2 : sq2 r * S ≤ T₂) (hc : ∀ v ∈ r, |v| * S ≤ c) : LOk (look C.g (nth C.W j) r₂ r₁) p S r := by
  have S0 := hC.b.S0
  have eS := hC.b.eS
  have p1 : p ≤ 1 := by linarith [hC.half]
  have G0 : (0 : ℝ) < C.g.G := by exact_mod_cast hC.hG
  intro P M z hz
  rcases hC.tab j r.length with hW | hW
  · have : look C.g (nth C.W j) r₂ r₁ P M = 0 := by
      rw [hW, look_eq, bif_ble, bif_beq, up_eq, dn_eq]; simp only [fld_zero]; split_ifs <;> rfl
    rw [this]; simpa using pr_nonneg hC.p0 p1 r z
  unfold parOK at hp
  rw [frc_eq, frc_eq, bif_ble] at hp
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hp
  obtain ⟨⟨a1, a2⟩, a3⟩ := hp
  have a2 := Nat.le_of_ble_eq_true a2
  have a1 := a1.imp Nat.eq_of_beq_eq_true Nat.le_of_ble_eq_true
  have a3 := a3.imp Nat.eq_of_beq_eq_true Nat.le_of_ble_eq_true
  have e2 : S * S * (S * S * S) = 2 ^ 80 * (S * S * S) := by rw [show S * S = 2 ^ 80 from hC.b.S2]
  have e120 : S * S * S = 2 ^ 120 := by rw [eS]; norm_num [SS]
  generalize SS = N at a1 a2 a3 eS
  have a2' : (r₂ : ℝ) * r₂ * T₂ ≤ S * S * S := by rw [eS]; exact_mod_cast a2
  have a3' : r₁ = 0 ∨ S * S * S ≤ (r₁ : ℝ) * r₁ * T₁ := by rw [eS]; exact a3.imp id fun h => by exact_mod_cast h
  have a1' : nth C.h j = 0 ∨ ((if c * c ≤ T₂ * N then c * c else T₂ * N : ℕ) : ℝ) * (S * S + nth C.h j * nth C.h j) ≤ T₁ * (S * S * S) := by
    rw [eS]; exact a1.imp id fun h => by exact_mod_cast h
  rcases (sq2_nonneg r).eq_or_lt with hs | hs
  · -- a list of zeros
    have z0 : ∀ w ∈ r, w = 0 := fun w hw => eq_zero_of_sq2 hs.symm hw
    rw [look_eq, bif_ble, bif_beq]
    split_ifs with b1 b2
    · have z1 : 0 ≤ z := by
        have : (M : ℝ) ≤ P := by exact_mod_cast b1
        have : 0 ≤ z * (S * S) := by linarith
        exact nonneg_of_mul_nonneg_left this (by positivity)
      rw [pr_zeros p z0, ind, ite_eq_left (show z ∈ Set.Ici (0 : ℝ) from z1), up_eq]
      have := fld_lt (nth C.W j) (if C.g.I₀ + Nat.mul (Nat.mul (Nat.sub P M) r₂) C.g.G >>> 120 ≤ C.g.I₁ then
        C.g.I₀ + Nat.mul (Nat.mul (Nat.sub P M) r₂) C.g.G >>> 120 else C.g.I₁)
      rw [div_le_one (by norm_num)]; exact_mod_cast this.le
    · simpa using pr_nonneg hC.p0 p1 r z
    · exfalso
      rcases a3' with h | h
      · exact b2 h
      · rw [← hs, zero_mul] at h1
        have T0 : (T₁ : ℝ) = 0 := le_antisymm h1 (Nat.cast_nonneg _)
        rw [T0, mul_zero] at h
        have : 0 < S * S * S := by positivity
        linarith
  · set ρ := √(sq2 r) with hρ
    have ρ0 : 0 < ρ := sqrt_pos.2 hs
    have ρ2 : ρ ^ 2 = sq2 r := sq_sqrt hs.le
    rw [pr_scaled p ρ0]
    have R : RowVal C.g (nth C.W j) (pr p (r.map (ρ⁻¹ * ·))) := by
      refine hW _ (by rw [List.length_map]) ?_ ?_
      · rw [sq2_smul, ← ρ2]; field_simp
      · intro v hv
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
        have e : (ρ⁻¹ * u) ^ 2 * (1 + (nth C.h j / S) ^ 2) = u ^ 2 * (S * S + nth C.h j * nth C.h j) / (sq2 r * (S * S)) := by
          rw [← ρ2]; field_simp
        rw [e, div_le_one (by positivity)]
        rcases a1' with h | h
        · rw [h]; push_cast; rw [mul_zero, add_zero]; exact mul_le_mul_of_nonneg_right (sq_le_sq2 hu) (by positivity)
        · have cu := hc u hu
          have c2 : u ^ 2 * (S * S) ≤ ((if c * c ≤ T₂ * N then c * c else T₂ * N : ℕ) : ℝ) := by
            split_ifs
            · have := mul_self_le_mul_self (by positivity) cu
              rw [Nat.cast_mul]
              calc u ^ 2 * (S * S) = |u| * S * (|u| * S) := by rw [← sq_abs]; ring
                _ ≤ _ := this
            · rw [Nat.cast_mul, ← eS]
              have := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (sq_le_sq2 hu) S0.le).trans h2) S0.le
              linarith
          have k : u ^ 2 * (S * S + nth C.h j * nth C.h j) * (S * S) ≤ sq2 r * (S * S) * (S * S) := by
            calc _ = u ^ 2 * (S * S) * (S * S + nth C.h j * nth C.h j) := by ring
              _ ≤ ((if c * c ≤ T₂ * N then c * c else T₂ * N : ℕ) : ℝ) * (S * S + nth C.h j * nth C.h j) := by gcongr
              _ ≤ T₁ * (S * S * S) := h
              _ ≤ sq2 r * S * (S * S * S) := by gcongr
              _ = _ := by ring
          exact le_of_mul_le_mul_right k (by positivity)
    have f0 : ∀ z, 0 ≤ pr p (r.map (ρ⁻¹ * ·)) z := pr_nonneg hC.p0 p1 _
    have r2ρ : (r₂ : ℝ) * ρ ≤ S := by
      refine (abs_le_of_sq_le_sq' ?_ S0.le).2
      refine le_of_mul_le_mul_right ?_ S0
      calc ((r₂ : ℝ) * ρ) ^ 2 * S = r₂ * r₂ * (sq2 r * S) := by rw [← ρ2]; ring
        _ ≤ r₂ * r₂ * T₂ := by gcongr
        _ ≤ _ := by linarith
    rw [look_eq, bif_ble, bif_beq]
    split_ifs with b1 b2
    · refine up_le R ?_
      have b1' : (0 : ℝ) ≤ (P : ℝ) - M := by have : (M : ℝ) ≤ P := by exact_mod_cast b1
                                             linarith
      change ((((P - M) * r₂ * C.g.G : ℕ)) : ℝ) / 2 ^ 120 ≤ _
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub b1, ← e120, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) ρ0]
      calc ((P : ℝ) - M) * r₂ * C.g.G * ρ = (P - M) * (r₂ * ρ) * C.g.G := by ring
        _ ≤ (P - M) * S * C.g.G := by gcongr
        _ ≤ z * S * S * S * C.g.G := by gcongr
        _ = _ := by ring
    · simpa using f0 _
    · refine dn_le R hC.hg f0 ?_
      have b3 := (not_le.1 b1).le
      have b1' : (0 : ℝ) ≤ (M : ℝ) - P := by have : (P : ℝ) ≤ M := by exact_mod_cast b3
                                             linarith
      have r1ρ : S ≤ (r₁ : ℝ) * ρ := by
        refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
        refine le_of_mul_le_mul_right ?_ S0
        calc S ^ 2 * S ≤ r₁ * r₁ * T₁ := by have := a3'.resolve_left b2; linarith
          _ ≤ r₁ * r₁ * (sq2 r * S) := by gcongr
          _ = _ := by rw [← ρ2]; ring
      change -((((M - P) * r₁ * C.g.G : ℕ) : ℝ) / 2 ^ 120) ≤ _
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub b3, ← e120, ← neg_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) ρ0]
      have : ((M : ℝ) - P) * S * C.g.G ≤ (M - P) * (r₁ * ρ) * C.g.G := by gcongr
      have u : -(z * S * S) * S * C.g.G ≤ ((M : ℝ) - P) * S * C.g.G := by gcongr; linarith
      linarith

/-! ### The tree -/

lemma Good.perm {p t L s₁ : ℝ} {l l' : List ℝ} (h : Good p t L s₁ l) (e : l.Perm l') : Good p t L s₁ l' := by
  rcases h with h | ⟨w, r, h, h'⟩ | ⟨a, b, c, r, h, h'⟩
  · exact Or.inl (by rwa [← pr_perm p e])
  · exact Or.inr (Or.inl ⟨w, r, e.symm.trans h, h'⟩)
  · exact Or.inr (Or.inr ⟨a, b, c, r, e.symm.trans h, h'⟩)

/-- What a tree works on: the variables `y` of a tie problem and a list. -/
abbrev Goal := List ℝ → List ℝ → Prop

/-- The variables of a tie problem lie in their intervals, which are moved up by 8. -/
def By (S : ℝ) : List WI → List ℝ → Prop
  | [], [] => True
  | w :: ws, y :: ys => (w.lo : ℝ) ≤ (y + 8) * S ∧ (y + 8) * S ≤ w.hi ∧ By S ws ys
  | _, _ => False

/-- Every list of the node is good. -/
def NH (S : ℝ) (Q : Goal) (vs ws : List WI) (T₁ T₂ c : ℕ) : Prop := ∀ y, By S vs y → ∀ (as : List ℝ) (b : ℝ) (r : List ℝ), 0 ≤ b → Ch S ws as b →
  b * S ≤ c → (∀ v ∈ r, |v| ≤ b) → (T₁ : ℝ) ≤ sq2 r * S → sq2 r * S ≤ T₂ → Q y (sgs ws as ++ r)

lemma cutY_ok {S : ℝ} {ws : List WI} : ∀ {i : ℕ} {k : List WI → List WI → Bool} {y : List ℝ}, cut ws i k = true → By S ws y →
    ∃ u v, k u v = true ∧ (By S u y ∨ By S v y) := by
  induction ws with
  | nil => intro i k y h; cases i <;> cases h
  | cons w ws ih =>
    intro i k y h c
    cases y with
    | nil => exact c.elim
    | cons a y =>
      obtain ⟨c1, c2, c3⟩ := c
      cases i with
      | zero =>
        change frc (Nat.div (Nat.add w.lo w.hi) 2) (fun x => k (⟨w.s, w.lo, x⟩ :: ws) (⟨w.s, x, w.hi⟩ :: ws)) = true at h
        rw [frc_eq] at h
        refine ⟨_, _, h, ?_⟩
        rcases le_total ((a + 8) * S) (Nat.div (Nat.add w.lo w.hi) 2 : ℕ) with e | e
        · exact Or.inl ⟨c1, e, c3⟩
        · exact Or.inr ⟨e, c2, c3⟩
      | succ i =>
        obtain ⟨u, v, h', d⟩ := ih (i := i) (k := fun a b => k (w :: a) (w :: b)) h c3
        exact ⟨_, _, h', d.imp (fun d => ⟨c1, c2, d⟩) (fun d => ⟨c1, c2, d⟩)⟩

lemma norm_ok {S : ℝ} (S0 : 0 < S) (eS : S = (SS : ℕ)) {ws : List WI} {c : ℕ} {F : List WI → ℕ → Bool}
    (h : norm ws c F = true) {as : List ℝ} {b : ℝ}
    (b0 : 0 ≤ b) (hc : Ch S ws as b) (hb : b * S ≤ c) : ∃ ws' c', F ws' c' = true ∧ Ch S ws' as b ∧ b * S ≤ (c' : ℕ) ∧ sgs ws' as = sgs ws as := by
  obtain ⟨u, x, h, c1, c2, c3⟩ := normH_ok S0 eS h hc
  obtain ⟨v, h, d1, d2⟩ := normL_ok S0 h (by rw [Nat.cast_zero]; positivity) c1
  rw [frc_eq, bif_ble] at h
  exact ⟨v, _, h, d1, by split_ifs <;> assumption, d2.trans c3⟩

lemma mean_good (hC : C.Ok p S t L) {l : List ℝ} {m : ℕ} (hm : C.T < m) (h : (m : ℝ) / 65536 ≤ pr p l 0) : Good p t L s₁ l := by
  refine Or.inl (lt_of_lt_of_le ?_ h)
  rw [lt_div_iff₀ (by norm_num)]
  have : (C.T : ℝ) + 1 ≤ m := by exact_mod_cast hm
  linarith [hC.ht]

lemma pair_pr {p a b W R : ℝ} {r : List ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) (hW : ∀ l, W ≤ pr p l 0) (hR : R ≤ pr p r ((1 - p) * a + p * b)) :
    p * (1 - p) * R + p * W ≤ pr p (a :: -b :: r) 0 := by
  have p1 : p ≤ 1 := by linarith
  have q0 : 0 ≤ 1 - p := by linarith
  have w := hW ((a - b) :: r)
  rw [pr_cons] at w
  rw [pr_cons, pr_cons, pr_cons]
  rw [show 0 - p * a - p * -b = 0 - p * (a - b) by ring, show 0 + (1 - p) * a - p * -b = (1 - p) * a + p * b by ring,
    show 0 + (1 - p) * a + (1 - p) * -b = 0 + (1 - p) * (a - b) by ring]
  have x0 := pr_nonneg h0 p1 r (0 - p * (a - b))
  have x1 := pr_nonneg h0 p1 r (0 - p * a + (1 - p) * -b)
  generalize pr p r (0 - p * (a - b)) = X0 at *
  generalize pr p r (0 + (1 - p) * (a - b)) = X1 at *
  generalize pr p r (0 - p * a + (1 - p) * -b) = X2 at *
  generalize pr p r ((1 - p) * a + p * b) = X3 at *
  have k1 := mul_le_mul_of_nonneg_left w h0
  have k2 := mul_le_mul_of_nonneg_left hR (mul_nonneg h0 q0)
  have k3 : 0 ≤ (1 - p) * (1 - 2 * p) * X0 := mul_nonneg (mul_nonneg q0 (by linarith)) x0
  have k4 : 0 ≤ (1 - p) * p * X2 := mul_nonneg (mul_nonneg q0 h0) x1
  linarith

lemma pairN_good (hC : C.Ok p S t L) (hz : ∀ l, (fld (nth C.W 0) C.g.I₀ : ℝ) / 65536 ≤ pr p l 0) {M : ℕ → ℕ → ℕ} {r : List ℝ} (hL : LOk M p S r)
    {x y : ℕ} {a b : ℝ} (ha : (x : ℝ) ≤ a * S) (hb : (y : ℝ) ≤ b * S) (h : pairV.pairN C M x y = true) :
    Good p t L s₁ (a :: -b :: r) := by
  have S0 := hC.b.S0
  have eS := hC.b.eS
  have q1 : ((SS - C.p₂ : ℕ) : ℝ) ≤ (1 - p) * S := by rw [Nat.cast_sub hC.b.one, ← eS]; linarith [hC.b.hi]
  have q0 : 0 ≤ (1 - p) * S := mul_nonneg (by linarith [hC.half]) S0.le
  have p0 := mul_nonneg hC.p0 S0.le
  unfold pairV.pairN at h
  have h := Nat.le_of_ble_eq_true h
  set P := (SS - C.p₂) * x + C.p₁ * y with hP
  have R := hL P 0 ((1 - p) * a + p * b) (by
    have e1 : ((SS - C.p₂ : ℕ) : ℝ) * x ≤ (1 - p) * S * (a * S) := mul_le_mul q1 ha (Nat.cast_nonneg _) q0
    have e2 : (C.p₁ : ℝ) * y ≤ p * S * (b * S) := mul_le_mul hC.b.lo hb (Nat.cast_nonneg _) p0
    rw [hP, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_zero]; linarith)
  refine Or.inl (lt_of_lt_of_le ?_ (pair_pr hC.p0 hC.half hz R))
  generalize M P 0 = u at *
  generalize fld (nth C.W 0) C.g.I₀ = v at *
  generalize SS - C.p₂ = q at *
  generalize SS = N at *
  have h' : ((C.T : ℝ) + 1) * (S * S) ≤ C.p₁ * q * u + C.p₁ * S * v := by rw [eS]; exact_mod_cast h
  have e3 : (C.p₁ : ℝ) * q * u ≤ p * S * ((1 - p) * S) * u := by gcongr; exact hC.b.lo
  have e4 : (C.p₁ : ℝ) * S * v ≤ p * S * S * v := by gcongr; exact hC.b.lo
  refine lt_of_mul_lt_mul_right ?_ (by positivity : 0 ≤ 65536 * (S * S))
  calc t * (65536 * (S * S)) = t * 65536 * (S * S) := by ring
    _ < (C.T + 1) * (S * S) := by have := hC.ht; gcongr
    _ ≤ p * S * ((1 - p) * S) * u + p * S * S * v := by linarith
    _ = _ := by ring

lemma pairV_two (C : SC) (L : ℕ → ℕ → ℕ) (x y : WI) : pairV C L [x, y] =
    bif x.s then (bif y.s then false else pairV.pairN C L x.lo y.lo) else bif y.s then pairV.pairN C L y.lo x.lo else false := rfl

lemma pair_good (hC : C.Ok p S t L) (hz : ∀ l, (fld (nth C.W 0) C.g.I₀ : ℝ) / 65536 ≤ pr p l 0) {M : ℕ → ℕ → ℕ} {r : List ℝ} (hL : LOk M p S r)
    {ws : List WI} {as : List ℝ} (hb : Bd S ws as) (h : pairV C M ws = true) : Good p t L s₁ (sgs ws as ++ r) := by
  rcases ws with _ | ⟨x, _ | ⟨y, _ | ⟨u, us⟩⟩⟩
  · exact absurd h (by simp [pairV])
  · exact absurd h (by simp [pairV])
  · rcases as with _ | ⟨a, _ | ⟨a', _ | ⟨a'', as⟩⟩⟩
    · exact hb.elim
    · exact hb.2.2.2.elim
    · obtain ⟨-, x1, -, -, y1, -⟩ := hb
      rw [pairV_two] at h
      simp only [sgs, List.cons_append, List.nil_append]
      cases hx : x.s <;> cases hy : y.s <;> simp only [hx, hy, cond, Bool.false_eq_true] at h
      · rw [show sg x a = -a by simp [sg, hx], show sg y a' = a' by simp [sg, hy]]
        exact (pairN_good hC hz hL y1 x1 h).perm (List.Perm.swap _ _ _)
      · rw [show sg x a = a by simp [sg, hx], show sg y a' = -a' by simp [sg, hy]]
        exact pairN_good hC hz hL x1 y1 h
    · exact hb.2.2.2.2.2.2.elim
  · exact absurd h (by simp [pairV])

lemma Tr.ok_rev (F : LeafF) (w w₂ : ℕ) (a b d : Tr) (ys ws : List WI) (T₁ T₂ c : ℕ) : (Tr.rev w w₂ a b d).ok F ys ws T₁ T₂ c = norm ws c fun ws c =>
    (Nat.ble c w || Nat.ble (T₂ * SS) (w * w)) && d.ok F ys ws T₁ T₂ w₂ && (Nat.blt (T₂ * SS) (w₂ * w₂) ||
      frc (T₁ - (Nat.div (w * w) SS + 1)) fun T₁ => frc (T₂ - Nat.div (w₂ * w₂) SS) fun T₂ =>
        a.ok F ys (⟨true, w₂, w⟩ :: ws) T₁ T₂ w && b.ok F ys (⟨false, w₂, w⟩ :: ws) T₁ T₂ w) := rfl

/-- What a leaf check has to give. -/
def LeafF.Ok (F : LeafF) (S : ℝ) (Q : Goal) : Prop := ∀ k i j r₂ r₁ ys ws T₁ T₂ c, F k i j r₂ r₁ ys ws T₁ T₂ c = true → NH S Q ys ws T₁ T₂ c

/-- **A tree is sound if its leaves are.** -/
theorem Tr.sound {S : ℝ} (S0 : 0 < S) (eS : S = (SS : ℕ)) {F : LeafF} {Q : Goal} (hF : F.Ok S Q) (hQ : ∀ y l l', l.Perm l' → Q y l → Q y l') (T : Tr) :
    ∀ {vs ws : List WI} {T₁ T₂ c : ℕ}, T.ok F vs ws T₁ T₂ c = true → NH S Q vs ws T₁ T₂ c := by
  induction T with
  | leaf k i j r₂ r₁ =>
    intro vs ws T₁ T₂ c h y hy as b r b0 hc hb hr h1 h2
    obtain ⟨ws', c', h, d1, d2, d3⟩ := norm_ok S0 eS h b0 hc hb
    rw [← d3]
    exact hF _ _ _ _ _ _ _ _ _ _ h y hy as b r b0 d1 d2 hr h1 h2
  | halfY i u v iu iv =>
    intro vs ws T₁ T₂ c h y hy as b r b0 hc hb hr h1 h2
    obtain ⟨x, x', h, e⟩ := cutY_ok h hy
    rw [Bool.and_eq_true] at h
    rcases e with e | e
    · exact iu h.1 y e as b r b0 hc hb hr h1 h2
    · exact iv h.2 y e as b r b0 hc hb hr h1 h2
  | half i u v iu iv =>
    intro vs ws T₁ T₂ c h y hy as b r b0 hc hb hr h1 h2
    obtain ⟨ws', c', h, d1, d2, d3⟩ := norm_ok S0 eS h b0 hc hb
    obtain ⟨x, x', h, e⟩ := cut_ok h d1
    rw [Bool.and_eq_true] at h
    rw [← d3]
    rcases e with e | e
    · rw [← e.2]; exact iu h.1 y hy as b r b0 e.1 d2 hr h1 h2
    · rw [← e.2]; exact iv h.2 y hy as b r b0 e.1 d2 hr h1 h2
  | halfT u v iu iv =>
    intro vs ws T₁ T₂ c h y hy as b r b0 hc hb hr h1 h2
    change frc (Nat.div (Nat.add T₁ T₂) 2) (fun x => u.ok F vs ws T₁ x c && v.ok F vs ws x T₂ c) = true at h
    rw [frc_eq, Bool.and_eq_true] at h
    rcases le_total (sq2 r * S) (Nat.div (Nat.add T₁ T₂) 2 : ℕ) with e | e
    · exact iu h.1 y hy as b r b0 hc hb hr h1 e
    · exact iv h.2 y hy as b r b0 hc hb hr e h2
  | rev w w₂ u v d iu iv id =>
    intro vs ws T₁ T₂ c h y hy as b r b0 hc hb hr h1 h2
    rw [Tr.ok_rev] at h
    obtain ⟨ws', c', h, d1, d2, d3⟩ := norm_ok S0 eS h b0 hc hb
    simp only [Bool.and_eq_true, Bool.or_eq_true, frc_eq] at h
    obtain ⟨⟨k1, k2⟩, k3⟩ := h
    rw [← d3]
    by_cases hw : ∃ x ∈ r, (w₂ : ℝ) ≤ |x| * S
    · obtain ⟨x₀, hx₀, hx1⟩ := hw
      obtain ⟨x, r', hp, hm⟩ := exists_max_abs (List.ne_nil_of_mem hx₀)
      have xr : x ∈ r := hp.symm.subset (List.mem_cons_self)
      have x2 : (w₂ : ℝ) ≤ |x| * S := hx1.trans (mul_le_mul_of_nonneg_right (hm x₀ hx₀) S0.le)
      have xb := hr x xr
      have esq : sq2 r = x ^ 2 + sq2 r' := by rw [sq2_perm hp, sq2_cons]
      have xx : (|x| * S) * (|x| * S) = x ^ 2 * S * S := by rw [← sq_abs x]; ring
      have k3 := k3.resolve_left fun k3 => by
        have k3 : T₂ * SS < w₂ * w₂ := blt_lt k3
        have k3 : (T₂ : ℝ) * S < w₂ * w₂ := by rw [eS]; generalize SS = N at k3 ⊢; exact_mod_cast k3
        have := mul_self_le_mul_self (Nat.cast_nonneg _) x2
        have a : x ^ 2 * S * S ≤ sq2 r * S * S := by gcongr; exact sq_le_sq2 xr
        have b : sq2 r * S * S ≤ T₂ * S := by gcongr
        linarith
      have x3 : |x| * S ≤ w := by
        rcases k1 with k1 | k1
        · have : (c' : ℝ) ≤ w := by exact_mod_cast Nat.le_of_ble_eq_true k1
          exact ((mul_le_mul_of_nonneg_right xb S0.le).trans d2).trans this
        · have k1 := Nat.le_of_ble_eq_true k1
          have k1 : (T₂ : ℝ) * S ≤ w * w := by rw [eS]; generalize SS = N at k1 ⊢; exact_mod_cast k1
          have a : x ^ 2 * S * S ≤ sq2 r * S * S := by gcongr; exact sq_le_sq2 xr
          have b : sq2 r * S * S ≤ T₂ * S := by gcongr
          exact abs_le_of_sq_le_sq' (by rw [pow_two, pow_two]; linarith) (Nat.cast_nonneg _) |>.2
      have t1 : ((T₁ - (Nat.div (w * w) SS + 1) : ℕ) : ℝ) ≤ sq2 r' * S := by
        have a : x ^ 2 * S * S ≤ w * w := by rw [← xx]; exact mul_self_le_mul_self (by positivity) x3
        have e : ((w * w : ℕ) : ℝ) ≤ ((Nat.div (w * w) SS + 1 : ℕ) : ℝ) * S := by
          rw [eS]; generalize hN : SS = N; exact_mod_cast le_div_succ_mul (w * w) (b := N) (by rw [← hN]; norm_num)
        have f : x ^ 2 * S ≤ ((Nat.div (w * w) SS + 1 : ℕ) : ℝ) := le_of_mul_le_mul_right (a.trans (by rwa [Nat.cast_mul] at e)) S0
        generalize Nat.div (w * w) SS + 1 = D at f ⊢
        rcases le_total D T₁ with l | l
        · rw [Nat.cast_sub l]; rw [esq] at h1; linarith
        · rw [Nat.sub_eq_zero_of_le l, Nat.cast_zero]; exact mul_nonneg (sq2_nonneg _) S0.le
      have t2 : sq2 r' * S ≤ ((T₂ - Nat.div (w₂ * w₂) SS : ℕ) : ℝ) := by
        have a : (w₂ : ℝ) * w₂ ≤ x ^ 2 * S * S := by rw [← xx]; exact mul_self_le_mul_self (Nat.cast_nonneg _) x2
        have e : ((Nat.div (w₂ * w₂) SS : ℕ) : ℝ) * S ≤ ((w₂ * w₂ : ℕ) : ℝ) := by
          rw [eS]; generalize SS = N; exact_mod_cast Nat.div_mul_le_self (w₂ * w₂) N
        have f : ((Nat.div (w₂ * w₂) SS : ℕ) : ℝ) ≤ x ^ 2 * S := le_of_mul_le_mul_right (e.trans (by rwa [Nat.cast_mul])) S0
        generalize Nat.div (w₂ * w₂) SS = D at f ⊢
        have : (T₂ : ℝ) ≤ (T₂ - D : ℕ) + D := by exact_mod_cast le_tsub_add
        rw [esq] at h2; linarith
      have ch : ∀ s, Ch S (⟨s, w₂, w⟩ :: ws') (|x| :: as) |x| := fun s => ⟨le_rfl, x2, x3, d1.mono xb⟩
      have rr' : ∀ v ∈ r', |v| ≤ |x| := fun v hv => hm v (hp.symm.subset (List.mem_cons_of_mem _ hv))
      have mv : ∀ y : ℝ, y = x → (y :: (sgs ws' as ++ r')).Perm (sgs ws' as ++ r) := fun y hy => by
        rw [hy]; exact List.perm_middle.symm.trans (hp.symm.append_left _)
      rcases le_total 0 x with sx | sx
      · refine hQ _ _ _ (mv _ ?_) (iu k3.1 y hy _ _ r' (abs_nonneg x) (ch true) x3 rr' t1 t2)
        simp [sg, abs_of_nonneg sx]
      · refine hQ _ _ _ (mv _ ?_) (iv k3.2 y hy _ _ r' (abs_nonneg x) (ch false) x3 rr' t1 t2)
        simp [sg, abs_of_nonpos sx]
    · push Not at hw
      refine id k2 y hy as (min b (w₂ / S)) r (le_min b0 (by positivity)) (d1.mono (min_le_left _ _)) ?_ (fun v hv => le_min (hr v hv) ?_) h1 h2
      · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) S0.le).trans (le_of_eq ?_); field_simp
      · rw [le_div_iff₀ S0]; exact (hw v hv).le

/-! ### The main search -/

/-- One entry of the table at offset 0. -/
lemma ent_le (hC : C.Ok p S t L) (i : ℕ) (l : List ℝ) (hl : ∀ v ∈ l, v ^ 2 * (1 + (nth C.h i / S) ^ 2) ≤ sq2 l) :
    (fld (nth C.W i) C.g.I₀ : ℝ) / 65536 ≤ pr p l 0 := by
  have p1 : p ≤ 1 := by linarith [hC.half]
  rcases hC.tab i l.length with hW | hW
  · rw [hW, fld_zero]; simpa using pr_nonneg hC.p0 p1 l 0
  rcases (sq2_nonneg l).eq_or_lt with hs | hs
  · rw [pr_zeros p (fun w hw => eq_zero_of_sq2 hs.symm hw), ind, ite_eq_left (Set.mem_Ici.2 (le_refl (0 : ℝ))), div_le_one (by norm_num)]
    exact_mod_cast (fld_lt _ _).le
  · have ρ0 : 0 < √(sq2 l) := sqrt_pos.2 hs
    have ρ2 : √(sq2 l) ^ 2 = sq2 l := sq_sqrt hs.le
    generalize √(sq2 l) = ρ at ρ0 ρ2
    rw [pr_scaled p ρ0, zero_div]
    refine hW _ (by rw [List.length_map]) (by rw [sq2_smul, ← ρ2]; field_simp) (fun v hv => ?_) _ hC.hg 0 (by simp)
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
    have := hl u hu
    rw [mul_pow, mul_assoc, inv_pow, inv_mul_le_iff₀ (by positivity), ρ2, mul_one]; exact this

lemma within_ok {S : ℝ} {ws : List WI} : ∀ {vs : List WI} {as : List ℝ} {b : ℝ}, within ws vs = true → Ch S ws as b → Ch S vs as b ∧ sgs vs as = sgs ws as := by
  induction ws with
  | nil =>
    intro vs as b h c
    cases vs with
    | nil => exact ⟨c, rfl⟩
    | cons => exact absurd h Bool.false_ne_true
  | cons w ws ih =>
    intro vs as b h c
    cases vs with
    | nil => exact absurd h Bool.false_ne_true
    | cons v vs =>
      cases as with
      | nil => exact c.elim
      | cons a as =>
        obtain ⟨c1, c2, c3, c4⟩ := c
        change ((Bool.rec (motive := fun _ => Bool) (!v.s) v.s w.s) && Nat.ble v.lo w.lo && Nat.ble w.hi v.hi && within ws vs) = true at h
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
        obtain ⟨d1, d2⟩ := ih h4 c4
        have e : v.s = w.s := by
          generalize v.s = x at h1 ⊢
          generalize w.s = y at h1 ⊢
          cases x <;> cases y <;> simp_all
        have h2 : (v.lo : ℝ) ≤ w.lo := by exact_mod_cast Nat.le_of_ble_eq_true h2
        have h3 : (w.hi : ℝ) ≤ v.hi := by exact_mod_cast Nat.le_of_ble_eq_true h3
        exact ⟨⟨c1, h2.trans c2, c3.trans h3, d1⟩, by simp only [sgs, sg, e, d2]⟩

lemma pick_ok {α : Type} {l : List α} : ∀ {k : ℕ} {f : α → Bool}, pick l k f = true → ∃ a ∈ l, f a = true := by
  induction l with
  | nil => intro k f h; exact absurd h Bool.false_ne_true
  | cons a l ih =>
    intro k f h
    cases k with
    | zero => exact ⟨a, List.mem_cons_self, h⟩
    | succ k => obtain ⟨b, hb, h⟩ := ih (k := k) h; exact ⟨b, List.mem_cons_of_mem _ hb, h⟩

/-- The triple constant of the search is one of the box, and the bias is at most `1/3`; or the search uses neither the triple zone nor the three rule. -/
def SC.S1 (C : SC) (p s₁ : ℝ) : Prop := C.s₁ = 0 ∨ (C.s₁ : ℝ) / 65536 ≤ s₁ ∧ p ≤ 1 / 3

/-- The node is proved: for every bias of the box. -/
def SC.Cl (C : SC) (n : Nd) : Prop := ∀ p S t L s₁, C.Ok p S t L → C.S1 p s₁ → NH S (fun _ l => Good p t L s₁ l) [] n.ws n.T₁ n.T₂ n.c

/-- Row 0 at offset 0, valid for every list. -/
def SC.Zero (C : SC) (p : ℝ) : Prop := ∀ l, (fld (nth C.W 0) C.g.I₀ : ℝ) / 65536 ≤ pr p l 0

lemma sqH_le {S : ℝ} {ws : List WI} : ∀ {as : List ℝ}, Bd S ws as → sq2 (sgs ws as) * (S * S) ≤ sqH ws := by
  induction ws with
  | nil => intro as h; cases as with
    | nil => simp [sgs, sqH, sq2]
    | cons => exact h.elim
  | cons w ws ih => intro as h; cases as with
    | nil => exact h.elim
    | cons a as =>
      obtain ⟨a0, a1, a2, a3⟩ := h
      have e : sg w a ^ 2 = a ^ 2 := by unfold sg; cases w.s <;> simp
      change sq2 (sg w a :: sgs ws as) * (S * S) ≤ ((w.hi * w.hi + sqH ws : ℕ) : ℝ)
      have h0 : 0 ≤ a * S := le_trans (Nat.cast_nonneg _) a1
      rw [sq2_cons, e, Nat.cast_add, Nat.cast_mul]
      nlinarith [ih a3, mul_self_le_mul_self h0 a2]

lemma trip_ok (S0 : 0 < S) (eS : S = (SS : ℕ)) (hs : C.S1 p s₁) {T₂ i j k : ℕ} {ws : List WI} {as r : List ℝ} (h : C.trip T₂ i j k ws = true) (hb : Bd S ws as)
    (h2 : sq2 r * S ≤ T₂) : Good p t L s₁ (sgs ws as ++ r) := by
  unfold SC.trip at h
  rw [Bool.and_eq_true] at h
  obtain ⟨s0, h⟩ := h
  have s0 : 0 < C.s₁ := blt_lt s0
  have hs := (hs.resolve_left (by omega)).1
  obtain ⟨u, us, a, as₁, h, -, a1, b1, e1⟩ := pull_ok h hb
  obtain ⟨v, vs, b, as₂, h, -, a2, b2, e2⟩ := pull_ok h b1
  obtain ⟨w, ws', c, as₃, h, -, a3, b3, e3⟩ := pull_ok h b2
  rw [frc_eq] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨s1, s2⟩, s3⟩, p1⟩, p2⟩, p3⟩, h⟩ := h
  have pos : ∀ {x : ℕ} {a : ℝ}, Nat.blt 0 x = true → (x : ℝ) ≤ a * S → 0 < a := fun h g => by
    have : (0 : ℝ) < _ := Nat.cast_pos.2 (blt_lt h)
    exact pos_of_mul_pos_left (this.trans_le g) S0.le
  have a0 := pos p1 a1
  have b0 := pos p2 a2
  have c0 := pos p3 a3
  rw [show sg u a = -a by simp [sg, s1]] at e1
  rw [show sg v b = -b by simp [sg, s2]] at e2
  rw [show sg w c = -c by simp [sg, s3]] at e3
  refine Or.inr (Or.inr ⟨-a, -b, -c, sgs ws' as₃ ++ r, ?_, by linarith, by linarith, by linarith, ?_⟩)
  · exact ((e1.trans ((e2.trans (e3.cons _)).cons _)).append_right r)
  have h := Nat.le_of_ble_eq_true h
  have h : ((T₂ * SS + sqH ws') * 65536 : ℕ) ≤ C.s₁ * ((u.lo + (v.lo + w.lo)) * (u.lo + (v.lo + w.lo))) := h
  have h : ((T₂ : ℝ) * S + sqH ws') * 65536 ≤ C.s₁ * ((u.lo + (v.lo + w.lo)) * (u.lo + (v.lo + w.lo))) := by
    rw [eS]; generalize SS = N at h ⊢; exact_mod_cast h
  have q := sqH_le b3
  have f : sq2 (sgs ws' as₃ ++ r) = sq2 (sgs ws' as₃) + sq2 r := by simp [sq2]
  have l0 : (0 : ℝ) ≤ u.lo + (v.lo + w.lo) := by positivity
  have k := mul_self_le_mul_self l0 (show (u.lo : ℝ) + (v.lo + w.lo) ≤ (a + b + c) * S by linarith)
  have k2 : (C.s₁ : ℝ) * ((u.lo + (v.lo + w.lo)) * (u.lo + (v.lo + w.lo))) ≤ 65536 * s₁ * (((a + b + c) * S) * ((a + b + c) * S)) := by
    rw [div_le_iff₀ (by norm_num)] at hs
    exact mul_le_mul (by linarith) k (by positivity) (le_trans (Nat.cast_nonneg C.s₁) (by linarith))
  have k3 : sq2 r * (S * S) ≤ T₂ * S := by have := mul_le_mul_of_nonneg_right h2 S0.le; linarith
  rw [f]
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < S * S * 65536)
  calc (sq2 (sgs ws' as₃) + sq2 r) * (S * S * 65536) = (sq2 (sgs ws' as₃) * (S * S) + sq2 r * (S * S)) * 65536 := by ring
    _ ≤ ((T₂ : ℝ) * S + sqH ws') * 65536 := by linarith
    _ ≤ _ := h
    _ ≤ _ := k2
    _ = _ := by ring

lemma val_le {q₁ q₂ : ℕ} (hb : Bias4 C.p₁ C.p₂ q₁ q₂ p S) {M : ℕ → ℕ → ℕ} {r : List ℝ} (hL : LOk M p S r) {a h : ℕ} {A H : ℝ} (h1 : (a : ℝ) ≤ A * S) (h2 : H * S ≤ h) :
    (C.val M q₁ q₂ a h : ℝ) / 65536 ≤ pr p r (A - p * (A + H)) := by
  have S0 := hb.b.S0
  have g0 : (0 : ℝ) ≤ q₁ := Nat.cast_nonneg _
  have g1 : (0 : ℝ) ≤ q₂ := Nat.cast_nonneg _
  have g2 : (0 : ℝ) ≤ C.p₁ := Nat.cast_nonneg _
  have g3 : (0 : ℝ) ≤ C.p₂ := Nat.cast_nonneg _
  have m0 := mul_le_mul_of_nonneg_left h1 g0
  have m1 := mul_le_mul_of_nonneg_left h1 g1
  have m2 := mul_le_mul_of_nonneg_left h2 g2
  have m3 := mul_le_mul_of_nonneg_left h2 g3
  have e := ev_le hb hL (ws := []) (as := []) trivial (q₁ * a) (C.p₁ * h) (q₂ * a) (C.p₂ * h) (A * S) ((A + H) * S)
    (by rw [Nat.cast_mul, Nat.cast_mul]; rw [hb.q1] at m0 ⊢; linarith)
    (by rw [Nat.cast_mul, Nat.cast_mul]; rw [hb.q2] at m1 ⊢; linarith)
  rw [show (A * S - p * ((A + H) * S)) / S = A - p * (A + H) by field_simp] at e
  exact e

lemma three_ok (hC : C.Ok p S t L) (hs : C.S1 p s₁) (hz : ∀ l, (fld (nth C.W 0) C.g.I₀ : ℝ) / 65536 ≤ pr p l 0) {q₁ q₂ : ℕ} (hb4 : Bias4 C.p₁ C.p₂ q₁ q₂ p S)
    {M : ℕ → ℕ → ℕ} {r : List ℝ} (hL : LOk M p S r) {ws : List WI} {as : List ℝ} (hb : Bd S ws as) (h : C.three M q₁ q₂ ws = true) :
    Good p t L s₁ (sgs ws as ++ r) := by
  rcases ws with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨u, us⟩⟩⟩⟩
  · exact absurd h (by simp [SC.three])
  · exact absurd h (by simp [SC.three])
  · exact absurd h (by simp [SC.three])
  · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, as⟩⟩⟩⟩
    · exact hb.elim
    · exact hb.2.2.2.elim
    · exact hb.2.2.2.2.2.2.elim
    · obtain ⟨a0, a1, a2, b0, b1, b2, c0, c1, c2, -⟩ := hb
      unfold SC.three at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨x1, y1⟩, z1⟩, s0⟩, p0⟩, h⟩ := h
      have s0 : 0 < C.s₁ := blt_lt s0
      have p3 := (hs.resolve_left (by omega)).2
      have p0 : (0 : ℝ) < C.p₁ := Nat.cast_pos.2 (blt_lt p0)
      have S0 := hC.b.S0
      have eS := hC.b.eS
      have lo := hC.b.lo
      have pp : 0 < p := pos_of_mul_pos_left (p0.trans_le lo) S0.le
      have q0 : 0 < 1 - p := by linarith
      have q2 : (q₂ : ℝ) ≤ (1 - p) * S := by rw [hb4.q2]; linarith [hC.b.hi]
      have v3 := val_le hb4 hL (a := x.lo + y.lo + z.lo) (h := 0) (A := a + b + c) (H := 0) (by push_cast; linarith) (by simp)
      have vz := val_le hb4 hL (a := x.lo + y.lo) (h := z.hi) (A := a + b) (H := c) (by push_cast; linarith) c2
      have vy := val_le hb4 hL (a := x.lo + z.lo) (h := y.hi) (A := a + c) (H := b) (by push_cast; linarith) b2
      have vx := val_le hb4 hL (a := y.lo + z.lo) (h := x.hi) (A := b + c) (H := a) (by push_cast; linarith) a2
      rw [add_zero] at v3
      rw [show a + c + b = a + b + c by ring] at vy
      rw [show b + c + a = a + b + c by ring] at vx
      have k := three_pr pp p3 hz a0 b0 c0 v3 (add_le_add (add_le_add vz vy) vx)
      have h := Nat.le_of_ble_eq_true h
      have e : sgs [x, y, z] [a, b, c] ++ r = a :: b :: c :: r := by simp [sgs, sg, x1, y1, z1]
      rw [e]
      refine Or.inl (lt_of_lt_of_le ?_ k)
      generalize C.val M q₁ q₂ (x.lo + y.lo + z.lo) 0 = u3 at *
      generalize C.val M q₁ q₂ (x.lo + y.lo) z.hi = uz at *
      generalize C.val M q₁ q₂ (x.lo + z.lo) y.hi = uy at *
      generalize C.val M q₁ q₂ (y.lo + z.lo) x.hi = ux at *
      generalize fld (nth C.W 0) C.g.I₀ = v at *
      have ht := hC.ht
      have h : ((C.T : ℝ) + 1) * (S * S * S) ≤ C.p₁ * C.p₁ * C.p₁ * u3 + C.p₁ * C.p₁ * q₂ * (uz + uy + ux) + C.p₁ * (q₂ * q₂) * (2 * v) := by
        rw [eS]; generalize SS = N at h ⊢; exact_mod_cast h
      have pS : 0 < p * S := by positivity
      have qS : 0 < (1 - p) * S := by positivity
      have g2 : (0 : ℝ) ≤ q₂ := Nat.cast_nonneg _
      have k1 : (C.p₁ : ℝ) * C.p₁ * C.p₁ * u3 ≤ p * S * (p * S) * (p * S) * u3 := by gcongr
      have k2 : (C.p₁ : ℝ) * C.p₁ * q₂ * (uz + uy + ux) ≤ p * S * (p * S) * ((1 - p) * S) * (uz + uy + ux) := by gcongr
      have k3 : (C.p₁ : ℝ) * (q₂ * q₂) * (2 * v) ≤ p * S * ((1 - p) * S * ((1 - p) * S)) * (2 * v) := by gcongr
      refine lt_of_mul_lt_mul_right ?_ (by positivity : 0 ≤ 65536 * (S * S * S))
      calc t * (65536 * (S * S * S)) = t * 65536 * (S * S * S) := by ring
        _ < (C.T + 1) * (S * S * S) := by gcongr
        _ ≤ p * S * (p * S) * (p * S) * u3 + p * S * (p * S) * ((1 - p) * S) * (uz + uy + ux) + p * S * ((1 - p) * S * ((1 - p) * S)) * (2 * v) := by linarith
        _ = _ := by ring
    · exact hb.2.2.2.2.2.2.2.2.2.elim
  · exact absurd h (by simp [SC.three])

lemma SC.leaf_ok (hC : C.Ok p S t L) (hs : C.S1 p s₁) (hz : C.Zero p) {N : List Nd} (hN : ∀ n ∈ N, C.Cl n) {q₁ q₂ : ℕ} (e1 : q₁ = SS - C.p₁) (e2 : q₂ = SS - C.p₂) :
    (C.leaf N q₁ q₂).Ok S (fun _ l => Good p t L s₁ l) := by
  intro k i j r₂ r₁ ys ws T₁ T₂ c h y hy as b r b0 hc hb hr h1 h2
  have S0 := hC.b.S0
  have p1 : p ≤ 1 := by linarith [hC.half]
  have hb4 : Bias4 C.p₁ C.p₂ q₁ q₂ p S := ⟨hC.b, hC.p0, p1, e1, e2⟩
  have lk : ∀ {f : (ℕ → ℕ → ℕ) → Bool}, (parOK (nth C.h j) T₁ T₂ c r₂ r₁ && frc (nth C.W j) fun w => f (look C.g w r₂ r₁)) = true →
      ∃ M, LOk M p S r ∧ f M = true := fun {f} h => by
    rw [Bool.and_eq_true, frc_eq] at h
    exact ⟨_, look_le hC h.1 h1 h2 fun v hv => (mul_le_mul_of_nonneg_right (hr v hv) S0.le).trans hb, h.2⟩
  rcases k with _ | _ | _ | _ | _ | _ | k
  · obtain ⟨M, lk, h⟩ := lk (f := fun L => Nat.blt C.T (ev L C.p₁ C.p₂ q₁ q₂ ws 0 0 0 0)) h
    have := ev_le hb4 lk (hc.bd b0) 0 0 0 0 0 0 (by simp) (by simp)
    rw [show ((0 : ℝ) - p * 0) / S = 0 by simp] at this
    exact mean_good hC (blt_lt h) this
  · obtain ⟨M, lk, h⟩ := lk (f := fun L => pull ws i fun v ws => v.s && Nat.blt 0 v.lo && frc (Nat.mul q₁ v.lo) fun P => frc (Nat.mul q₂ v.lo) fun P' =>
      Nat.ble 65536 (Nat.add (ev L C.p₁ C.p₂ q₁ q₂ ws P 0 P' 0) C.L₁)) h
    obtain ⟨v, us, a, as', h', a0, a1, a2, a3⟩ := pull_ok h (hc.bd b0)
    rw [frc_eq, frc_eq] at h'
    simp only [Bool.and_eq_true] at h'
    obtain ⟨⟨s1, s2⟩, s3⟩ := h'
    have s2 : 0 < v.lo := blt_lt s2
    have s3 := Nat.le_of_ble_eq_true s3
    have apos : 0 < a := by
      have : (0 : ℝ) < v.lo := by exact_mod_cast s2
      exact pos_of_mul_pos_left (this.trans_le a1) S0.le
    rw [show sg v a = a by simp [sg, s1]] at a3
    refine Or.inr (Or.inl ⟨a, sgs us as' ++ r, (a3.append_right r), apos, ?_⟩)
    have g0 : (0 : ℝ) ≤ S - C.p₁ := by rw [← hb4.q1]; exact Nat.cast_nonneg _
    have g0' : (0 : ℝ) ≤ S - C.p₂ := by rw [← hb4.q2]; exact Nat.cast_nonneg _
    have e := ev_le hb4 lk a2 (q₁ * v.lo) 0 (q₂ * v.lo) 0 (a * S) (a * S)
      (by rw [Nat.cast_mul, Nat.cast_zero, hb4.q1]; have := mul_le_mul_of_nonneg_left a1 g0; linarith)
      (by rw [Nat.cast_mul, Nat.cast_zero, hb4.q2]; have := mul_le_mul_of_nonneg_left a1 g0'; linarith)
    rw [show (a * S - p * (a * S)) / S = (1 - p) * a by field_simp] at e
    refine le_trans ?_ e
    have s3' : (65536 : ℝ) ≤ (ev M C.p₁ C.p₂ q₁ q₂ us (q₁ * v.lo) 0 (q₂ * v.lo) 0 : ℕ) + C.L₁ := by exact_mod_cast s3
    have := hC.hL
    rw [le_div_iff₀ (by norm_num)]
    rw [div_le_iff₀ (by norm_num)] at this
    linarith
  · obtain ⟨M, lk, h⟩ := lk (f := fun L => pairV C L ws) h
    exact pair_good hC hz lk (hc.bd b0) h
  · obtain ⟨n, hn, h⟩ := pick_ok (l := N) (k := i) (f := fun n => within ws n.ws && Nat.ble n.T₁ T₁ && Nat.ble T₂ n.T₂ && Nat.ble c n.c) h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨w1, w2⟩, w3⟩, w4⟩ := h
    obtain ⟨d1, d2⟩ := within_ok w1 hc
    have w2 : (n.T₁ : ℝ) ≤ T₁ := by exact_mod_cast Nat.le_of_ble_eq_true w2
    have w3 : (T₂ : ℝ) ≤ n.T₂ := by exact_mod_cast Nat.le_of_ble_eq_true w3
    have w4 : (c : ℝ) ≤ n.c := by exact_mod_cast Nat.le_of_ble_eq_true w4
    change Good p t L s₁ (sgs ws as ++ r)
    rw [← d2]
    exact hN n hn p S t L s₁ hC hs [] trivial as b r b0 d1 (hb.trans w4) hr (w2.trans h1) (h2.trans w3)
  · exact trip_ok S0 hC.b.eS hs h (hc.bd b0) h2
  · obtain ⟨M, lk, h⟩ := lk (f := fun L => C.three L q₁ q₂ ws) h
    exact three_ok hC hs hz hb4 lk (hc.bd b0) h
  · exact absurd h Bool.false_ne_true

lemma SC.Ok.zero (hC : C.Ok p S t L) (h3 : nth C.h 0 = 0) : C.Zero p := fun l => ent_le hC 0 l fun v hv => by
  rw [h3]; simpa using sq_le_sq2 hv

/-- **A run of the checker proves its node**, given the nodes it refers to. -/
theorem SC.run_ok {C : SC} {N : List Nd} {a : Tr} {n : Nd} (h0 : nth C.h 0 = 0) (hN : ∀ n ∈ N, C.Cl n) (h : C.run N a n = true) : C.Cl n := by
  intro p S t L s₁ hC hs
  unfold SC.run at h
  simp only [frc_eq] at h
  exact Tr.sound hC.b.S0 hC.b.eS (SC.leaf_ok hC hs (hC.zero h0) hN rfl rfl) (fun _ _ _ e g => g.perm e) a h

/-! ### The root -/

lemma Good.of_smul {p t L s₁ c : ℝ} (hc : 0 < c) {l : List ℝ} (h : Good p t L s₁ (l.map (c * ·))) : Good p t L s₁ l := by
  have inv : ∀ {m : List ℝ}, (l.map (c * ·)).Perm m → l.Perm (m.map (c⁻¹ * ·)) := fun {m} hm => by
    have := hm.map (c⁻¹ * ·)
    rw [List.map_map] at this
    have e : (fun x => c⁻¹ * x) ∘ (fun x => c * x) = id := by funext x; simp [hc.ne']
    rwa [e, List.map_id] at this
  have c' := inv_pos.2 hc
  rcases h with h | ⟨w, r, h, h1, h2⟩ | ⟨a, b, d, r, h, h1, h2, h3, h4⟩
  · left; have := pr_smul p hc l 0; rw [mul_zero] at this; rwa [← this]
  · refine Or.inr (Or.inl ⟨c⁻¹ * w, _, inv h, by positivity, ?_⟩)
    rw [show (1 - p) * (c⁻¹ * w) = c⁻¹ * ((1 - p) * w) by ring, pr_smul p c']; exact h2
  · refine Or.inr (Or.inr ⟨c⁻¹ * a, c⁻¹ * b, c⁻¹ * d, _, inv h, mul_neg_of_pos_of_neg c' h1, mul_neg_of_pos_of_neg c' h2,
      mul_neg_of_pos_of_neg c' h3, ?_⟩)
    rw [sq2_smul, show s₁ * (c⁻¹ * a + c⁻¹ * b + c⁻¹ * d) ^ 2 = c⁻¹ ^ 2 * (s₁ * (a + b + d) ^ 2) by ring]
    gcongr

/-- **Soundness of the search**, from the two first nodes. -/
theorem SC.sound_of (hC : C.Ok p S t L) (hs : C.S1 p s₁) {m j : ℕ} (h : C.top m j = true) (h4 : C.Cl (root true m)) (h5 : C.Cl (root false m)) (l : List ℝ) : Good p t L s₁ l := by
  have S0 := hC.b.S0
  have eS := hC.b.eS
  unfold SC.top at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h1 : C.T < fld (nth C.W j) C.g.I₀ := blt_lt h1
  have h2 := Nat.le_of_ble_eq_true h2
  have h3 := Nat.eq_of_beq_eq_true h3
  have h2 : (nth C.h j : ℝ) * nth C.h j ≤ m * (S * S) := by rw [eS]; generalize SS = N at h2 ⊢; exact_mod_cast h2
  by_cases hl0 : ∀ v ∈ l, v = 0
  · refine mean_good hC h1 (ent_le hC j l fun v hv => ?_)
    rw [hl0 v hv]; simpa using sq2_nonneg l
  push Not at hl0
  obtain ⟨x₀, hx₀, x0⟩ := hl0
  obtain ⟨x, r, hp, hm⟩ := exists_max_abs (List.ne_nil_of_mem hx₀)
  have xp : 0 < |x| := (abs_pos.2 x0).trans_le (hm x₀ hx₀)
  by_cases big : sq2 r ≤ m * x ^ 2
  · refine Good.of_smul (inv_pos.2 xp) (Good.perm ?_ (hp.symm.map _))
    rw [List.map_cons]
    have r1 : ∀ v ∈ r.map (|x|⁻¹ * ·), |v| ≤ 1 := fun v hv => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
      rw [abs_mul, abs_inv, abs_abs, inv_mul_le_iff₀ xp, mul_one]; exact hm u (hp.symm.subset (List.mem_cons_of_mem _ hu))
    have t2 : sq2 (r.map (|x|⁻¹ * ·)) * S ≤ (m * SS : ℕ) := by
      rw [sq2_smul, Nat.cast_mul, ← eS, inv_pow, sq_abs]
      gcongr
      rw [inv_mul_le_iff₀ (by rw [← sq_abs]; positivity)]; linarith
    have t1 : ((0 : ℕ) : ℝ) ≤ sq2 (r.map (|x|⁻¹ * ·)) * S := by rw [Nat.cast_zero]; exact mul_nonneg (sq2_nonneg _) S0.le
    have ch : ∀ s, Ch S [⟨s, SS, SS⟩] [1] 1 := fun s => ⟨le_rfl, by rw [one_mul, eS], by rw [one_mul, eS], le_rfl⟩
    have one : (1 : ℝ) * S ≤ (SS : ℕ) := by rw [one_mul, eS]
    rcases le_total 0 x with sx | sx
    · have g := h4 p S t L s₁ hC hs [] trivial [1] 1 _ zero_le_one (ch true) one r1 t1 t2
      have e : |x|⁻¹ * x = 1 := by rw [abs_of_nonneg sx] at xp ⊢; exact inv_mul_cancel₀ xp.ne'
      rw [e]; exact g
    · have g := h5 p S t L s₁ hC hs [] trivial [1] 1 _ zero_le_one (ch false) one r1 t1 t2
      have xn : x ≠ 0 := fun h => by rw [h, abs_zero] at xp; exact lt_irrefl _ xp
      have e : |x|⁻¹ * x = -1 := by rw [abs_of_nonpos sx]; field_simp
      rw [e]; exact g
  · refine mean_good hC h1 (ent_le hC j l fun v hv => ?_)
    have e : sq2 l = x ^ 2 + sq2 r := by rw [sq2_perm hp, sq2_cons]
    have v2 : v ^ 2 ≤ x ^ 2 := sq_le_sq.2 (hm v hv)
    have hj : ((nth C.h j : ℝ) / S) ^ 2 ≤ m := by rw [div_pow, div_le_iff₀ (by positivity)]; linarith
    calc v ^ 2 * (1 + (nth C.h j / S) ^ 2) ≤ x ^ 2 * (1 + m) := by gcongr
      _ ≤ sq2 l := by rw [e]; linarith [not_le.1 big]

/-- The search with nothing proved elsewhere. -/
theorem SC.sound (hC : C.Ok p S t L) (hs : C.S1 p s₁) {m j : ℕ} {a b : Tr} (h : C.ok m j a b = true) (l : List ℝ) : Good p t L s₁ l := by
  unfold SC.ok at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h0 : nth C.h 0 = 0 := by unfold SC.top at h1; rw [Bool.and_eq_true] at h1; exact Nat.eq_of_beq_eq_true h1.2
  exact SC.sound_of hC hs h1 (SC.run_ok h0 (by simp) h2) (SC.run_ok h0 (by simp) h3) l

end

end KSums
