import KSums.Table

/-!
# Soundness of the table checker
-/

namespace KSums

open Real

/-- `S = 2 ^ 40`, as a proposition that arithmetic tactics do not look into. -/
def IsS (S : ℝ) : Prop := S * S = 2 ^ 80

/-- The rest `t` after a largest weight of size `m`: its probability at `z₀ - κ m`, from the row `w` at a shifted column.
-/
lemma rest_val {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {g : Grid} (hg : g.I₀ ≤ g.I₁) (hG : 0 < g.G) {n : ℕ} {Q : ℝ} {w : ℕ} (hw : TabVal p g n Q w)
    {c : Cell} {S : ℝ} (hS : 0 < S) (hS2 : IsS S) (hc : c.Real S) {t : List ℝ} {m : ℝ} (m0 : 0 < m) (m1 : m ≤ 1)
    (ht : sq2 t = 1 - m ^ 2) (hm : ∀ v ∈ t, |v| ≤ m) (hn : t.length ≤ n) (hQ : Q ≤ 1 ∨ Q ≤ (c.h₀ / S) ^ 2) (Q0 : 0 ≤ Q)
    (b0 : m ^ 2 * (1 + (c.h₀ / S) ^ 2) ≤ 1) (b1 : 1 ≤ m ^ 2 * (1 + (c.h₁ / S) ^ 2)) {y y' P M : ℕ} {z₀ κ : ℝ}
    (hz : (0 ≤ z₀ ∧ (P : ℝ) = z₀ * g.G * c.al * S ∧ M = 0 ∧ (y : ℝ) - y' ≤ z₀ * g.G * c.be - κ * g.G * S) ∨
      (z₀ ≤ 0 ∧ (M : ℝ) = -z₀ * g.G * c.ga * S ∧ P = 0 ∧ (y : ℝ) - y' ≤ z₀ * g.G * c.de - κ * g.G * S)) :
    (shft g w c.xl c.xh P M y y' : ℝ) / 65536 ≤ pr p t (z₀ - κ * m) := by
  have G0 : (0 : ℝ) < g.G := by exact_mod_cast hG
  have be0 : (0 : ℝ) ≤ (c.be : ℝ) / S := by positivity
  have al0 : (0 : ℝ) ≤ (c.al : ℝ) / S := by positivity
  rcases m1.eq_or_lt with e1 | lt
  · -- the only weight
    have hz0 : ∀ v ∈ t, v = 0 := fun v hv => eq_zero_of_sq2 (by rw [ht, e1]; ring) hv
    have hx : c.xh = 0 := by
      by_contra hx
      have := hc.xh hx
      have h0 : (c.h₀ : ℝ) / S = 0 := by rw [e1] at b0; nlinarith [sq_nonneg ((c.h₀ : ℝ) / S)]
      rw [h0] at this; linarith
    rw [pr_zeros p hz0, shft_eq, ite_eq_left (c := c.xh = 0) hx]
    split_ifs with hb
    · have hb' : (y' : ℝ) ≤ y := by exact_mod_cast hb
      have pos : 0 ≤ z₀ - κ * m := by
        have be1 : (c.be : ℝ) ≤ S := by
          have : ((c.be : ℝ) / S) ^ 2 ≤ 1 := by nlinarith [hc.low, sq_nonneg ((c.al : ℝ) / S)]
          have := (abs_le_of_sq_le_sq' (a := (c.be : ℝ) / S) (b := 1) (by rw [one_pow]; exact this) zero_le_one).2
          rwa [div_le_one hS] at this
        have de1 : (c.de : ℝ) = S := by have := hc.inf hx; rwa [div_eq_one_iff_eq hS.ne'] at this
        rw [e1, mul_one]
        have GS : 0 < (g.G : ℝ) * S := by positivity
        have : 0 ≤ (z₀ - κ) * (g.G * S) := by
          rcases hz with ⟨h1, _, _, h4⟩ | ⟨h1, _, _, h4⟩
          · have := mul_le_mul_of_nonneg_left be1 (mul_nonneg h1 G0.le); nlinarith
          · rw [de1] at h4; nlinarith
        exact nonneg_of_mul_nonneg_left this GS
      have : ind (Set.Ici 0) (z₀ - κ * m) = 1 := by rw [ind]; exact ite_eq_left (Set.mem_Ici.2 pos)
      rw [this, div_le_one (by norm_num)]
      have : pm g w (P + (y - y') * c.xl) M 80 < 65536 := by
        unfold pm; split_ifs
        · rw [up_eq]; exact fld_lt _ _
        · rw [dn_eq]; split_ifs
          · exact fld_lt _ _
          · norm_num
      exact_mod_cast this.le
    · have : 0 ≤ ind (Set.Ici 0) (z₀ - κ * m) := by unfold ind; split_ifs <;> norm_num
      simpa using this
  -- the normalised rest
  have m2 : 0 < 1 - m ^ 2 := by nlinarith
  set R := √(1 - m ^ 2) with hR
  have R0 : 0 < R := sqrt_pos.2 m2
  have R2 : R ^ 2 = 1 - m ^ 2 := sq_sqrt m2.le
  set X := m / R with hX
  set Y := 1 / R with hY
  have X0 : 0 < X := by positivity
  have Y0 : 0 < Y := by positivity
  have eXY : Y ^ 2 = 1 + X ^ 2 := by rw [hX, hY, div_pow, div_pow, R2]; field_simp; ring
  have eX2 : X ^ 2 * (1 - m ^ 2) = m ^ 2 := by rw [hX, div_pow, R2]; field_simp
  have x0 : (c.xl : ℝ) / S ≤ X := by
    have h1 : 1 ≤ X ^ 2 * (c.h₁ / S) ^ 2 := by
      have : (1 - m ^ 2) * 1 ≤ (1 - m ^ 2) * (X ^ 2 * (c.h₁ / S) ^ 2) := by nlinarith
      exact le_of_mul_le_mul_left this m2
    have h2 : 1 ≤ X * (c.h₁ / S) := by
      have := (abs_le_of_sq_le_sq' (a := 1) (b := X * (c.h₁ / S)) (by rw [mul_pow]; simpa using h1) (by have := hc.h1; positivity)).2
      exact this
    exact le_of_mul_le_mul_right (hc.xl.trans h2) hc.h1
  have x1 : c.xh ≠ 0 → X ≤ (c.xh : ℝ) / S := fun hx => by
    have h1 : X ^ 2 * (c.h₀ / S) ^ 2 ≤ 1 := by
      have : (1 - m ^ 2) * (X ^ 2 * (c.h₀ / S) ^ 2) ≤ (1 - m ^ 2) * 1 := by nlinarith
      exact le_of_mul_le_mul_left this m2
    have h3 := hc.xh hx
    have h0 : 0 < (c.h₀ : ℝ) / S := by
      rcases (by positivity : 0 ≤ (c.h₀ : ℝ) / S).eq_or_lt with h | h
      · rw [← h] at h3; linarith
      · exact h
    have h2 : X * (c.h₀ / S) ≤ 1 := (abs_le_of_sq_le_sq' (by rw [mul_pow]; simpa using h1) zero_le_one).2
    exact le_of_mul_le_mul_right (h2.trans h3) h0
  have sc : pr p t (z₀ - κ * m) = pr p (t.map (1 / R * ·)) (z₀ * Y - κ * X) := by
    rw [← pr_smul p (c := 1 / R) (by positivity) t (z₀ - κ * m), hX, hY]; congr 1; field_simp
  rw [sc]
  have sq : sq2 (t.map (1 / R * ·)) = 1 := by rw [sq2_smul, ht, div_pow, R2]; field_simp
  have cap : ∀ v ∈ t.map (1 / R * ·), v ^ 2 * Q ≤ 1 := by
    intro v hv
    rcases hQ with hQ | hQ
    · have := sq_le_sq2 hv; rw [sq] at this; nlinarith [sq_nonneg v]
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
      have h1 : u ^ 2 ≤ m ^ 2 := by rw [← sq_abs u]; have := hm u hu; gcongr
      have h2 : (1 / R * u) ^ 2 * Q * (1 - m ^ 2) ≤ 1 * (1 - m ^ 2) := by
        rw [mul_pow, div_pow, R2]
        have : 1 ^ 2 / (1 - m ^ 2) * u ^ 2 * Q * (1 - m ^ 2) = u ^ 2 * Q := by field_simp
        rw [this]
        calc u ^ 2 * Q ≤ m ^ 2 * (c.h₀ / S) ^ 2 := by gcongr
          _ ≤ _ := by linarith
      exact le_of_mul_le_mul_right h2 m2
  have key := hw (t.map (1 / R * ·)) (by simpa using hn) sq cap
  refine shft_le key hg (fun z => pr_nonneg hp0 hp1 _ z) hS hS2 x0 x1 fun _ => ?_
  have SS0 : (0 : ℝ) < S * S := by positivity
  have mulX : ∀ r : ℝ, (y : ℝ) - y' ≤ r → ((y : ℝ) - y') / S * X ≤ r / S * X := fun r h => by gcongr
  rw [← show S * S = 2 ^ 80 from hS2]
  rcases hz with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · have l := lin_lower (x := X) hc.low Y0.le eXY
    refine (add_le_add_right (mulX _ h4) _).trans ?_
    rw [h2, h3]
    have : (z₀ * g.G * c.al * S - ((0 : ℕ) : ℝ)) / (S * S) + (z₀ * g.G * c.be - κ * g.G * S) / S * X
        = (z₀ * (c.al / S + c.be / S * X) - κ * X) * g.G := by push_cast; field_simp; ring
    rw [this]; gcongr
  · have u : Y ≤ (c.ga : ℝ) / S + c.de / S * X := by
      by_cases hx : c.xh = 0
      · have d1 := hc.inf hx
        have f0 := hc.f0
        rw [d1, one_mul] at f0 ⊢
        exact lin_upper' (by positivity) (by positivity) x0 f0 eXY
      · exact lin_upper (by positivity) (by positivity) hc.de1 (by positivity) x0 (x1 hx) hc.f0 (hc.f1 hx) eXY
    refine (add_le_add_right (mulX _ h4) _).trans ?_
    rw [h2, h3]
    have : (((0 : ℕ) : ℝ) - -z₀ * g.G * c.ga * S) / (S * S) + (z₀ * g.G * c.de - κ * g.G * S) / S * X
        = (z₀ * (c.ga / S + c.de / S * X) - κ * X) * g.G := by push_cast; field_simp; ring
    rw [this]
    have := mul_le_mul_of_nonpos_left u h1
    gcongr

/-- The bias box, scaled. -/
structure Bias (p₁ p₂ : ℕ) (p S : ℝ) : Prop where
  S0 : 0 < S
  S2 : IsS S
  eS : S = (SS : ℕ)
  lo : (p₁ : ℝ) ≤ p * S
  hi : p * S ≤ p₂
  one : p₂ ≤ SS

lemma mixOK_le {p₁ p₂ u a b : ℕ} (h : mixOK p₁ p₂ u a b = true) {p S A B : ℝ} (hb : Bias p₁ p₂ p S) (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (ha : (a : ℝ) / 65536 ≤ A) (hB : (b : ℝ) / 65536 ≤ B) : (u : ℝ) / 65536 ≤ (1 - p) * A + p * B := by
  obtain ⟨S0, -, eS, lo, hi, one⟩ := hb
  have p12 : p₁ ≤ p₂ := by exact_mod_cast lo.trans hi
  unfold mixOK at h
  simp only [frc_eq, Bool.and_eq_true, ble_iff] at h
  generalize SS = N at h eS one
  subst eS
  obtain ⟨h1', h2'⟩ := h
  have k1 : (u : ℝ) * N ≤ (N - p₁) * a + p₁ * b := by
    have : ((u * N : ℕ) : ℝ) ≤ (((N - p₁) * a + p₁ * b : ℕ) : ℝ) := by exact_mod_cast h1'
    push_cast [Nat.cast_sub (p12.trans one)] at this; exact this
  have k2 : (u : ℝ) * N ≤ (N - p₂) * a + p₂ * b := by
    have : ((u * N : ℕ) : ℝ) ≤ (((N - p₂) * a + p₂ * b : ℕ) : ℝ) := by exact_mod_cast h2'
    push_cast [Nat.cast_sub one] at this; exact this
  have k : (u : ℝ) ≤ (1 - p) * a + p * b := by
    have : (u : ℝ) * N ≤ ((1 - p) * a + p * b) * N := by
      rcases le_total (a : ℝ) b with h | h
      · nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 lo)]
      · nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hi)]
    exact le_of_mul_le_mul_right this S0
  have q0 : 0 ≤ 1 - p := by linarith
  calc (u : ℝ) / 65536 ≤ ((1 - p) * a + p * b) / 65536 := by gcongr
    _ = (1 - p) * (a / 65536) + p * (b / 65536) := by ring
    _ ≤ _ := by gcongr

/-- One entry of a cell. -/
lemma stepOK_le {p₁ p₂ : ℕ} {p S : ℝ} (hb : Bias p₁ p₂ p S) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {g : Grid} (hg : g.I₀ ≤ g.I₁) (hG : 0 < g.G) {n : ℕ}
    {Q : ℝ} {w : ℕ} (hw : TabVal p g n Q w) {c : Cell} (hc : c.Real S) {l t : List ℝ} {v : ℝ} (hl : l.Perm (v :: t)) (v0 : v ≠ 0)
    (hs : sq2 l = 1) (hm : ∀ u ∈ l, |u| ≤ |v|) (hn : t.length ≤ n) (hQ : Q ≤ 1 ∨ Q ≤ (c.h₀ / S) ^ 2) (Q0 : 0 ≤ Q)
    (b0 : v ^ 2 * (1 + (c.h₀ / S) ^ 2) ≤ 1) (b1 : 1 ≤ v ^ 2 * (1 + (c.h₁ / S) ^ 2)) {i u : ℕ} (hu : stepOK g p₁ p₂ c w i u = true)
    {z : ℝ} (hz : (i : ℝ) - g.I₀ ≤ z * g.G) : (u : ℝ) / 65536 ≤ pr p l z := by
  have G0 : (0 : ℝ) < g.G := by exact_mod_cast hG
  obtain ⟨S0, S2, eS, lo, hi, one⟩ := id hb
  have a0 : 0 < |v| := abs_pos.2 v0
  have hst : v ^ 2 + sq2 t = 1 := by rw [← sq2_cons, ← sq2_perm hl, hs]
  have a1 : |v| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; linarith [sq2_nonneg t]
  have p12 : p₁ ≤ p₂ := by exact_mod_cast lo.trans hi
  rw [← sq_abs] at b0 b1
  -- values of the rest
  have R := fun {y y' P M : ℕ} {z₀ κ : ℝ} => rest_val (y := y) (y' := y') (P := P) (M := M) (z₀ := z₀) (κ := κ) hp0 hp1 hg hG hw S0 S2 hc a0 a1
    (by rw [sq_abs]; linarith) (fun u hu => hm u (hl.mem_iff.2 (by simp [hu]))) hn hQ Q0 b0 b1
  set z₀ : ℝ := ((i : ℝ) - g.I₀) / g.G with hz0
  have ez : z₀ * g.G = i - g.I₀ := by rw [hz0]; field_simp
  have zz : z₀ ≤ z := by rw [hz0, div_le_iff₀ G0]; exact hz
  refine le_trans ?_ (pr_mono hp0 hp1 l zz)
  rw [pr_perm p hl, pr_cons]
  unfold stepOK at hu
  simp only [frc_eq, bif_ble] at hu
  have q0 : 0 ≤ 1 - p := by linarith
  have e1 : (((SS - p₁ : ℕ)) : ℝ) = S - p₁ := by rw [Nat.cast_sub (p12.trans one), eS]
  have e2 : (((SS - p₂ : ℕ)) : ℝ) = S - p₂ := by rw [Nat.cast_sub one, eS]
  have g1 := mul_le_mul_of_nonneg_right lo G0.le
  have g2 := mul_le_mul_of_nonneg_right hi G0.le
  split_ifs at hu with hi0
  · have hi1 : (g.I₀ : ℝ) ≤ i := by exact_mod_cast hi0
    have z0 : 0 ≤ z₀ := by rw [hz0]; exact div_nonneg (by linarith) G0.le
    have eP : (((i - g.I₀) * c.al * SS : ℕ) : ℝ) = z₀ * g.G * c.al * S := by rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hi0, ez, ← eS]
    have eY : (((i - g.I₀) * c.be : ℕ) : ℝ) = z₀ * g.G * c.be := by push_cast [Nat.cast_sub hi0]; rw [ez]
    rw [Bool.and_eq_true] at hu
    rcases abs_choice v with e | e
    · refine mixOK_le hu.1 hb hp0 hp1 ?_ ?_
      · have := R (P := (i - g.I₀) * c.al * SS) (M := 0) (y := (i - g.I₀) * c.be) (y' := p₂ * g.G) (z₀ := z₀) (κ := p)
          (Or.inl ⟨z0, eP, rfl, by rw [eY]; push_cast; linarith⟩)
        rwa [e] at this
      · have := R (P := (i - g.I₀) * c.al * SS) (M := 0) (y := (i - g.I₀) * c.be + (SS - p₂) * g.G) (y' := 0) (z₀ := z₀) (κ := -(1 - p))
          (Or.inl ⟨z0, eP, rfl, by rw [Nat.cast_add, eY, Nat.cast_mul, e2]; push_cast; linarith⟩)
        rw [e] at this
        rwa [show z₀ - -(1 - p) * v = z₀ + (1 - p) * v by ring] at this
    · refine mixOK_le hu.2 hb hp0 hp1 ?_ ?_
      · have := R (P := (i - g.I₀) * c.al * SS) (M := 0) (y := (i - g.I₀) * c.be + p₁ * g.G) (y' := 0) (z₀ := z₀) (κ := -p)
          (Or.inl ⟨z0, eP, rfl, by rw [Nat.cast_add, eY]; push_cast; linarith⟩)
        rw [e] at this
        rwa [show z₀ - -p * -v = z₀ - p * v by ring] at this
      · have := R (P := (i - g.I₀) * c.al * SS) (M := 0) (y := (i - g.I₀) * c.be) (y' := (SS - p₁) * g.G) (z₀ := z₀) (κ := 1 - p)
          (Or.inl ⟨z0, eP, rfl, by rw [eY, Nat.cast_mul, e1]; linarith⟩)
        rw [e] at this
        rwa [show z₀ - (1 - p) * -v = z₀ + (1 - p) * v by ring] at this
  · have hi0' : i ≤ g.I₀ := (not_le.1 hi0).le
    have hi1 : (i : ℝ) ≤ g.I₀ := by exact_mod_cast hi0'
    have z0 : z₀ ≤ 0 := by rw [hz0]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) G0.le
    have ez' : -z₀ * g.G = g.I₀ - i := by linarith
    have eM : (((g.I₀ - i) * c.ga * SS : ℕ) : ℝ) = -z₀ * g.G * c.ga * S := by rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hi0', ez', ← eS]
    have eY : (((g.I₀ - i) * c.de : ℕ) : ℝ) = -(z₀ * g.G * c.de) := by
      push_cast [Nat.cast_sub hi0']; rw [← ez']; ring
    rw [Bool.and_eq_true] at hu
    rcases abs_choice v with e | e
    · refine mixOK_le hu.1 hb hp0 hp1 ?_ ?_
      · have := R (P := 0) (M := (g.I₀ - i) * c.ga * SS) (y := 0) (y' := (g.I₀ - i) * c.de + p₂ * g.G) (z₀ := z₀) (κ := p)
          (Or.inr ⟨z0, eM, rfl, by rw [Nat.cast_add, eY]; push_cast; linarith⟩)
        rwa [e] at this
      · have := R (P := 0) (M := (g.I₀ - i) * c.ga * SS) (y := (SS - p₂) * g.G) (y' := (g.I₀ - i) * c.de) (z₀ := z₀) (κ := -(1 - p))
          (Or.inr ⟨z0, eM, rfl, by rw [eY, Nat.cast_mul, e2]; linarith⟩)
        rw [e] at this
        rwa [show z₀ - -(1 - p) * v = z₀ + (1 - p) * v by ring] at this
    · refine mixOK_le hu.2 hb hp0 hp1 ?_ ?_
      · have := R (P := 0) (M := (g.I₀ - i) * c.ga * SS) (y := p₁ * g.G) (y' := (g.I₀ - i) * c.de) (z₀ := z₀) (κ := -p)
          (Or.inr ⟨z0, eM, rfl, by rw [eY]; push_cast; linarith⟩)
        rw [e] at this
        rwa [show z₀ - -p * -v = z₀ - p * v by ring] at this
      · have := R (P := 0) (M := (g.I₀ - i) * c.ga * SS) (y := 0) (y' := (g.I₀ - i) * c.de + (SS - p₁) * g.G) (z₀ := z₀) (κ := 1 - p)
          (Or.inr ⟨z0, eM, rfl, by rw [Nat.cast_add, eY, Nat.cast_mul, e1]; push_cast; linarith⟩)
        rw [e] at this
        rwa [show z₀ - (1 - p) * -v = z₀ + (1 - p) * v by ring] at this

/-- One row: valid for lists of length `n + 1` if the next row is, if the base row is valid, and if the row for the rest is valid for
length `n`. -/
lemma rowOK_val {p₁ p₂ : ℕ} {p S : ℝ} (hb : Bias p₁ p₂ p S) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {g : Grid} (hg : g.I₀ ≤ g.I₁) (hG : 0 < g.G) {n : ℕ}
    {Q : ℝ} {c : Cell} {u u' b w : ℕ} (hr : rowOK g p₁ p₂ c u u' b w = true) (hc : c.Real S) (hw : TabVal p g n Q w)
    (hu' : TabVal p g (n + 1) (1 + (c.h₁ / S) ^ 2) u') (hB : TabVal p g (n + 1) (1 + (c.h₀ / S) ^ 2) b)
    (hQ : Q ≤ 1 ∨ Q ≤ (c.h₀ / S) ^ 2) (Q0 : 0 ≤ Q) : TabVal p g (n + 1) (1 + (c.h₀ / S) ^ 2) u := by
  intro l hl hs hv i hi z hz
  unfold rowOK at hr
  have := allBelow_iff.1 hr i (Nat.lt_succ_of_le hi)
  simp only [frc_eq, Bool.and_eq_true, Bool.or_eq_true, ble_iff] at this
  obtain ⟨h1, h2⟩ := this
  have mono : ∀ {a b : ℕ}, a ≤ b → (a : ℝ) / 65536 ≤ (b : ℝ) / 65536 := fun h => by
    have : (_ : ℝ) ≤ _ := Nat.cast_le.2 h
    gcongr
  rcases h2 with h2 | h2
  · exact (mono h2).trans (hB l hl hs hv i hi z hz)
  have ne : l ≠ [] := by rintro rfl; simp [sq2] at hs
  obtain ⟨v, t, hp, hm⟩ := exists_max_abs ne
  have hvl : v ∈ l := hp.mem_iff.2 (by simp)
  have v0 : v ≠ 0 := by
    rintro rfl
    have hst : (0 : ℝ) ^ 2 + sq2 t = 1 := by rw [← sq2_cons, ← sq2_perm hp, hs]
    have : sq2 l = 0 := by
      unfold sq2
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
      have : u = 0 := by simpa using hm u hu
      simp [this]
    linarith
  rcases le_total (v ^ 2 * (1 + (c.h₁ / S) ^ 2)) 1 with b1 | b1
  · refine (mono h1).trans (hu' l hl hs (fun x hx => le_trans ?_ b1) i hi z hz)
    have : x ^ 2 ≤ v ^ 2 := sq_le_sq.2 (hm x hx)
    gcongr
  · exact stepOK_le hb hp0 hp1 hg hG hw hc hp v0 hs hm (by have := hp.length_eq; simp at this; omega) hQ Q0 (hv v hvl) b1 h2 hz

/-- The data of a table: `K + 1` rows, the last one valid by the base alone. -/
structure Tab where
  g : Grid
  K : ℕ
  /-- the grid of `h`, scaled -/
  h : ℕ → ℕ
  cell : ℕ → Cell
  /-- the row used for the remaining weights -/
  J : ℕ → ℕ
  W : ℕ → ℕ

/-- The conditions on the numbers of a table, for biases in `[p₁, p₂]`; `base` are rows known to be valid. -/
structure Tab.Ok (T : Tab) (p₁ p₂ : ℕ) (base : ℕ → ℕ) : Prop where
  hg : T.g.I₀ ≤ T.g.I₁
  hG : 0 < T.g.G
  cell : ∀ k < T.K, (T.cell k).ok = true ∧ (T.cell k).h₀ = T.h k ∧ (T.cell k).h₁ = T.h (k + 1)
  J : ∀ k < T.K, T.J k ≤ T.K ∧ (T.h (T.J k) = 0 ∨ SS * SS + T.h (T.J k) * T.h (T.J k) ≤ T.h k * T.h k)
  row : ∀ k < T.K, rowOK T.g p₁ p₂ (T.cell k) (T.W k) (T.W (k + 1)) (base k) (T.W (T.J k)) = true
  last : T.W T.K = base T.K

/-- **Soundness of the table.** -/
theorem Tab.sound {T : Tab} {p₁ p₂ : ℕ} {base : ℕ → ℕ} (hT : T.Ok p₁ p₂ base) {p S : ℝ} (hb : Bias p₁ p₂ p S) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hB : ∀ k ≤ T.K, ∀ n, TabVal p T.g n (1 + (T.h k / S) ^ 2) (base k)) :
    ∀ n, ∀ k ≤ T.K, TabVal p T.g n (1 + (T.h k / S) ^ 2) (T.W k) := by
  have S0 := hb.S0
  intro n
  induction n with
  | zero =>
    intro k _ l hl hs
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)] at hs; simp [sq2] at hs
  | succ n ih =>
    suffices H : ∀ d k, k + d = T.K → TabVal p T.g (n + 1) (1 + (T.h k / S) ^ 2) (T.W k) from
      fun k hk => H (T.K - k) k (by omega)
    intro d
    induction d with
    | zero => intro k hk; have : k = T.K := by omega
              rw [this, hT.last]; exact hB _ le_rfl _
    | succ d ihd =>
      intro k hk
      have kK : k < T.K := by omega
      obtain ⟨c1, c2, c3⟩ := hT.cell k kK
      obtain ⟨j1, j2⟩ := hT.J k kK
      have := rowOK_val hb hp0 hp1 hT.hg hT.hG (hT.row k kK) (c1 |> fun h => Cell.ok_real h S0 hb.eS) (ih _ j1)
        (by rw [c3]; exact ihd (k + 1) (by omega)) (by rw [c2]; exact hB k kK.le _) ?_ (by positivity)
      · rwa [c2] at this
      · rw [c2]
        rcases j2 with j | j
        · left; rw [j]; simp
        · right
          have e := hb.eS
          generalize SS = N at j e
          subst e
          have j' : (N : ℝ) * N + T.h (T.J k) * T.h (T.J k) ≤ T.h k * T.h k := by exact_mod_cast j
          have e1 : 1 + ((T.h (T.J k) : ℝ) / N) ^ 2 = (N * N + T.h (T.J k) * T.h (T.J k)) / (N * N) := by field_simp
          have e2 : ((T.h k : ℝ) / N) ^ 2 = T.h k * T.h k / (N * N) := by field_simp
          rw [e1, e2]; gcongr

end KSums
