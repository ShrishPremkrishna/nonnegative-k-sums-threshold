import KSums.BaseSound

/-!
# The checks of a whole table as one Boolean, and what they give
-/

namespace KSums

open Real

/-- Entry `k` of a list. -/
def nth (l : List ℕ) (k : ℕ) : ℕ := List.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun a _ ih k => Nat.rec (motive := fun _ => ℕ) a (fun n _ => ih n) k) l k

/-- The same for cells. -/
def nthC (l : List Cell) (k : ℕ) : Cell :=
  List.rec (motive := fun _ => ℕ → Cell) (fun _ => ⟨0, 0, 0, 0, 0, 0, 0, 0⟩) (fun a _ ih k => Nat.rec (motive := fun _ => Cell) a (fun n _ => ih n) k) l k

/-- A table given by lists. -/
structure TabData where
  g : Grid
  K : ℕ
  p₁ : ℕ
  p₂ : ℕ
  h : List ℕ
  cell : List Cell
  J : List ℕ
  W : List ℕ
  /-- which base row -/
  bi : List ℕ
  b : List ℕ

def TabData.tab (T : TabData) : Tab := ⟨T.g, T.K, nth T.h, nthC T.cell, nth T.J, nth T.W⟩
def TabData.base (T : TabData) (k : ℕ) : ℕ := nth T.b (nth T.bi k)

/-- Everything but the rows. -/
def TabData.small (T : TabData) : Bool :=
  Nat.ble T.g.I₀ T.g.I₁ && Nat.blt 0 T.g.G && Nat.beq (nth T.W T.K) (T.base T.K) && allBelow T.K fun k =>
    (nthC T.cell k).ok && Nat.beq (nthC T.cell k).h₀ (nth T.h k) && Nat.beq (nthC T.cell k).h₁ (nth T.h (k + 1)) && Nat.ble (nth T.J k) T.K &&
      (Nat.beq (nth T.h (nth T.J k)) 0 || Nat.ble (SS * SS + nth T.h (nth T.J k) * nth T.h (nth T.J k)) (nth T.h k * nth T.h k))

/-- The rows `a ≤ k < a + n`. -/
def TabData.rows (T : TabData) (a n : ℕ) : Bool := allBelow n fun k => frc (k + a) fun k =>
  frc (nth T.W k) fun u => frc (nth T.W (k + 1)) fun u' => frc (T.base k) fun b => frc (nth T.W (nth T.J k)) fun w =>
    rowOK T.g T.p₁ T.p₂ (nthC T.cell k) u u' b w

lemma TabData.rows_iff {T : TabData} {a n : ℕ} (h : T.rows a n = true) {k : ℕ} (ha : a ≤ k) (hk : k < a + n) :
    rowOK T.g T.p₁ T.p₂ (T.tab.cell k) (T.tab.W k) (T.tab.W (k + 1)) (T.base k) (T.tab.W (T.tab.J k)) = true := by
  have := allBelow_iff.1 h (k - a) (by omega)
  simp only [frc_eq] at this
  rwa [Nat.sub_add_cancel ha] at this

lemma TabData.ok {T : TabData} (hs : T.small = true) (hr : ∀ k < T.K, ∃ a n, a ≤ k ∧ k < a + n ∧ T.rows a n = true) : T.tab.Ok T.p₁ T.p₂ T.base := by
  unfold TabData.small at hs
  simp only [Bool.and_eq_true] at hs
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hs
  have h4 := allBelow_iff.1 h4
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h4
  refine ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, Nat.eq_of_beq_eq_true h3⟩
  · obtain ⟨⟨⟨⟨a1, a2⟩, a3⟩, -⟩, -⟩ := h4 k hk
    exact ⟨a1, Nat.eq_of_beq_eq_true a2, Nat.eq_of_beq_eq_true a3⟩
  · obtain ⟨⟨-, a4⟩, a5⟩ := h4 k hk
    exact ⟨Nat.le_of_ble_eq_true a4, a5.imp Nat.eq_of_beq_eq_true Nat.le_of_ble_eq_true⟩
  · obtain ⟨a, n, h1, h2, h⟩ := hr k hk
    exact TabData.rows_iff h h1 h2

/-! ### The common data of the base rows -/

/-- The checks of `BD` for biases in `[p₁, p₂]`; the sine table is checked by `sinOK`. -/
def BD.check (d : BD) (g : Grid) (p₁ p₂ : ℕ) : Bool :=
  Nat.blt 0 g.G && Nat.blt 0 d.L && Nat.blt 0 d.f && Nat.beq d.M (d.f * d.L * g.G) && Nat.beq (4 * d.q) d.M && Nat.ble g.I₀ d.M &&
  decide (d.V.lo * (SS * SS : ℕ) ≤ (p₁ * (SS - p₁) * DD : ℕ)) && decide (((p₂ * (SS - p₂) * DD : ℕ) : ℤ) ≤ d.V.hi * (SS * SS : ℕ)) &&
  decide (d.P.lo * (SS : ℕ) ≤ (p₁ * DD : ℕ)) && decide (((p₂ * DD : ℕ) : ℤ) ≤ d.P.hi * (SS : ℕ))

lemma BD.ok_of {d : BD} {g : Grid} {p₁ p₂ : ℕ} (h : d.check g p₁ p₂ = true) {p S D : ℝ} (hb : Bias p₁ p₂ p S) (half : 2 * p₂ ≤ SS) (hD : IsD D)
    (hT : ∀ m, |sv d.T DD (m % d.M) - sin (2 * π * m / d.M)| * D ≤ d.et) : d.Ok g D p := by
  have vb := var_bounds hb half
  have S0 := hb.S0
  have eS := hb.eS
  have D0 := hD.pos
  have eD := hD.eq
  unfold BD.check at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩, a10⟩ := h
  have a7 := of_decide_eq_true a7
  have a8 := of_decide_eq_true a8
  have a9 := of_decide_eq_true a9
  have a10 := of_decide_eq_true a10
  refine ⟨hD, Nat.le_of_ble_eq_true a1, Nat.le_of_ble_eq_true a2, Nat.le_of_ble_eq_true a3, Nat.eq_of_beq_eq_true a4, Nat.eq_of_beq_eq_true a5,
    Nat.le_of_ble_eq_true a6, hT, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  all_goals
    generalize p₁ * (SS - p₁) = X at *
    generalize p₂ * (SS - p₂) = Y at *
    generalize DD = N at *
    generalize SS = R at *
  · have k : (d.V.lo : ℝ) * (R * R) ≤ X * N := by exact_mod_cast a7
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < S * S)
    rw [← eS, ← eD] at k
    refine k.trans ?_
    calc (X : ℝ) * D ≤ p * (1 - p) * (S * S) * D := by gcongr; exact vb.1
      _ = _ := by ring
  · have k : (Y : ℝ) * N ≤ (d.V.hi : ℝ) * (R * R) := by exact_mod_cast a8
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < S * S)
    rw [← eS, ← eD] at k
    refine le_trans ?_ k
    calc _ = p * (1 - p) * (S * S) * D := by ring
      _ ≤ (Y : ℝ) * D := by gcongr; exact vb.2
  · have k : (d.P.lo : ℝ) * R ≤ p₁ * N := by exact_mod_cast a9
    refine le_of_mul_le_mul_right ?_ S0
    rw [← eS, ← eD] at k
    refine k.trans ?_
    calc (p₁ : ℝ) * D ≤ p * S * D := by gcongr; exact hb.lo
      _ = _ := by ring
  · have k : (p₂ : ℝ) * N ≤ (d.P.hi : ℝ) * R := by exact_mod_cast a10
    refine le_of_mul_le_mul_right ?_ S0
    rw [← eS, ← eD] at k
    refine le_trans ?_ k
    calc _ = p * S * D := by ring
      _ ≤ (p₂ : ℝ) * D := by gcongr; exact hb.hi

/-- The two constants of the sine table of length 1920. -/
lemma sin_consts {c₁ s₀ : ℕ} (h1 : |(1 - (c₁ : ℝ) / DD) - (1 - (2 * π / 1920) ^ 2 / 2 + (2 * π / 1920) ^ 4 / 24)| ≤ 1 / 10 ^ 14)
    (h2 : |(s₀ : ℝ) / DD - (2 * π / 1920 - (2 * π / 1920) ^ 3 / 6)| ≤ 1 / 10 ^ 14) :
    |(1 - (c₁ : ℝ) / DD) - cos (2 * π / 1920)| ≤ 5 / 10 ^ 12 ∧ |(s₀ : ℝ) / DD - sin (2 * π / 1920)| ≤ 5 / 10 ^ 12 := by
  have a := pi_gt_d20
  have b := pi_lt_d20
  have x0 : 0 ≤ 2 * π / 1920 := by positivity
  have x1 : 2 * π / 1920 ≤ 0.0032725 := by linarith
  generalize 2 * π / 1920 = x at *
  have x4 : x ^ 4 ≤ 0.0032725 ^ 4 := by gcongr
  have x5 : x ^ 5 ≤ 0.0032725 ^ 5 := by gcongr
  have l1 := cos_lower x
  have l2 := cos_upper x
  have l3 := sin_lower x0
  have l4 := sin_upper x0
  rw [abs_le] at h1 h2
  norm_num at x4 x5
  constructor <;> rw [abs_le] <;> constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-! ### All base rows of a box -/

/-- The numbers of one base row. -/
structure BRow where
  m : ℕ
  n : ℕ
  c : ℕ
  As : List ℕ
  SA : ℕ
  K : ℕ

def nthB (F : ℕ) (l : List BRow) (k : ℕ) : BRow :=
  List.rec (motive := fun _ => ℕ → BRow) (fun _ => ⟨F, 0, 0, [], 0, 0⟩) (fun a _ ih k => Nat.rec (motive := fun _ => BRow) a (fun n _ => ih n) k) l k

/-- Cantelli's row, valid for every list. -/
def cantRow (g : Grid) (p₂ b : ℕ) : Bool := allBelow (g.I₁ + 1) fun i => frc (fld b i) fun v => Nat.beq v 0 || cantOK g p₂ i v

/-- The base rows number `a + 1` to `a + n`; the data `br` begin with a line for Cantelli's row. -/
noncomputable def BD.rows (d : BD) (g : Grid) (p₂ : ℕ) (br : List BRow) (b : List ℕ) (a n : ℕ) : Bool := allBelow n fun j => frc (j + a) fun j =>
  frc (nth b (j + 1)) fun u => frc (nth b j) fun u' => BRow.rec (fun m n c As SA K =>
    Nat.ble m (nthB (d.f * g.G) br j).m && constOK d (d.f * g.G) m n c As SA K && baseOK g d p₂ As SA K u u') (nthB (d.f * g.G) br (j + 1))

/-- Table row `k` may use base row `bi k`. -/
def BD.fits (d : BD) (g : Grid) (br : List BRow) (K N : ℕ) (h bi : List ℕ) : Bool := allBelow (K + 1) fun k =>
  Nat.ble (nth bi k) N && Nat.ble (d.f * g.G * (d.f * g.G) * (SS * SS)) ((SS * SS + nth h k * nth h k) * ((nthB (d.f * g.G) br (nth bi k)).m * (nthB (d.f * g.G) br (nth bi k)).m))

lemma cantRow_val {p₁ p₂ : ℕ} {p S : ℝ} (hb : Bias p₁ p₂ p S) (half : 2 * p₂ ≤ SS) (h0 : 0 ≤ p) (h1 : p ≤ 1) {g : Grid} (hG : 0 < g.G) {b : ℕ}
    (h : cantRow g p₂ b = true) (N : ℕ) (Q : ℝ) : TabVal p g N Q b := by
  intro l _ hl _ i hi z hz
  have G0 : (0 : ℝ) < g.G := by exact_mod_cast hG
  have e := allBelow_iff.1 h i (by omega)
  rw [frc_eq] at e
  simp only [Bool.or_eq_true] at e
  rcases e with e | e
  · rw [Nat.eq_of_beq_eq_true e]; simpa using pr_nonneg h0 h1 l z
  · exact (cantOK_le hb half h0 h1 hG e hl).trans (pr_mono h0 h1 l (by rw [div_le_iff₀ G0]; exact hz))

/-- **All base rows are valid.** -/
theorem BD.Ok.rows {d : BD} {g : Grid} {D p : ℝ} (h : d.Ok g D p) (h0 : 0 < p) (h1 : p ≤ 1 / 2) (hv : 1 / 6 ≤ p * (1 - p)) {p₁ p₂ : ℕ} {S : ℝ}
    (hb : Bias p₁ p₂ p S) (half : 2 * p₂ ≤ SS) {br : List BRow} {b : List ℕ} {N : ℕ} (hc : cantRow g p₂ (nth b 0) = true)
    (hr : ∀ j < N, ∃ a n, a ≤ j ∧ j < a + n ∧ d.rows g p₂ br b a n = true) (hm : 0 < (nthB (d.f * g.G) br 0).m) :
    ∀ j ≤ N, ∀ Q : ℝ, rr (d.f * g.G) (nthB (d.f * g.G) br j).m ^ 2 ≤ Q → 0 < (nthB (d.f * g.G) br j).m ∧ ∀ n, TabVal p g n Q (nth b j) := by
  intro j
  induction j with
  | zero => exact fun _ Q _ => ⟨hm, fun n => cantRow_val hb half h0.le (by linarith) h.G0 hc n Q⟩
  | succ j ih =>
    intro hj Q hQ
    obtain ⟨a, n, e1, e2, e⟩ := hr j (by omega)
    have e := allBelow_iff.1 e (j - a) (by omega)
    simp only [frc_eq] at e
    rw [Nat.sub_add_cancel e1] at e
    generalize nthB (d.f * g.G) br (j + 1) = B at e hQ ⊢
    obtain ⟨m, n, c, As, SA, K⟩ := B
    simp only [Bool.and_eq_true] at e hQ ⊢
    obtain ⟨⟨a1, a2⟩, a3⟩ := e
    have a1 := Nat.le_of_ble_eq_true a1
    obtain ⟨-, -, m0, -⟩ := h.const h0.le h1 a2 0
    have m1 : (0 : ℝ) < m := by exact_mod_cast m0
    refine ⟨m0, fun N' => h.base h0 h1 hv hb half a2 a3 hQ N' ((ih (by omega) Q (le_trans ?_ hQ)).2 N')⟩
    have : (m : ℝ) ≤ (nthB (d.f * g.G) br j).m := by exact_mod_cast a1
    unfold rr; gcongr

/-- **A table that passes all checks is valid.** -/
theorem TabData.sound {T : TabData} {d : BD} {D p : ℝ} (hd : d.Ok T.g D p) (h0 : 0 < p) (h1 : p ≤ 1 / 2) (hv : 1 / 6 ≤ p * (1 - p)) {S : ℝ}
    (hb : Bias T.p₁ T.p₂ p S) (half : 2 * T.p₂ ≤ SS) (hs : T.small = true) (hr : ∀ k < T.K, ∃ a n, a ≤ k ∧ k < a + n ∧ T.rows a n = true)
    {br : List BRow} {N : ℕ} (hc : cantRow T.g T.p₂ (nth T.b 0) = true) (hm : 0 < (nthB (d.f * T.g.G) br 0).m)
    (hr' : ∀ j < N, ∃ a n, a ≤ j ∧ j < a + n ∧ d.rows T.g T.p₂ br T.b a n = true) (hf : d.fits T.g br T.K N T.h T.bi = true) :
    ∀ n, ∀ k ≤ T.K, TabVal p T.g n (1 + (nth T.h k / S) ^ 2) (nth T.W k) := by
  refine Tab.sound (TabData.ok hs hr) hb h0.le (by linarith) fun k hk n => ?_
  have f := allBelow_iff.1 hf k (Nat.lt_succ_of_le hk)
  simp only [Bool.and_eq_true] at f
  have f1 := Nat.le_of_ble_eq_true f.1
  have f2 := Nat.le_of_ble_eq_true f.2
  have R := hd.rows h0 h1 hv hb half hc hr' hm (nth T.bi k) f1
  have m0 := (R _ le_rfl).1
  refine (R _ ?_).2 n
  generalize (nthB (d.f * T.g.G) br (nth T.bi k)).m = m at *
  have m1 : (0 : ℝ) < m := by exact_mod_cast m0
  have S0 := hb.S0
  have eS := hb.eS
  generalize SS = N' at f2 eS
  have f3 : ((d.f * T.g.G : ℕ) : ℝ) * (d.f * T.g.G : ℕ) * (N' * N') ≤ (N' * N' + nth T.h k * nth T.h k) * (m * m) := by exact_mod_cast f2
  rw [← eS] at f3
  change _ ≤ 1 + ((nth T.h k : ℝ) / S) ^ 2
  have e : 1 + ((nth T.h k : ℝ) / S) ^ 2 = (S * S + nth T.h k * nth T.h k) / (S * S) := by field_simp
  rw [rr, div_pow, e, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [f3]

end KSums
