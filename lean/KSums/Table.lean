import KSums.Part5

/-!
# The table checker and its soundness

A row is one number with 16-bit fields. Field `i` of row `k`, divided by `2 ^ 16`, is a lower bound for `pr p l z` whenever `sq2 l = 1`,
every weight `v` of `l` has `v ^ 2 * (1 + h k ^ 2) ≤ 1`, and `z * G ≥ i - I₀`. All lengths and biases are integers over `2 ^ 40`.
-/

namespace KSums

open Real

/-! ### Computable part -/

/-- Evaluate `x`, then continue with its value. For the kernel; equal to `k x`. -/
@[reducible] def frc {α : Type} (x : ℕ) (k : ℕ → α) : α := Nat.rec (motive := fun _ => α) (k 0) (fun n _ => k (n + 1)) x

lemma frc_eq {α : Type} (x : ℕ) (k : ℕ → α) : frc x k = k x := by cases x <;> rfl

/-- Field `i` of a row. -/
def fld (w i : ℕ) : ℕ := Nat.mod (Nat.shiftRight w (Nat.mul 16 i)) 65536

/-- The grid: `G` steps per unit, column `I₀` is `0`, last column `I₁`. -/
structure Grid where
  G : ℕ
  I₀ : ℕ
  I₁ : ℕ

/-- The field at `t / 2 ^ s` steps above 0, rounded down. -/
def up (g : Grid) (w t s : ℕ) : ℕ :=
  frc (Nat.add g.I₀ (Nat.shiftRight t s)) fun i => fld w (bif Nat.ble i g.I₁ then i else g.I₁)

/-- The field at `t / 2 ^ s` steps below 0, rounded down; 0 outside the grid. -/
def dn (g : Grid) (w t s : ℕ) : ℕ :=
  frc (Nat.shiftRight (Nat.add t (Nat.pred (Nat.pow 2 s))) s) fun d => bif Nat.ble d g.I₀ then fld w (Nat.sub g.I₀ d) else 0

/-- One cell `h₀ ≤ h ≤ h₁` of first norms `√(1 + h ^ 2)`: `ρ ≥ al h + be`, `ρ ≤ ga h + de`, `xl ≤ 1 / h ≤ xh` (`xh = 0`: no bound). -/
structure Cell where
  h₀ : ℕ
  h₁ : ℕ
  al : ℕ
  be : ℕ
  ga : ℕ
  de : ℕ
  xl : ℕ
  xh : ℕ

/-- The scale of lengths and biases. -/
abbrev SS : ℕ := 1099511627776

def Cell.ok (c : Cell) : Bool :=
  Nat.ble (c.al * c.al + c.be * c.be) (SS * SS) && Nat.ble c.de SS && Nat.ble (c.xl * c.h₁) (SS * SS) && Nat.blt 0 c.h₁ &&
  Nat.ble (SS * SS * (SS * SS + c.xl * c.xl)) ((c.ga * SS + c.de * c.xl) * (c.ga * SS + c.de * c.xl)) &&
  (bif Nat.beq c.xh 0 then Nat.beq c.de SS else Nat.ble (SS * SS) (c.xh * c.h₀) &&
    Nat.ble (SS * SS * (SS * SS + c.xh * c.xh)) ((c.ga * SS + c.de * c.xh) * (c.ga * SS + c.de * c.xh)))

/-- The row at the offset `(P + (y - y') / h) / 2 ^ 80`, minus `M`, in grid steps. -/
def shft (g : Grid) (w xl xh P M y y' : ℕ) : ℕ :=
  bif Nat.ble y' y then
    frc (Nat.add P (Nat.mul (Nat.sub y y') xl)) fun P => bif Nat.ble M P then up g w (Nat.sub P M) 80 else dn g w (Nat.sub M P) 80
  else bif Nat.beq xh 0 then 0 else
    frc (Nat.add M (Nat.mul (Nat.sub y' y) xh)) fun M => bif Nat.ble M P then up g w (Nat.sub P M) 80 else dn g w (Nat.sub M P) 80

/-- `u ≤ (1 - p) a + p b` at both ends of the bias. -/
def mixOK (p₁ p₂ u a b : ℕ) : Bool :=
  frc a fun a => frc b fun b => frc (Nat.mul u SS) fun u =>
    Nat.ble u (Nat.add (Nat.mul (Nat.sub SS p₁) a) (Nat.mul p₁ b)) && Nat.ble u (Nat.add (Nat.mul (Nat.sub SS p₂) a) (Nat.mul p₂ b))

/-- The recursion for one entry: a largest weight of either sign is revealed. -/
def stepOK (g : Grid) (p₁ p₂ : ℕ) (c : Cell) (w i u : ℕ) : Bool :=
  bif Nat.ble g.I₀ i then
    frc (Nat.sub i g.I₀) fun a => frc (Nat.mul (Nat.mul a c.al) SS) fun P => frc (Nat.mul a c.be) fun y =>
      mixOK p₁ p₂ u (shft g w c.xl c.xh P 0 y (Nat.mul p₂ g.G)) (shft g w c.xl c.xh P 0 (Nat.add y (Nat.mul (Nat.sub SS p₂) g.G)) 0) &&
      mixOK p₁ p₂ u (shft g w c.xl c.xh P 0 (Nat.add y (Nat.mul p₁ g.G)) 0) (shft g w c.xl c.xh P 0 y (Nat.mul (Nat.sub SS p₁) g.G))
  else
    frc (Nat.sub g.I₀ i) fun a => frc (Nat.mul (Nat.mul a c.ga) SS) fun M => frc (Nat.mul a c.de) fun y =>
      mixOK p₁ p₂ u (shft g w c.xl c.xh 0 M 0 (Nat.add y (Nat.mul p₂ g.G))) (shft g w c.xl c.xh 0 M (Nat.mul (Nat.sub SS p₂) g.G) y) &&
      mixOK p₁ p₂ u (shft g w c.xl c.xh 0 M (Nat.mul p₁ g.G) y) (shft g w c.xl c.xh 0 M 0 (Nat.add y (Nat.mul (Nat.sub SS p₁) g.G)))

/-- `f i` for all `i < n`. -/
def allBelow (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec (motive := fun _ => Bool) true (fun i r => f i && r) n

/-- One row `u` against the next row `u'`, a valid base row `b` and the row `w` for the remaining weights. -/
def rowOK (g : Grid) (p₁ p₂ : ℕ) (c : Cell) (u u' b w : ℕ) : Bool :=
  allBelow (g.I₁ + 1) fun i => frc (fld u i) fun v => Nat.ble v (fld u' i) && (Nat.ble v (fld b i) || stepOK g p₁ p₂ c w i v)

/-! ### Meaning -/

lemma bif_ble {α : Type} (a b : ℕ) (x y : α) : (bif Nat.ble a b then x else y) = if a ≤ b then x else y := by
  by_cases h : a ≤ b
  · rw [ite_eq_left h, Nat.ble_eq_true_of_le h]; rfl
  · rw [ite_eq_right h]
    have : Nat.ble a b = false := by
      cases hb : Nat.ble a b with
      | false => rfl
      | true => exact absurd (Nat.le_of_ble_eq_true hb) h
    rw [this]; rfl

lemma bif_beq {α : Type} (a b : ℕ) (x y : α) : (bif Nat.beq a b then x else y) = if a = b then x else y := by
  by_cases h : a = b
  · rw [ite_eq_left h, h, Nat.beq_refl]; rfl
  · rw [ite_eq_right h]
    have : Nat.beq a b = false := by
      cases hb : Nat.beq a b with
      | false => rfl
      | true => exact absurd (Nat.eq_of_beq_eq_true hb) h
    rw [this]; rfl

lemma ble_iff (a b : ℕ) : Nat.ble a b = true ↔ a ≤ b := ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩

lemma allBelow_iff {n : ℕ} {f : ℕ → Bool} : allBelow n f = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih =>
    have : allBelow (n + 1) f = (f n && allBelow n f) := rfl
    rw [this, Bool.and_eq_true, ih, Nat.forall_lt_succ_right, and_comm]

/-- The fields of `w` are lower bounds for the function `f` on the grid. -/
def RowVal (g : Grid) (w : ℕ) (f : ℝ → ℝ) : Prop := ∀ i ≤ g.I₁, ∀ z : ℝ, (i : ℝ) - g.I₀ ≤ z * g.G → (fld w i : ℝ) / 65536 ≤ f z

lemma fld_lt (w i : ℕ) : fld w i < 65536 := Nat.mod_lt _ (by norm_num)

lemma up_eq (g : Grid) (w t s : ℕ) : up g w t s = fld w (if g.I₀ + t >>> s ≤ g.I₁ then g.I₀ + t >>> s else g.I₁) := by
  unfold up; rw [frc_eq, bif_ble]; rfl

lemma dn_eq (g : Grid) (w t s : ℕ) :
    dn g w t s = if (t + (2 ^ s - 1)) >>> s ≤ g.I₀ then fld w (g.I₀ - (t + (2 ^ s - 1)) >>> s) else 0 := by
  unfold dn; rw [frc_eq, bif_ble]; rfl

lemma up_le {g : Grid} {w : ℕ} {f : ℝ → ℝ} (h : RowVal g w f) {t s : ℕ} {z : ℝ} (hz : (t : ℝ) / 2 ^ s ≤ z * g.G) :
    (up g w t s : ℝ) / 65536 ≤ f z := by
  have key : ((t >>> s : ℕ) : ℝ) ≤ (t : ℝ) / 2 ^ s := by
    rw [Nat.shiftRight_eq_div_pow]; exact_mod_cast Nat.cast_div_le (α := ℝ) (m := t) (n := 2 ^ s)
  rw [up_eq]
  split_ifs with hb
  · exact h _ hb z (by push_cast; linarith)
  · refine h _ le_rfl z ?_
    have : (g.I₁ : ℝ) ≤ g.I₀ + (t >>> s : ℕ) := by exact_mod_cast (not_le.1 hb).le
    linarith

lemma dn_le {g : Grid} {w : ℕ} {f : ℝ → ℝ} (h : RowVal g w f) (hg : g.I₀ ≤ g.I₁) (f0 : ∀ z, 0 ≤ f z) {t s : ℕ} {z : ℝ}
    (hz : -((t : ℝ) / 2 ^ s) ≤ z * g.G) : (dn g w t s : ℝ) / 65536 ≤ f z := by
  rw [dn_eq]
  set d := (t + (2 ^ s - 1)) >>> s with hd
  have key : (t : ℝ) / 2 ^ s ≤ d := by
    rw [hd, Nat.shiftRight_eq_div_pow, div_le_iff₀ (by positivity)]
    have : t ≤ (t + (2 ^ s - 1)) / 2 ^ s * 2 ^ s := by
      have h1 := Nat.div_add_mod (t + (2 ^ s - 1)) (2 ^ s)
      have h2 := Nat.mod_lt (t + (2 ^ s - 1)) (y := 2 ^ s) (by positivity)
      have h3 : 0 < 2 ^ s := by positivity
      rw [mul_comm]; omega
    exact_mod_cast this
  split_ifs with hb
  · exact h _ ((Nat.sub_le _ _).trans hg) z (by push_cast [Nat.cast_sub hb]; linarith)
  · simpa using f0 z

/-- The row at `(P - M) / 2 ^ s` steps. -/
def pm (g : Grid) (w P M s : ℕ) : ℕ := if M ≤ P then up g w (P - M) s else dn g w (M - P) s

lemma pm_le {g : Grid} {w : ℕ} {f : ℝ → ℝ} (h : RowVal g w f) (hg : g.I₀ ≤ g.I₁) (f0 : ∀ z, 0 ≤ f z) {P M s : ℕ} {z : ℝ}
    (hz : ((P : ℝ) - M) / 2 ^ s ≤ z * g.G) : (pm g w P M s : ℝ) / 65536 ≤ f z := by
  unfold pm
  split_ifs with hb
  · exact up_le h (by push_cast [Nat.cast_sub hb]; exact hz)
  · refine dn_le h hg f0 ?_
    push_cast [Nat.cast_sub (not_le.1 hb).le]
    rw [← neg_div, neg_sub]; exact hz

lemma shft_eq (g : Grid) (w xl xh P M y y' : ℕ) : shft g w xl xh P M y y' =
    if y' ≤ y then pm g w (P + (y - y') * xl) M 80 else if xh = 0 then 0 else pm g w P (M + (y' - y) * xh) 80 := by
  unfold shft pm; rw [bif_ble, bif_beq]; simp only [frc_eq, bif_ble]; rfl

/-- The meaning of `shft`: a lower bound of `f` at every `z` above `(P - M) / S ^ 2 + (y - y') / S * x`, for `x` between the two
reciprocals; `S = 2 ^ 40`. -/
lemma shft_le {g : Grid} {w : ℕ} {f : ℝ → ℝ} (h : RowVal g w f) (hg : g.I₀ ≤ g.I₁) (f0 : ∀ z, 0 ≤ f z) {xl xh P M y y' : ℕ} {x z S : ℝ}
    (hS : 0 < S) (hS2 : S * S = 2 ^ 80) (h1 : (xl : ℝ) / S ≤ x) (h2 : xh ≠ 0 → x ≤ (xh : ℝ) / S)
    (hz : (y' ≤ y ∨ xh ≠ 0) → ((P : ℝ) - M) / 2 ^ 80 + ((y : ℝ) - y') / S * x ≤ z * g.G) :
    (shft g w xl xh P M y y' : ℝ) / 65536 ≤ f z := by
  rw [shft_eq]
  split_ifs with hb hx
  · refine pm_le h hg f0 (le_trans ?_ (hz (Or.inl hb)))
    have c : (0 : ℝ) ≤ y - y' := by have : (y' : ℝ) ≤ y := by exact_mod_cast hb
                                    linarith
    have k := mul_le_mul_of_nonneg_left h1 (div_nonneg c hS.le)
    have e : ((y : ℝ) - y') / S * (xl / S) = ((y : ℝ) - y') * xl / 2 ^ 80 := by rw [div_mul_div_comm, hS2]
    rw [e] at k
    push_cast [Nat.cast_sub hb]
    rw [add_sub_right_comm, add_div]; linarith
  · simpa using f0 z
  · refine pm_le h hg f0 (le_trans ?_ (hz (Or.inr hx)))
    have hb' : y ≤ y' := (not_le.1 hb).le
    have c : (0 : ℝ) ≤ y' - y := by have : (y : ℝ) ≤ y' := by exact_mod_cast hb'
                                    linarith
    have k := mul_le_mul_of_nonneg_left (h2 hx) (div_nonneg c hS.le)
    have e : ((y' : ℝ) - y) / S * (xh / S) = ((y' : ℝ) - y) * xh / 2 ^ 80 := by rw [div_mul_div_comm, hS2]
    rw [e] at k
    have e2 : ((y : ℝ) - y') / S * x = -(((y' : ℝ) - y) / S * x) := by ring
    push_cast [Nat.cast_sub hb']
    rw [e2, ← sub_sub, sub_div]; linarith

/-! ### One cell -/

/-- The row `w` is valid for lists of length at most `n` whose weights satisfy `v ^ 2 * Q ≤ 1`. -/
def TabVal (p : ℝ) (g : Grid) (n : ℕ) (Q : ℝ) (w : ℕ) : Prop :=
  ∀ l : List ℝ, l.length ≤ n → sq2 l = 1 → (∀ v ∈ l, v ^ 2 * Q ≤ 1) → RowVal g w (pr p l)

lemma pr_mono {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (l : List ℝ) {z z' : ℝ} (h : z ≤ z') : pr p l z ≤ pr p l z' := by
  induction l generalizing z z' with
  | nil =>
    simp only [pr, ex]
    split_ifs with a b
    · exact le_rfl
    · exact absurd (a.trans h) b
    · exact zero_le_one
    · exact le_rfl
  | cons w l ih =>
    have q0 : 0 ≤ 1 - p := by linarith
    rw [pr_cons, pr_cons]
    gcongr
    · exact ih (by linarith)
    · exact ih (by linarith)

lemma lin_lower {a b x y : ℝ} (hb : a ^ 2 + b ^ 2 ≤ 1) (hy : 0 ≤ y) (e : y ^ 2 = 1 + x ^ 2) : a + b * x ≤ y := by
  refine (abs_le_of_sq_le_sq' ?_ hy).2
  nlinarith [sq_nonneg (a * x - b), sq_nonneg x]

lemma lin_upper {c d x x₀ x₁ y : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hd1 : d ≤ 1) (hx0 : 0 ≤ x₀) (h0 : x₀ ≤ x) (h1 : x ≤ x₁)
    (f0 : 1 + x₀ ^ 2 ≤ (c + d * x₀) ^ 2) (f1 : 1 + x₁ ^ 2 ≤ (c + d * x₁) ^ 2) (e : y ^ 2 = 1 + x ^ 2) : y ≤ c + d * x := by
  refine (abs_le_of_sq_le_sq' ?_ (by have := mul_nonneg hd (hx0.trans h0); linarith)).2
  rw [e]
  rcases h0.eq_or_lt with h | h
  · rw [← h]; exact f0
  have w : 0 < x₁ - x₀ := by linarith
  have k : 0 ≤ (x₁ - x₀) * ((c + d * x) ^ 2 - (1 + x ^ 2)) := by
    have e : (x₁ - x₀) * ((c + d * x) ^ 2 - (1 + x ^ 2)) = (x₁ - x) * ((c + d * x₀) ^ 2 - (1 + x₀ ^ 2))
        + (x - x₀) * ((c + d * x₁) ^ 2 - (1 + x₁ ^ 2)) + (1 - d ^ 2) * ((x - x₀) * (x₁ - x) * (x₁ - x₀)) := by ring
    rw [e]
    have a1 : 0 ≤ 1 - d ^ 2 := by nlinarith
    have a2 : 0 ≤ x₁ - x := by linarith
    have a3 : 0 ≤ x - x₀ := h.le |> fun h => by linarith
    have a4 : 0 ≤ (c + d * x₀) ^ 2 - (1 + x₀ ^ 2) := by linarith
    have a5 : 0 ≤ (c + d * x₁) ^ 2 - (1 + x₁ ^ 2) := by linarith
    positivity
  linarith [nonneg_of_mul_nonneg_right k w]

lemma lin_upper' {c x x₀ y : ℝ} (hc : 0 ≤ c) (hx0 : 0 ≤ x₀) (h0 : x₀ ≤ x)
    (f0 : 1 + x₀ ^ 2 ≤ (c + x₀) ^ 2) (e : y ^ 2 = 1 + x ^ 2) : y ≤ c + x := by
  refine (abs_le_of_sq_le_sq' ?_ (by linarith)).2
  rw [e]; nlinarith [mul_nonneg hc (sub_nonneg.2 h0)]

/-- What `Cell.ok` says, in real numbers. -/
structure Cell.Real (c : Cell) (S : ℝ) : Prop where
  low : ((c.al : ℝ) / S) ^ 2 + ((c.be : ℝ) / S) ^ 2 ≤ 1
  de1 : (c.de : ℝ) / S ≤ 1
  xl : (c.xl : ℝ) / S * (c.h₁ / S) ≤ 1
  h1 : 0 < (c.h₁ : ℝ) / S
  f0 : 1 + ((c.xl : ℝ) / S) ^ 2 ≤ ((c.ga : ℝ) / S + c.de / S * (c.xl / S)) ^ 2
  inf : c.xh = 0 → (c.de : ℝ) / S = 1
  xh : c.xh ≠ 0 → 1 ≤ (c.xh : ℝ) / S * (c.h₀ / S)
  f1 : c.xh ≠ 0 → 1 + ((c.xh : ℝ) / S) ^ 2 ≤ ((c.ga : ℝ) / S + c.de / S * (c.xh / S)) ^ 2

lemma quad_cast {S ga de x : ℝ} (hS : 0 < S) (h : S * S * (S * S + x * x) ≤ (ga * S + de * x) * (ga * S + de * x)) :
    1 + (x / S) ^ 2 ≤ (ga / S + de / S * (x / S)) ^ 2 := by
  have e1 : 1 + (x / S) ^ 2 = S * S * (S * S + x * x) / (S * S * (S * S)) := by field_simp
  have e2 : (ga / S + de / S * (x / S)) ^ 2 = (ga * S + de * x) * (ga * S + de * x) / (S * S * (S * S)) := by field_simp
  rw [e1, e2]; gcongr

lemma Cell.ok_real {c : Cell} (h : c.ok = true) {S : ℝ} (hS : 0 < S) (e : S = (SS : ℕ)) : c.Real S := by
  unfold Cell.ok at h
  generalize SS = N at h e
  subst e
  simp only [Bool.and_eq_true, ble_iff, bif_beq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have h4' : 0 < c.h₁ := Nat.le_of_ble_eq_true h4
  have h1' : (c.al : ℝ) * c.al + c.be * c.be ≤ N * N := by exact_mod_cast h1
  have h2' : (c.de : ℝ) ≤ N := by exact_mod_cast h2
  have h3' : (c.xl : ℝ) * c.h₁ ≤ N * N := by exact_mod_cast h3
  have h5' : (N : ℝ) * N * (N * N + c.xl * c.xl) ≤ (c.ga * N + c.de * c.xl) * (c.ga * N + c.de * c.xl) := by exact_mod_cast h5
  have h4r : (0 : ℝ) < c.h₁ := by exact_mod_cast h4'
  refine ⟨?_, ?_, ?_, by positivity, quad_cast hS h5', ?_, ?_, ?_⟩
  · rw [div_pow, div_pow, ← add_div, div_le_one (by positivity)]; linarith
  · rw [div_le_one hS]; exact h2'
  · rw [div_mul_div_comm, div_le_one (by positivity)]; exact h3'
  · intro hx
    rw [ite_eq_left hx] at h6
    rw [Nat.eq_of_beq_eq_true h6]; exact div_self hS.ne'
  · intro hx
    rw [ite_eq_right hx, Bool.and_eq_true, ble_iff, ble_iff] at h6
    have : (N : ℝ) * N ≤ c.xh * c.h₀ := by exact_mod_cast h6.1
    rw [div_mul_div_comm, one_le_div (by positivity)]; exact this
  · intro hx
    rw [ite_eq_right hx, Bool.and_eq_true, ble_iff, ble_iff] at h6
    refine quad_cast hS ?_
    exact_mod_cast h6.2

end KSums
