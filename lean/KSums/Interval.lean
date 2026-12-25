import KSums.Table

/-!
# Interval arithmetic with integers over `2 ^ 60`, for the kernel
-/

namespace KSums

open Real

noncomputable section

lemma le_div_succ_mul (a : ℕ) {b : ℕ} (hb : 0 < b) : a ≤ (a / b + 1) * b := by
  rw [mul_comm]; exact (Nat.lt_mul_div_succ a hb).le

/-- The scale `2 ^ 60`. -/
abbrev DD : ℕ := 1152921504606846976

/-- `D = 2 ^ 60` as a real number, not looked into by arithmetic tactics. -/
structure IsD (D : ℝ) : Prop where
  pos : 0 < D
  eq : D = (DD : ℕ)

/-- Evaluate an integer first. -/
def frcZ {α : Type} (x : ℤ) (k : ℤ → α) : α :=
  Int.rec (motive := fun _ => α) (fun n => frc n fun n => k (Int.ofNat n)) (fun n => frc n fun n => k (Int.negSucc n)) x

lemma frcZ_eq {α : Type} (x : ℤ) (k : ℤ → α) : frcZ x k = k x := by
  cases x with
  | ofNat n => exact frc_eq n fun n => k (Int.ofNat n)
  | negSucc n => exact frc_eq n fun n => k (Int.negSucc n)

structure Iv where
  lo : ℤ
  hi : ℤ

namespace Iv

/-- `x` lies in the interval. -/
structure Mem (D : ℝ) (I : Iv) (x : ℝ) : Prop where
  lo : (I.lo : ℝ) ≤ x * D
  hi : x * D ≤ I.hi

def mk' (a b : ℤ) : Iv := frcZ a fun a => frcZ b fun b => ⟨a, b⟩
lemma mk'_eq (a b : ℤ) : mk' a b = ⟨a, b⟩ := by unfold mk'; rw [frcZ_eq, frcZ_eq]

/-- Evaluate an interval first. -/
def bind {α : Type} (I : Iv) (k : Iv → α) : α := Iv.rec (motive := fun _ => α) (fun a b => k ⟨a, b⟩) I
lemma bind_eq {α : Type} (I : Iv) (k : Iv → α) : I.bind k = k I := rfl

def add (I J : Iv) : Iv := I.bind fun I => J.bind fun J => mk' (I.lo + J.lo) (I.hi + J.hi)
def sub (I J : Iv) : Iv := I.bind fun I => J.bind fun J => mk' (I.lo - J.hi) (I.hi - J.lo)
def mul (I J : Iv) : Iv := I.bind fun I => J.bind fun J =>
  frcZ (I.lo * J.lo) fun a => frcZ (I.lo * J.hi) fun b => frcZ (I.hi * J.lo) fun c => frcZ (I.hi * J.hi) fun d =>
    mk' (min (min a b) (min c d) / (DD : ℤ)) (-(-(max (max a b) (max c d)) / (DD : ℤ)))
/-- `1 / x` for `x` in a positive interval. -/
def inv (I : Iv) : Iv := I.bind fun I => mk' ((DD * DD : ℤ) / I.hi) (-(-(DD * DD : ℤ) / I.lo))
def frac (a b : ℕ) : Iv := mk' ((a * DD : ℤ) / b) (-(-(a * DD : ℤ) / b))

variable {D : ℝ}

lemma Mem.add {I J : Iv} {x y : ℝ} (h : I.Mem D x) (k : J.Mem D y) : (I.add J).Mem D (x + y) := by
  unfold Iv.add; simp only [bind_eq, mk'_eq]
  exact ⟨by push_cast; linarith [h.lo, k.lo], by push_cast; linarith [h.hi, k.hi]⟩

lemma Mem.sub {I J : Iv} {x y : ℝ} (h : I.Mem D x) (k : J.Mem D y) : (I.sub J).Mem D (x - y) := by
  unfold Iv.sub; simp only [bind_eq, mk'_eq]
  exact ⟨by push_cast; linarith [h.lo, k.hi], by push_cast; linarith [h.hi, k.lo]⟩

lemma floor_le (a : ℤ) {b : ℤ} (hb : 0 < b) : ((a / b : ℤ) : ℝ) * b ≤ a := by
  exact_mod_cast Int.ediv_mul_le a hb.ne'

lemma le_ceil (a : ℤ) {b : ℤ} (hb : 0 < b) : (a : ℝ) ≤ ((-(-a / b) : ℤ) : ℝ) * b := by
  have := floor_le (-a) hb; push_cast at this ⊢; linarith

lemma bilin {a b c d x y : ℝ} (h1 : a ≤ x) (h2 : x ≤ b) (h3 : c ≤ y) (h4 : y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧ x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have e : ∀ u : ℝ, min (u * c) (u * d) ≤ u * y ∧ u * y ≤ max (u * c) (u * d) := fun u => by
    rcases le_total 0 u with h | h
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left h3 h), (mul_le_mul_of_nonneg_left h4 h).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left h4 h), (mul_le_mul_of_nonpos_left h3 h).trans (le_max_left _ _)⟩
  have f : min (a * y) (b * y) ≤ x * y ∧ x * y ≤ max (a * y) (b * y) := by
    rcases le_total 0 y with h | h
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right h1 h), (mul_le_mul_of_nonneg_right h2 h).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right h2 h), (mul_le_mul_of_nonpos_right h1 h).trans (le_max_left _ _)⟩
  exact ⟨(min_le_min (e a).1 (e b).1).trans f.1, f.2.trans (max_le_max (e a).2 (e b).2)⟩

lemma Mem.mul (hD : IsD D) {I J : Iv} {x y : ℝ} (h : I.Mem D x) (k : J.Mem D y) : (I.mul J).Mem D (x * y) := by
  obtain ⟨D0, eD⟩ := hD
  unfold Iv.mul; simp only [bind_eq, mk'_eq, frcZ_eq]
  have DZ : (0 : ℤ) < (DD : ℕ) := by norm_num [DD]
  generalize DD = N at eD DZ
  subst eD
  have b := bilin h.lo h.hi k.lo k.hi
  have e : x * N * (y * N) = x * y * N * N := by ring
  rw [e] at b
  have c : ((N : ℤ) : ℝ) = (N : ℝ) := by push_cast; rfl
  constructor
  · have f := floor_le (min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi))) DZ
    rw [c] at f
    refine le_of_mul_le_mul_right (f.trans ?_) D0
    push_cast; exact b.1
  · have f := le_ceil (max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi))) DZ
    rw [c] at f
    refine le_of_mul_le_mul_right (le_trans ?_ f) D0
    push_cast; exact b.2

lemma Mem.pos {I : Iv} {x : ℝ} (hD : IsD D) (h : I.Mem D x) (h0 : 0 < I.lo) : 0 < x := by
  have : (0 : ℝ) < I.lo := by exact_mod_cast h0
  exact (mul_pos_iff_of_pos_right hD.pos).1 (this.trans_le h.lo)

lemma Mem.inv (hD : IsD D) {I : Iv} {x : ℝ} (h : I.Mem D x) (h0 : 0 < I.lo) : I.inv.Mem D (1 / x) := by
  have x0 := h.pos hD h0
  obtain ⟨D0, eD⟩ := hD
  unfold Iv.inv; simp only [bind_eq, mk'_eq]
  generalize DD = N at eD
  subst eD
  have l0 : (0 : ℝ) < I.lo := by exact_mod_cast h0
  have hi0 : (0 : ℝ) < I.hi := l0.trans_le (h.lo.trans h.hi)
  have hz : 0 < I.hi := by exact_mod_cast hi0
  constructor
  · have f := floor_le (N * N : ℤ) hz
    push_cast at f ⊢
    rw [one_div, inv_mul_eq_div, le_div_iff₀ x0]
    refine le_of_mul_le_mul_right ?_ D0
    refine le_trans ?_ f
    have : (0 : ℝ) ≤ ((N * N / I.hi : ℤ) : ℝ) := by
      exact_mod_cast Int.ediv_nonneg (by positivity) hz.le
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h.hi this
  · have f := le_ceil (N * N : ℤ) h0
    have c0 : (0 : ℝ) ≤ ((-(-(N * N : ℤ) / I.lo) : ℤ) : ℝ) := by
      refine nonneg_of_mul_nonneg_left (le_trans ?_ f) l0; push_cast; positivity
    generalize (-(-(N * N : ℤ) / I.lo) : ℤ) = u at f c0
    push_cast at f
    rw [one_div, inv_mul_eq_div, div_le_iff₀ x0]
    refine le_of_mul_le_mul_right ?_ D0
    refine f.trans ?_
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h.lo c0

lemma mem_frac (hD : IsD D) (a : ℕ) {b : ℕ} (hb : 0 < b) : (frac a b).Mem D (a / b) := by
  obtain ⟨D0, eD⟩ := hD
  unfold frac; simp only [mk'_eq]
  generalize DD = N at eD
  subst eD
  have b0 : (0 : ℝ) < b := by exact_mod_cast hb
  have bz : (0 : ℤ) < b := by exact_mod_cast hb
  have e : (a : ℝ) / b * N * b = a * N := by field_simp
  constructor
  · have f := floor_le (a * N : ℤ) bz
    refine le_of_mul_le_mul_right ?_ b0
    rw [e]; push_cast at f ⊢; exact f
  · have f := le_ceil (a * N : ℤ) bz
    refine le_of_mul_le_mul_right ?_ b0
    rw [e]; push_cast at f ⊢; exact f

/-! ### The exponential -/

/-- `s ^ (2 ^ n)`, rounded down (`c = 0`) or up (`c = 1`). -/
def sqr (c : ℕ) (n s : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun s => s) (fun _ ih s => frc (Nat.div (Nat.mul s s) DD + c) ih) n s

/-- Upper and lower bounds for `exp (-x)`, `x ≥ 0` given over `2 ^ 60`. -/
def expUp (x : ℕ) : ℕ := frc (Nat.shiftRight x 24) fun y => bif Nat.ble y DD then sqr 1 24 (DD + Nat.div (Nat.mul y y) (2 * DD) + 1 - y) else DD
def expLo (x : ℕ) : ℕ := frc (Nat.shiftRight x 24 + 1) fun y => sqr 0 24 (DD - y)

lemma sqr_zero (c s : ℕ) : sqr c 0 s = s := rfl
lemma sqr_succ (c n s : ℕ) : sqr c (n + 1) s = sqr c n (s * s / DD + c) := frc_eq _ _

lemma sqr_up (hD : IsD D) (n : ℕ) : ∀ (s : ℕ) (x : ℝ), 0 ≤ x → x * D ≤ s → x ^ 2 ^ n * D ≤ sqr 1 n s := by
  induction n with
  | zero => intro s x _ h; simpa [sqr_zero] using h
  | succ n ih =>
    intro s x x0 h
    rw [sqr_succ, pow_succ', pow_mul]
    refine ih _ _ (by positivity) ?_
    obtain ⟨D0, eD⟩ := hD
    generalize DD = N at eD
    subst eD
    have N0 : 0 < N := by exact_mod_cast D0
    have k : ((s * s : ℕ) : ℝ) ≤ ((s * s / N + 1 : ℕ) : ℝ) * N := by
      exact_mod_cast (le_div_succ_mul _ N0)
    refine le_of_mul_le_mul_right (le_trans ?_ k) D0
    have : x * N * (x * N) ≤ s * s := by have : 0 ≤ x * N := by positivity
                                         gcongr
    push_cast; linarith [show x ^ 2 * N * N = x * N * (x * N) by ring]

lemma sqr_lo (hD : IsD D) (n : ℕ) : ∀ (s : ℕ) (x : ℝ), 0 ≤ x → (s : ℝ) ≤ x * D → (sqr 0 n s : ℝ) ≤ x ^ 2 ^ n * D := by
  induction n with
  | zero => intro s x _ h; simpa [sqr_zero] using h
  | succ n ih =>
    intro s x x0 h
    rw [sqr_succ, pow_succ', pow_mul]
    refine ih _ _ (by positivity) ?_
    obtain ⟨D0, eD⟩ := hD
    generalize DD = N at eD
    subst eD
    have k : ((s * s / N : ℕ) : ℝ) * N ≤ ((s * s : ℕ) : ℝ) := by exact_mod_cast Nat.div_mul_le_self (s * s) N
    rw [add_zero]
    refine le_of_mul_le_mul_right (k.trans ?_) D0
    have : (s : ℝ) * s ≤ x * N * (x * N) := by gcongr
    push_cast; linarith [show x ^ 2 * N * N = x * N * (x * N) by ring]

lemma expUp_le (hD : IsD D) {a : ℕ} {x : ℝ} (h : (a : ℝ) ≤ x * D) : exp (-x) * D ≤ expUp a := by
  have x0 : 0 ≤ x := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg a).trans h) hD.pos
  unfold expUp
  rw [frc_eq, bif_ble]
  split_ifs with hb
  · have e : exp (-x) = exp (-(x / 2 ^ 24)) ^ 2 ^ 24 := by rw [← exp_natCast_mul]; congr 1; push_cast; ring
    rw [e]
    refine sqr_up hD _ _ _ (exp_pos _).le ?_
    obtain ⟨D0, eD⟩ := hD
    set y := Nat.shiftRight a 24 with hy
    have hy' : (y : ℝ) ≤ x / 2 ^ 24 * D := by
      have : (y : ℝ) ≤ a / 2 ^ 24 := by
        rw [hy]; change ((a >>> 24 : ℕ) : ℝ) ≤ _
        rw [Nat.shiftRight_eq_div_pow]; exact_mod_cast Nat.cast_div_le (α := ℝ) (m := a) (n := 2 ^ 24)
      refine this.trans ?_
      rw [div_mul_eq_mul_div]; gcongr
    generalize DD = N at eD hb
    subst eD
    have hs : y ≤ N + Nat.div (Nat.mul y y) (2 * N) + 1 := by omega
    have k : ((y * y : ℕ) : ℝ) ≤ ((y * y / (2 * N) + 1 : ℕ) : ℝ) * (2 * N) := by
      have N0 : 0 < 2 * N := by have : 0 < N := by exact_mod_cast D0
                                omega
      exact_mod_cast (le_div_succ_mul _ N0)
    have u0 : 0 ≤ (y : ℝ) / N := by positivity
    have m : exp (-(x / 2 ^ 24)) ≤ 1 - y / N + (y / N) ^ 2 / 2 := by
      refine le_trans (exp_le_exp.2 ?_) (exp_neg_upper u0)
      rw [neg_le_neg_iff, div_le_iff₀ D0]; exact hy'
    rw [Nat.cast_sub hs]
    refine (mul_le_mul_of_nonneg_right m D0.le).trans ?_
    change _ ≤ ((N + y * y / (2 * N) + 1 : ℕ) : ℝ) - y
    push_cast at k ⊢
    have e1 : (1 - (y : ℝ) / N + (y / N) ^ 2 / 2) * N = N - y + y * y / (2 * N) := by field_simp
    have e2 : (y : ℝ) * y / (2 * N) ≤ ((y * y / (2 * N) : ℕ) : ℝ) + 1 := by rw [div_le_iff₀ (by positivity)]; exact k
    rw [e1]; linarith
  · rw [← hD.eq]
    have := mul_le_mul_of_nonneg_right (exp_le_one_iff.2 (neg_nonpos.2 x0)) hD.pos.le
    linarith

lemma le_expLo (hD : IsD D) {a : ℕ} {x : ℝ} (h : x * D ≤ a) : (expLo a : ℝ) ≤ exp (-x) * D := by
  unfold expLo
  rw [frc_eq]
  have e : exp (-x) = exp (-(x / 2 ^ 24)) ^ 2 ^ 24 := by rw [← exp_natCast_mul]; congr 1; push_cast; ring
  rw [e]
  refine sqr_lo hD _ _ _ (exp_pos _).le ?_
  obtain ⟨D0, eD⟩ := hD
  have hy' : x / 2 ^ 24 * D ≤ ((Nat.shiftRight a 24 + 1 : ℕ) : ℝ) := by
    have : (a : ℝ) / 2 ^ 24 ≤ ((Nat.shiftRight a 24 + 1 : ℕ) : ℝ) := by
      change _ ≤ ((a >>> 24 + 1 : ℕ) : ℝ)
      rw [Nat.shiftRight_eq_div_pow, div_le_iff₀ (by positivity)]
      exact_mod_cast (le_div_succ_mul a (by positivity : 0 < 2 ^ 24))
    refine le_trans ?_ this
    rw [div_mul_eq_mul_div]; gcongr
  set y := Nat.shiftRight a 24 + 1
  generalize DD = N at eD
  subst eD
  have m := add_one_le_exp (-(x / 2 ^ 24))
  have m2 := mul_le_mul_of_nonneg_right m D0.le
  rcases le_total y N with c | c
  · rw [Nat.cast_sub c]; linarith
  · rw [Nat.sub_eq_zero_of_le c]; push_cast; positivity

/-- `exp (-x)` for `x` in an interval of nonnegative numbers. -/
def expN (I : Iv) : Iv := I.bind fun I => mk' (expLo I.hi.toNat) (expUp I.lo.toNat)

lemma Mem.expN (hD : IsD D) {I : Iv} {x : ℝ} (h : I.Mem D x) (x0 : 0 ≤ x) : I.expN.Mem D (exp (-x)) := by
  unfold Iv.expN; simp only [bind_eq, mk'_eq]
  have xD : 0 ≤ x * D := mul_nonneg x0 hD.pos.le
  constructor
  · change (((Iv.expLo I.hi.toNat : ℕ) : ℤ) : ℝ) ≤ _
    rw [Int.cast_natCast]
    refine le_expLo hD (h.hi.trans ?_)
    exact_mod_cast Int.self_le_toNat _
  · change _ ≤ (((Iv.expUp I.lo.toNat : ℕ) : ℤ) : ℝ)
    rw [Int.cast_natCast]
    refine expUp_le hD (le_trans ?_ (max_le h.lo xD))
    have : ((I.lo.toNat : ℕ) : ℤ) = max I.lo 0 := Int.toNat_eq_max _
    have : ((I.lo.toNat : ℕ) : ℝ) = max (I.lo : ℝ) 0 := by exact_mod_cast this
    rw [this]

end Iv

end

end KSums
