import KSums.BaseCheck

/-!
# Soundness of the checker for base rows
-/

namespace KSums

open Real Finset

noncomputable section

open Iv

variable {d : BD} {g : Grid} {D p : ℝ}

lemma bind_two {α : Type} (I J : Iv) (k : Iv → Iv → α) : (I.bind fun x => J.bind fun y => k x y) = k I J := by
  rw [bind_eq, bind_eq]

/-- The bound for `errk` with arbitrary intervals. -/
def errC (o t a w g f : Iv) : ℤ := min ((w.mul (t.mul t)).mul (a.mul (o.sub f)).expN).hi (a.expN.add g).hi

lemma errC_le (hD : IsD D) {o t a w g f : Iv} {t' a' w' g' f' : ℝ} (ho : o.Mem D 1) (ht : t.Mem D t') (ha : a.Mem D a') (hw : w.Mem D w')
    (hg : g.Mem D g') (hf : f.Mem D f') (a0 : 0 ≤ a') (f1 : f' ≤ 1) :
    min (w' * t' ^ 2 * exp (-(a' * (1 - f')))) (exp (-a') + g') * D ≤ errC o t a w g f := by
  have e1 := (hw.mul hD (ht.mul hD ht)).mul hD ((ha.mul hD (ho.sub hf)).expN hD (mul_nonneg a0 (by linarith)))
  have e2 := (ha.expN hD a0).add hg
  rw [min_mul_of_nonneg _ _ hD.pos.le, errC, Int.cast_min]
  refine min_le_min ?_ e2.hi
  rw [pow_two]; exact e1.hi

lemma errU_eq (d : BD) (F m k : ℕ) : errU d F m k =
    errC oneI (tI d k) (decI d F m k) (ddI d ((tI d k).mul (Iv.frac m F))) (gauI d k) (Iv.frac (m * m) (F * F)) := by
  unfold errU errC
  rw [bind_eq, bind_eq]

lemma BD.Ok.errU (h : d.Ok g D p) (h0 : 0 ≤ p) (h1 : p ≤ 1) {m k : ℕ} (m0 : 0 < m) (k0 : 0 < k) (hm : m ≤ d.f * g.G) :
    errk p (rr (d.f * g.G) m) (freq d.L k) * D ≤ errU d (d.f * g.G) m k := by
  have hD := h.hD
  have F0 : 0 < d.f * g.G := Nat.mul_pos h.f0 h.G0
  have a := h.decI m0 k0
  have t := h.tI k
  have gg := h.gauI h0 h1 k
  have s := t.mul hD (mem_frac hD m F0)
  have ir := mem_frac hD (m * m) (Nat.mul_pos F0 F0)
  have w := h.ddI s
  rw [errU_eq]
  generalize d.f * g.G = F at *
  have F1 : (0 : ℝ) < F := by exact_mod_cast F0
  have m1 : (0 : ℝ) < m := by exact_mod_cast m0
  have v0 : 0 ≤ p * (1 - p) := mul_nonneg h0 (by linarith)
  have r1 : 1 ≤ rr F m := by rw [rr, one_le_div m1]; exact_mod_cast hm
  have a0 : 0 ≤ p * (1 - p) * kap (freq d.L k / rr F m) * freq d.L k ^ 2 := mul_nonneg (mul_nonneg v0 (kap_nonneg _)) (sq_nonneg _)
  have f1 : 1 / rr F m ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ r1
  have ei : ((m * m : ℕ) : ℝ) / ((F * F : ℕ) : ℝ) = 1 / rr F m ^ 2 := by rw [rr]; push_cast; field_simp
  have es : freq d.L k * (m / F) = freq d.L k / rr F m := by rw [rr]; field_simp
  rw [ei] at ir
  rw [es] at w
  exact errC_le hD (mem_one hD) t a w gg ir a0 f1

/-- The loss of one term, with arbitrary intervals: `C` for the coefficient, `G` for the exponential, `E` for the error. -/
def termC (C X : Iv) (E : ℤ) (A : ℕ) : ℤ := max (X.hi - A) (A - X.lo) + (-(-(max (-C.lo) C.hi * E) / (DD : ℤ)))

lemma termC_le (hD : IsD D) {C X : Iv} {E : ℤ} {A : ℕ} {c x e u : ℝ} (hC : C.Mem D c) (hX : X.Mem D (c * x)) (hE : e * D ≤ E) (e0 : 0 ≤ e)
    (hu : |u| ≤ 1) : (A : ℝ) * u - termC C X E A ≤ (c * (u * x) - |c| * e) * D := by
  have D0 := hD.pos
  have DZ : (0 : ℤ) < (DD : ℕ) := by norm_num [DD]
  have eD : (((DD : ℕ) : ℤ) : ℝ) = D := by rw [Int.cast_natCast, hD.eq]
  unfold termC
  generalize ((DD : ℕ) : ℤ) = N at *
  have f := le_ceil (max (-C.lo) C.hi * E) DZ
  generalize -(-(max (-C.lo) C.hi * E) / N) = R at *
  rw [eD] at f
  have M : |c| * D ≤ ((max (-C.lo) C.hi : ℤ) : ℝ) := by
    rw [show |c| * D = |c * D| by rw [abs_mul, abs_of_pos D0], abs_le]
    push_cast
    exact ⟨by have := le_max_left (-(C.lo : ℝ)) C.hi; linarith [hC.lo], hC.hi.trans (le_max_right _ _)⟩
  have E0 : (0 : ℝ) ≤ E := (mul_nonneg e0 D0.le).trans hE
  have r : |c| * e * D ≤ R := by
    refine le_of_mul_le_mul_right ?_ D0
    calc |c| * e * D * D = |c| * D * (e * D) := by ring
      _ ≤ |c| * D * E := by gcongr
      _ ≤ ((max (-C.lo) C.hi : ℤ) : ℝ) * E := by gcongr
      _ ≤ R * D := by exact_mod_cast f
  have w : |(c * x * D - A) * u| ≤ ((max (X.hi - A) (A - X.lo) : ℤ) : ℝ) := by
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) hu).trans ?_
    push_cast
    rw [abs_le]
    exact ⟨by have := le_max_right ((X.hi : ℝ) - A) (A - X.lo); linarith [hX.lo], by have := le_max_left ((X.hi : ℝ) - A) (A - X.lo); linarith [hX.hi]⟩
  have w' := (abs_le.1 w).1
  have e1 : (c * (u * x) - |c| * e) * D = (c * x * D - A) * u + A * u - |c| * e * D := by ring
  rw [e1, Int.cast_add]; linarith

lemma termU_eq (d : BD) (F m n c k A : ℕ) : termU d F m n c k A = termC (coefI d n c k) ((coefI d n c k).mul (gauI d k)) (errU d F m k) A := by
  unfold termU termC
  rw [bind_eq, bind_eq, frcZ_eq]

lemma errk_nonneg {p r t : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) (hr : 0 < r) (ht : 0 ≤ t) : 0 ≤ errk p r t := by
  have : 0 ≤ 1 - p := by linarith
  have : 0 ≤ 1 - 2 * p := by linarith
  unfold errk dd
  exact le_min (by positivity) (by positivity)

lemma abs_wave (k : ℕ) (x : ℝ) : |wave k x| ≤ 1 := by
  unfold wave; split_ifs
  · rw [abs_neg]; exact abs_cos_le_one x
  · exact abs_sin_le_one x

/-- One term of the bound. -/
def trm (p r : ℝ) (L n : ℕ) (z : ℝ) (k : ℕ) : ℝ :=
  coef n k * (wave k (freq L k * z) * exp (-(p * (1 - p) * freq L k ^ 2 / 2))) - |coef n k| * errk p r (freq L k)

lemma BD.Ok.termU (h : d.Ok g D p) (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) {m k n c : ℕ} (A : ℕ) (m0 : 0 < m) (k0 : 0 < k) (hm : m ≤ d.f * g.G)
    (n0 : 0 < n) (hc : 4 * n * c = d.M) (hk : k < 2 * n) (hp : coefPos d c k = true) (z : ℝ) :
    (A : ℝ) * wave k (freq d.L k * z) - termU d (d.f * g.G) m n c k A ≤ trm p (rr (d.f * g.G) m) d.L n z k * D := by
  have C := h.coefI n0 hc hk hp
  have m1 : (0 : ℝ) < m := by exact_mod_cast m0
  have F1 : (0 : ℝ) < (d.f * g.G : ℕ) := by exact_mod_cast Nat.mul_pos h.f0 h.G0
  rw [termU_eq]
  exact termC_le h.hD C (C.mul h.hD (h.gauI h0 (by linarith) k)) (h.errU h0 (by linarith) m0 k0 hm)
    (errk_nonneg h0 h1 (by unfold rr; positivity) (by unfold freq; positivity)) (abs_wave _ _)

/-! ### Sums over the frequencies -/

lemma rowU_nil (d : BD) (F m n c k : ℕ) (acc : ℤ) : rowU d F m n c [] k acc = some acc := rfl

lemma rowU_cons (d : BD) (F m n c A : ℕ) (As : List ℕ) (k : ℕ) (acc : ℤ) :
    rowU d F m n c (A :: As) k acc = bif coefPos d c k then rowU d F m n c As (k + 1) (acc + termU d F m n c k A) else none := by
  have : rowU d F m n c (A :: As) k acc =
      bif coefPos d c k then frcZ (acc + termU d F m n c k A) fun acc => rowU d F m n c As (k + 1) acc else none := rfl
  rw [this, frcZ_eq]

/-- `∑ A_k x_k`, the first index being `k`. -/
def dot (x : ℕ → ℝ) : List ℕ → ℕ → ℝ
  | [], _ => 0
  | A :: As, k => A * x k + dot x As (k + 1)

lemma BD.Ok.rowU (h : d.Ok g D p) (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) {m n c : ℕ} (m0 : 0 < m) (hm : m ≤ d.f * g.G) (n0 : 0 < n)
    (hc : 4 * n * c = d.M) (z : ℝ) (As : List ℕ) : ∀ (k : ℕ) (acc E : ℤ), 0 < k → k + As.length = 2 * n →
      rowU d (d.f * g.G) m n c As k acc = some E →
      dot (fun k => wave k (freq d.L k * z)) As k + acc - E ≤ (∑ k ∈ Ico k (2 * n), trm p (rr (d.f * g.G) m) d.L n z k) * D := by
  induction As with
  | nil =>
    intro k acc E k0 hk hr
    rw [rowU_nil] at hr
    have hr := Option.some.inj hr
    rw [List.length_nil, add_zero] at hk
    rw [hk, Ico_self, sum_empty, hr, dot]; simp
  | cons A As ih =>
    intro k acc E k0 hk hr
    rw [List.length_cons] at hk
    have kn : k < 2 * n := by omega
    rw [rowU_cons] at hr
    cases hp : coefPos d c k with
    | false => rw [hp] at hr; cases hr
    | true =>
      rw [hp, Bool.cond_true] at hr
      have t := h.termU h0 h1 A m0 k0 hm n0 hc kn hp z
      have r := ih (k + 1) _ E (by omega) (by omega) hr
      rw [sum_eq_sum_Ico_succ_bot kn, add_mul, dot]
      rw [Int.cast_add] at r
      linarith

lemma colU_nil (d : BD) (u k acc : ℕ) : colU d [] u k acc = acc := rfl

lemma colU_cons (d : BD) (A : ℕ) (As : List ℕ) (u k acc : ℕ) : colU d (A :: As) u k acc =
    colU d As u (k + 1) (acc + A * fld64 d.T ((k * u + if k % 2 = 0 then 3 * d.q else 0) % d.M)) := by
  have : colU d (A :: As) u k acc =
      frc (acc + Nat.mul A (fld64 d.T (Nat.mod (Nat.mul k u + bif Nat.beq (Nat.mod k 2) 0 then 3 * d.q else 0) d.M))) fun acc =>
      frc (k + 1) fun k => colU d As u k acc := rfl
  rw [this, frc_eq, frc_eq, bif_beq]; rfl

lemma BD.Ok.fld_wave (h : d.Ok g D p) (k u : ℕ) :
    ((fld64 d.T ((k * u + if k % 2 = 0 then 3 * d.q else 0) % d.M) : ℕ) : ℝ) ≤ (wave k (2 * π * (k * u : ℕ) / d.M) + 1) * D + d.et := by
  have M0 := h.M0
  have D0 := h.hD.pos
  set j := k * u + if k % 2 = 0 then 3 * d.q else 0 with hj
  have t := (abs_le.1 (show |(sv d.T DD (j % d.M) - sin (2 * π * j / d.M)) * D| ≤ d.et by rw [abs_mul, abs_of_pos D0]; exact h.T j)).2
  have s : sv d.T DD (j % d.M) * D = fld64 d.T (j % d.M) - D := by unfold sv; rw [← h.hD.eq]; field_simp
  have w : sin (2 * π * j / d.M) = wave k (2 * π * (k * u : ℕ) / d.M) := by
    unfold wave
    by_cases e : k % 2 = 0
    · rw [ite_eq_left (Nat.even_iff.2 e), hj, ite_eq_left e]
      have hq : (d.M : ℝ) = 4 * d.q := by exact_mod_cast h.hq.symm
      have q0 : (d.q : ℝ) ≠ 0 := by rintro e; rw [hq, e] at M0; simp at M0
      have : 2 * π * ((k * u + 3 * d.q : ℕ) : ℝ) / d.M = 2 * π * (k * u : ℕ) / d.M + π / 2 + π := by
        rw [hq]; push_cast; field_simp; ring
      rw [this, sin_add_pi, sin_add_pi_div_two]
    · rw [ite_eq_right (fun h => e (Nat.even_iff.1 h)), hj, ite_eq_right e, add_zero]
  rw [sub_mul, s, w] at t
  linarith

lemma BD.Ok.colU (h : d.Ok g D p) (u : ℕ) (As : List ℕ) : ∀ k acc : ℕ, ((colU d As u k acc : ℕ) : ℝ) ≤
    acc + dot (fun k => wave k (2 * π * (k * u : ℕ) / d.M)) As k * D + (As.sum : ℕ) * (D + d.et) := by
  induction As with
  | nil => intro k acc; rw [colU_nil, dot]; simp
  | cons A As ih =>
    intro k acc
    rw [colU_cons]
    refine (ih _ _).trans ?_
    have f := mul_le_mul_of_nonneg_left (h.fld_wave k u) (Nat.cast_nonneg (α := ℝ) A)
    rw [dot, List.sum_cons]
    push_cast at f ⊢; linarith

lemma dot_congr {x y : ℕ → ℝ} (h : ∀ k, x k = y k) (As : List ℕ) (k : ℕ) : dot x As k = dot y As k := by rw [funext h]

/-! ### A row -/

lemma wave_period (k u v M : ℕ) (hM : 0 < M) {x : ℝ} (h : (u : ℝ) = x + M * v) : wave k (2 * π * (k * u : ℕ) / M) = wave k (2 * π * k * x / M) := by
  have m : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have : 2 * π * ((k * u : ℕ) : ℝ) / M = 2 * π * k * x / M + (k * v : ℕ) * (2 * π) := by push_cast; rw [h]; field_simp
  rw [this]; unfold wave; rw [cos_add_nat_mul_two_pi, sin_add_nat_mul_two_pi]

lemma BD.Ok.tailU (h : d.Ok g D p) {i : ℕ} (hi : 2 * g.I₀ ≤ d.L * g.G + 2 * i) :
    exp (-(2 * ((d.L : ℝ) / 2 + ((i : ℝ) - g.I₀) / g.G) ^ 2)) * D ≤ tailU g d i := by
  have G0 : (0 : ℝ) < g.G := by exact_mod_cast h.G0
  unfold KSums.tailU
  rw [frc_eq]
  refine expUp_le h.hD ?_
  set U := d.L * g.G + 2 * i - 2 * g.I₀ with hU
  have eU : (U : ℝ) = 2 * g.G * ((d.L : ℝ) / 2 + ((i : ℝ) - g.I₀) / g.G) := by
    rw [hU, Nat.cast_sub hi]; push_cast; field_simp; ring
  have k : ((Nat.div (U * U * DD) (2 * (g.G * g.G)) : ℕ) : ℝ) ≤ ((U * U * DD : ℕ) : ℝ) / ((2 * (g.G * g.G) : ℕ) : ℝ) := Nat.cast_div_le
  refine k.trans (le_of_eq ?_)
  rw [Nat.cast_mul (U * U), ← h.hD.eq]
  push_cast; rw [eU]; field_simp

/-- What `constOK` says. -/
lemma BD.Ok.const (h : d.Ok g D p) (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) {m n c SA K : ℕ} {As : List ℕ}
    (hk : constOK d (d.f * g.G) m n c As SA K = true) (z : ℝ) : 0 < n ∧ 2 * n * m ≤ d.M ∧ 0 < m ∧ m ≤ d.f * g.G ∧ As.sum = SA ∧
    (K : ℝ) + dot (fun k => wave k (freq d.L k * z)) As 1 + SA * d.et / D ≤
      (1 / 2 - 1 / (2 * n) + ∑ k ∈ Ico 1 (2 * n), trm p (rr (d.f * g.G) m) d.L n z k) * D := by
  have D0 := h.hD.pos
  have eD := h.hD.eq
  unfold constOK at hk
  simp only [Bool.and_eq_true, ble_iff] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩ := hk
  have a1 := Nat.eq_of_beq_eq_true a1
  have a2 := Nat.eq_of_beq_eq_true a2
  have a3 := Nat.eq_of_beq_eq_true a3
  have n0 : 0 < n := Nat.le_of_ble_eq_true a4
  have m0 : 0 < m := Nat.le_of_ble_eq_true a6
  refine ⟨n0, a5, m0, a7, a2, ?_⟩
  generalize hr : KSums.rowU d (d.f * g.G) m n c As 1 0 = R at a8
  cases R with
  | none => cases a8
  | some E =>
    have a8 := of_decide_eq_true a8
    have r := h.rowU h0 h1 m0 a7 n0 a3 z As 1 0 E one_pos (by omega) hr
    have n1 : (0 : ℝ) < n := by exact_mod_cast n0
    generalize DD = N at eD a8
    have N0 : 0 < N := by rw [eD] at D0; exact_mod_cast D0
    have b1 : (N : ℝ) / (2 * n) ≤ (N / (2 * n) + 1 : ℕ) := by
      rw [div_le_iff₀ (by positivity)]; exact_mod_cast le_div_succ_mul N (by omega : 0 < 2 * n)
    have b2 : (SA * d.et : ℝ) / N ≤ (SA * d.et / N + 1 : ℕ) := by
      rw [div_le_iff₀ (by exact_mod_cast N0)]; exact_mod_cast le_div_succ_mul (SA * d.et) N0
    have b3 : ((N / 2 : ℕ) : ℝ) ≤ N / 2 := by exact_mod_cast (Nat.cast_div_le (α := ℝ) (m := N) (n := 2))
    have a8' := (Int.cast_le (R := ℝ)).2 a8
    simp only [Int.cast_add, Int.cast_natCast] at a8'
    rw [Int.cast_zero, add_zero] at r
    have e : (1 / 2 - 1 / (2 * n) + ∑ k ∈ Ico 1 (2 * n), trm p (rr (d.f * g.G) m) d.L n z k) * D =
        N / 2 - N / (2 * n) + (∑ k ∈ Ico 1 (2 * n), trm p (rr (d.f * g.G) m) d.L n z k) * D := by rw [add_mul, eD]; ring
    rw [eD] at r; rw [e, eD]
    linarith

/-- One entry by the trigonometric bound. -/
lemma BD.Ok.trig (h : d.Ok g D p) (h0 : 0 < p) (h1 : p ≤ 1 / 2) (hv : 1 / 6 ≤ p * (1 - p)) {m n c SA K i v : ℕ} {As : List ℕ}
    (hk : constOK d (d.f * g.G) m n c As SA K = true) (ht : trigOK g d As SA K i v = true) {l : List ℝ} (hl : sq2 l = 1)
    (hw : ∀ w ∈ l, |w| ≤ 1 / rr (d.f * g.G) m) : (v : ℝ) / 65536 ≤ pr p l (((i : ℝ) - g.I₀) / g.G) := by
  have D0 := h.hD.pos
  have eD := h.hD.eq
  have M0 := h.M0
  have G0 : (0 : ℝ) < g.G := by exact_mod_cast h.G0
  have L0 : (0 : ℝ) < d.L := by exact_mod_cast h.L0
  have f0 : (0 : ℝ) < d.f := by exact_mod_cast h.f0
  obtain ⟨n0, a5, m0, a7, a2, k⟩ := h.const h0.le h1 hk (((i : ℝ) - g.I₀) / g.G)
  have m1 : (0 : ℝ) < m := by exact_mod_cast m0
  unfold trigOK at ht
  simp only [Bool.and_eq_true, ble_iff] at ht
  obtain ⟨t1, t2⟩ := ht
  have hz : -((d.L : ℝ) / 2) ≤ ((i : ℝ) - g.I₀) / g.G := by
    have : (2 * g.I₀ : ℝ) ≤ d.L * g.G + 2 * i := by exact_mod_cast t1
    rw [le_div_iff₀ G0]; linarith
  have hN : (2 * n : ℝ) ≤ d.L * rr (d.f * g.G) m := by
    have : (2 * n * m : ℝ) ≤ d.f * d.L * g.G := by have := a5; rw [h.hM] at this; exact_mod_cast this
    rw [rr, mul_div_assoc', le_div_iff₀ m1]; push_cast; linarith
  have hr : 1 ≤ rr (d.f * g.G) m := by rw [rr, one_le_div m1]; exact_mod_cast a7
  refine le_trans ?_ (base_le_pr h0 h1 hv hr n0 L0 hN hz hl hw)
  have tl := h.tailU t1
  have cU := h.colU (d.f * (i + d.M - g.I₀)) As 1 0
  have eu : ((d.f * (i + d.M - g.I₀) : ℕ) : ℝ) = d.f * ((i : ℝ) - g.I₀) + d.M * d.f := by
    rw [Nat.cast_mul, Nat.cast_sub (h.hI.trans (Nat.le_add_left _ _))]; push_cast; ring
  rw [dot_congr (y := fun k => wave k (freq d.L k * (((i : ℝ) - g.I₀) / g.G))) (fun k => by
    rw [wave_period k _ d.f d.M (by exact_mod_cast M0) eu]
    congr 1; rw [h.hM, freq]; push_cast; field_simp) As 1, a2] at cU
  generalize dot _ As 1 = X at k cU
  rw [← sub_nonneg]
  refine nonneg_of_mul_nonneg_left ?_ D0
  have eb : base p (rr (d.f * g.G) m) d.L n (((i : ℝ) - g.I₀) / g.G) = (1 / 2 - 1 / (2 * n) +
      ∑ k ∈ Ico 1 (2 * n), trm p (rr (d.f * g.G) m) d.L n (((i : ℝ) - g.I₀) / g.G) k) -
      exp (-(2 * ((d.L : ℝ) / 2 + ((i : ℝ) - g.I₀) / g.G) ^ 2)) := by
    unfold base trm; rw [sum_sub_distrib]; ring
  rw [eb, sub_mul, sub_mul]
  have e44 : D = 17592186044416 * 65536 := by rw [eD]; norm_num [DD]
  have ev : (v : ℝ) / 65536 * D = v * 17592186044416 := by rw [e44]; ring
  have t2' : ((v : ℝ) * 17592186044416 + KSums.tailU g d i + SA) * D ≤ K * D + (KSums.colU d As (d.f * (i + d.M - g.I₀)) 1 0 : ℕ) := by
    rw [eD]; generalize DD = N at t2; exact_mod_cast t2
  have t3 : (v : ℝ) * 17592186044416 + KSums.tailU g d i ≤ K + X + SA * d.et / D := by
    refine le_of_mul_le_mul_right ?_ D0
    have : (K + X + SA * d.et / D) * D = K * D + X * D + SA * d.et := by field_simp
    rw [this]; push_cast at cU; linarith
  rw [ev]; linarith

/-- **A base row is valid** for all lists whose first norm is at least `f G / m`. -/
theorem BD.Ok.base (h : d.Ok g D p) (h0 : 0 < p) (h1 : p ≤ 1 / 2) (hv : 1 / 6 ≤ p * (1 - p)) {p₁ p₂ : ℕ} {S : ℝ} (hb : Bias p₁ p₂ p S)
    (half : 2 * p₂ ≤ SS) {m n c SA K b b' : ℕ} {As : List ℕ} (hk : constOK d (d.f * g.G) m n c As SA K = true)
    (hr : baseOK g d p₂ As SA K b b' = true) {Q : ℝ} (hQ : rr (d.f * g.G) m ^ 2 ≤ Q) (N : ℕ) (hb' : TabVal p g N Q b') : TabVal p g N Q b := by
  intro l hN hl hw
  have G0 : (0 : ℝ) < g.G := by exact_mod_cast h.G0
  obtain ⟨-, -, m0, a7, -⟩ := h.const h0.le h1 hk 0
  have m1 : (0 : ℝ) < m := by exact_mod_cast m0
  have F1 : (0 : ℝ) < (d.f * g.G : ℕ) := by exact_mod_cast Nat.mul_pos h.f0 h.G0
  have r0 : 0 < rr (d.f * g.G) m := by unfold rr; positivity
  have p1 : p ≤ 1 := by linarith
  have hw' : ∀ w ∈ l, |w| ≤ 1 / rr (d.f * g.G) m := fun w hwl => by
    have a := hw w hwl
    have : w ^ 2 * rr (d.f * g.G) m ^ 2 ≤ 1 := (mul_le_mul_of_nonneg_left hQ (sq_nonneg w)).trans a
    rw [le_div_iff₀ r0]
    refine (abs_le_of_sq_le_sq' ?_ zero_le_one).2
    rw [mul_pow, sq_abs, one_pow]; exact this
  unfold baseOK at hr
  have hr := allBelow_iff.1 hr
  have old : ∀ i ≤ g.I₁, fld b i ≤ fld b' i → (fld b i : ℝ) / 65536 ≤ pr p l (((i : ℝ) - g.I₀) / g.G) := fun i hi e => by
    refine le_trans ?_ (hb' l hN hl hw i hi _ (by rw [div_mul_cancel₀ _ G0.ne']))
    have : (fld b i : ℝ) ≤ fld b' i := by exact_mod_cast e
    gcongr
  have key : ∀ i ≤ g.I₁, (fld b i : ℝ) / 65536 ≤ pr p l (((i : ℝ) - g.I₀) / g.G) := by
    intro i
    induction i with
    | zero =>
      intro hi
      have e := hr 0 (by omega)
      rw [frc_eq] at e
      simp only [Bool.or_eq_true, Bool.and_eq_true] at e
      rcases e with ((e | e) | e) | e
      · exact old _ hi ((ble_iff _ _).1 e)
      · exact absurd e.1 (by decide)
      · exact cantOK_le hb half h0.le p1 h.G0 e hl
      · exact h.trig h0 h1 hv hk e hl hw'
    | succ i ih =>
      intro hi
      have e := hr (i + 1) (by omega)
      rw [frc_eq] at e
      simp only [Bool.or_eq_true, Bool.and_eq_true] at e
      rcases e with ((e | e) | e) | e
      · exact old _ hi ((ble_iff _ _).1 e)
      · have c : fld b (i + 1) ≤ fld b i := (ble_iff _ _).1 e.2
        refine le_trans ?_ ((ih (by omega)).trans (pr_mono h0.le p1 l ?_))
        · have : (fld b (i + 1) : ℝ) ≤ fld b i := by exact_mod_cast c
          gcongr
        · push_cast; gcongr; linarith
      · exact cantOK_le hb half h0.le p1 h.G0 e hl
      · exact h.trig h0 h1 hv hk e hl hw'
  intro i hi z hz
  exact (key i hi).trans (pr_mono h0.le p1 l (by rw [div_le_iff₀ G0]; exact hz))

end

end KSums
