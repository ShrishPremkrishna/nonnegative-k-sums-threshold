import KSums.SearchSound
import KSums.Tie

/-!
# Soundness of the tie problems and of the search with ties
-/

namespace KSums

open Real

noncomputable section

variable {C : SC} {p S t L s₁ : ℝ}

/-! ### Values of forms and problems -/

/-- The value of a form. -/
def fv (p : ℝ) : List Co → List ℝ → ℝ
  | c :: f, y :: ys => ((c.g : ℝ) - p * c.sg) * y + fv p f ys
  | _, _ => 0

/-- The mean over the outcomes, or over those with bit `i - 1` equal to 1. -/
def Bs.F (p : ℝ) (X : List Co → ℝ) : Bs → ℕ → ℝ
  | .val v, _ => (v : ℝ) / 65536
  | .act f, _ => X f
  | .nd l r, 0 => (1 - p) * l.F p X 0 + p * r.F p X 0
  | .nd _ r, 1 => r.F p X 0
  | .nd l r, i + 2 => (1 - p) * l.F p X (i + 1) + p * r.F p X (i + 1)

/-- The claim of a problem for the variables `y` and the rest `l`. -/
def Prob.Good (K : Prob) (p t L : ℝ) : Goal := fun y l =>
  t < K.b.F p (fun f => pr p l (fv p f y)) 0 ∨ ∃ i, posAt K.pos i = true ∧ 1 - L ≤ K.b.F p (fun f => pr p l (fv p f y)) (i + 1)

/-- The problem is proved: for every bias of the box, all variables and all rests. -/
def SC.TieOK (C : SC) (K : Prob) : Prop := ∀ p S t L, C.Ok p S t L → ∀ y l, y.length = K.d → K.Good p t L y l

lemma V_le {m : ℕ → ℕ → ℕ} (hm : ∀ {u v : ℕ} {A B : ℝ}, (u : ℝ) / 65536 ≤ A → (v : ℝ) / 65536 ≤ B → (m u v : ℝ) / 65536 ≤ (1 - p) * A + p * B)
    {X : List Co → ℕ} {Y : List Co → ℝ} (h : ∀ f, (X f : ℝ) / 65536 ≤ Y f) (b : Bs) : ∀ i, (b.V m X i : ℝ) / 65536 ≤ b.F p Y i := by
  induction b with
  | val v => intro i; exact le_of_eq rfl
  | act f => intro i; exact h f
  | nd l r il ir =>
    intro i
    rcases i with _ | _ | i
    · exact hm (il 0) (ir 0)
    · exact ir 0
    · exact hm (il (i + 1)) (ir (i + 1))

lemma win_ok (hC : C.Ok p S t L) {K : Prob} {X : List Co → ℕ} {y l : List ℝ} {q₁ q₂ i : ℕ} (e1 : q₁ = SS - C.p₁) (e2 : q₂ = SS - C.p₂)
    (h : K.win C.T C.L₁ (mixi C.p₁ C.p₂ q₁ q₂) X i = true) (hX : ∀ f, (X f : ℝ) / 65536 ≤ pr p l (fv p f y)) : K.Good p t L y l := by
  have hb4 : Bias4 C.p₁ C.p₂ q₁ q₂ p S := ⟨hC.b, hC.p0, by linarith [hC.half], e1, e2⟩
  have k := V_le (p := p) (m := mixi C.p₁ C.p₂ q₁ q₂) (fun a b => mixi_le hb4 a b) hX K.b
  rcases i with _ | i
  · left
    have h : C.T < K.b.V (mixi C.p₁ C.p₂ q₁ q₂) X 0 := blt_lt h
    refine lt_of_lt_of_le ?_ (k 0)
    rw [lt_div_iff₀ (by norm_num)]
    have : (C.T : ℝ) + 1 ≤ K.b.V (mixi C.p₁ C.p₂ q₁ q₂) X 0 := by exact_mod_cast h
    linarith [hC.ht]
  · right
    have h : (posAt K.pos i && Nat.ble 65536 (Nat.add (K.b.V (mixi C.p₁ C.p₂ q₁ q₂) X (i + 1)) C.L₁)) = true := h
    rw [Bool.and_eq_true] at h
    refine ⟨i, h.1, le_trans ?_ (k (i + 1))⟩
    have h2 : (65536 : ℝ) ≤ K.b.V (mixi C.p₁ C.p₂ q₁ q₂) X (i + 1) + C.L₁ := by exact_mod_cast Nat.le_of_ble_eq_true h.2
    have := hC.hL
    rw [le_div_iff₀ (by norm_num)]
    rw [div_le_iff₀ (by norm_num)] at this
    linarith

lemma Kd.n_eq (k : Kd) {p₁ q₁ : ℕ} (eS : S = (SS : ℕ)) (e : (q₁ : ℝ) = S - p₁) : (k.n p₁ q₁ : ℝ) = k.g * S - p₁ * k.sg := by
  cases k <;> simp only [Kd.g, Kd.sg] <;> push_cast
  · change ((0 : ℕ) : ℝ) = _; simp
  · change (p₁ : ℝ) = _; ring
  · change (q₁ : ℝ) = _; rw [e]; ring
  · change ((SS : ℕ) : ℝ) = _; rw [← eS]; ring
  · change ((SS + p₁ : ℕ) : ℝ) = _; rw [Nat.cast_add, ← eS]; ring

lemma dotV_le {p₁ p₂ q₁ q₂ : ℕ} (hb : Bias4 p₁ p₂ q₁ q₂ p S) {k : ℕ → ℕ → ℕ → ℕ → ℕ} {l : List ℝ} (hk : LOk2 k p₁ p₂ p S l) (f : List Co) :
    ∀ {ys : List WI} {y : List ℝ} {P M P' M' : ℕ} {α β : ℝ}, By S ys y → (P : ℝ) - M ≤ α * S - p₁ * β → (P' : ℝ) - M' ≤ α * S - p₂ * β →
      (dotV p₁ p₂ q₁ q₂ k f ys P M P' M' : ℝ) / 65536 ≤ pr p l ((α - p * β) / S + fv p f y) := by
  have S0 := hb.b.S0
  have eS := hb.b.eS
  induction f with
  | nil =>
    intro ys y P M P' M' α β _ h h'
    have : fv p [] y = 0 := by cases y <;> rfl
    rw [this, add_zero]
    exact hk _ _ _ _ _ _ h h'
  | cons c f ih =>
    intro ys y P M P' M' α β hy h h'
    cases ys with
    | nil =>
      have := pr_nonneg hb.h0 hb.h1 l ((α - p * β) / S + fv p (c :: f) y)
      simpa [dotV] using this
    | cons w ys =>
      cases y with
      | nil => exact hy.elim
      | cons y yt =>
        obtain ⟨c1, c2, c3⟩ := hy
        have n1 := c.k.n_eq eS hb.q1
        have n2 := c.k.n_eq eS hb.q2
        have a1 := mul_le_mul_of_nonneg_left c1 (Nat.cast_nonneg (α := ℝ) (c.k.n p₁ q₁))
        have a1' := mul_le_mul_of_nonneg_left c1 (Nat.cast_nonneg (α := ℝ) (c.k.n p₂ q₂))
        have a2 := mul_le_mul_of_nonneg_left c2 (Nat.cast_nonneg (α := ℝ) (c.k.n p₁ q₁))
        have a2' := mul_le_mul_of_nonneg_left c2 (Nat.cast_nonneg (α := ℝ) (c.k.n p₂ q₂))
        have e : (α - p * β) / S + fv p (c :: f) (y :: yt) = (α + c.g * y * S - p * (β + c.sg * y * S)) / S + fv p f yt := by
          simp only [fv]; field_simp; ring
        rw [e]
        have e8 : ((8 * SS : ℕ) : ℝ) = 8 * S := by rw [Nat.cast_mul, ← eS]; norm_num
        have r1 : (c.k.n p₁ q₁ : ℝ) * ((y + 8) * S) = c.k.n p₁ q₁ * (8 * S) + (c.k.g * S - p₁ * c.k.sg) * (y * S) := by rw [← n1]; ring
        have r2 : (c.k.n p₂ q₂ : ℝ) * ((y + 8) * S) = c.k.n p₂ q₂ * (8 * S) + (c.k.g * S - p₂ * c.k.sg) * (y * S) := by rw [← n2]; ring
        rw [r1] at a1 a2
        rw [r2] at a1' a2'
        obtain ⟨s, kd⟩ := c
        cases s
        · change ((frc (kd.n p₁ q₁) fun a => frc (kd.n p₂ q₂) fun a' => frc (P + a * (8 * SS)) fun P => frc (M + a * w.hi) fun M =>
            frc (P' + a' * (8 * SS)) fun P' => frc (M' + a' * w.hi) fun M' => dotV p₁ p₂ q₁ q₂ k f ys P M P' M' : ℕ) : ℝ) / 65536 ≤ _
          simp only [frc_eq]
          simp only [Co.g, Co.sg, Bool.cond_false]
          refine ih c3 ?_ ?_ <;> rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, e8, Nat.cast_mul] <;> push_cast <;> linarith
        · change ((frc (kd.n p₁ q₁) fun a => frc (kd.n p₂ q₂) fun a' => frc (P + a * w.lo) fun P => frc (M + a * (8 * SS)) fun M =>
            frc (P' + a' * w.lo) fun P' => frc (M' + a' * (8 * SS)) fun M' => dotV p₁ p₂ q₁ q₂ k f ys P M P' M' : ℕ) : ℝ) / 65536 ≤ _
          simp only [frc_eq]
          simp only [Co.g, Co.sg, Bool.cond_true]
          refine ih c3 ?_ ?_ <;> rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, e8] <;> linarith

/-! ### Entering a problem -/

/-- `∑ c x`. -/
def lin : List ℤ → List ℝ → ℝ
  | c :: cs, x :: xs => c * x + lin cs xs
  | _, _ => 0

lemma lin_axpy (g : ℤ) : ∀ (u v : List ℤ) (x : List ℝ), lin (axpy g u v) x = g * lin u x + lin v x := by
  intro u
  induction u with
  | nil => intro v x; simp [axpy, lin]
  | cons a u ih =>
    intro v x
    cases v <;> cases x <;> simp only [axpy, lin, ih, Int.cast_mul, Int.cast_add] <;> ring

lemma lin_eqP : ∀ {u v : List ℤ} (x : List ℝ), eqP u v = true → lin u x = lin v x := by
  intro u
  induction u with
  | nil =>
    intro v
    induction v with
    | nil => intro x _; rfl
    | cons b v ih =>
      intro x h
      simp only [eqP, zeros, Bool.and_eq_true, decide_eq_true_eq] at h ih
      cases x with
      | nil => rfl
      | cons a x => have := ih x h.2; simp only [lin, h.1] at this ⊢; rw [← this]; simp
  | cons a u ih =>
    intro v x h
    cases v with
    | nil =>
      simp only [eqP, Bool.and_eq_true, decide_eq_true_eq] at h
      cases x with
      | nil => rfl
      | cons c x => have := ih x h.2; simp only [lin, h.1, this]; simp
    | cons b v =>
      simp only [eqP, Bool.and_eq_true, decide_eq_true_eq] at h
      cases x with
      | nil => rfl
      | cons c x => simp only [lin, h.1, ih x h.2]

lemma fv_comb (p : ℝ) (x : List ℝ) : ∀ (f : List Co) (u : List (List ℤ)),
    fv p f (u.map (lin · x)) = lin (comb Co.g f u) x - p * lin (comb Co.sg f u) x := by
  intro f
  induction f with
  | nil => intro u; cases u <;> simp [fv, comb, lin]
  | cons c f ih =>
    intro u
    cases u with
    | nil => simp [fv, comb, lin]
    | cons a u => simp only [List.map_cons, fv, comb, lin_axpy, ih]; ring

/-- The mean of the head `x` with the rest `r`, or over the outcomes with bit `i - 1` equal to 1, at the offset `z`. -/
def Ms (p : ℝ) (r : List ℝ) : List ℝ → ℕ → ℝ → ℝ
  | [], _, z => pr p r z
  | x :: xs, 0, z => (1 - p) * Ms p r xs 0 (z - p * x) + p * Ms p r xs 0 (z + (1 - p) * x)
  | x :: xs, 1, z => Ms p r xs 0 (z + (1 - p) * x)
  | x :: xs, i + 2, z => (1 - p) * Ms p r xs (i + 1) (z - p * x) + p * Ms p r xs (i + 1) (z + (1 - p) * x)

lemma Ms_zero (r : List ℝ) : ∀ (x : List ℝ) (z : ℝ), Ms p r x 0 z = pr p (x ++ r) z := by
  intro x
  induction x with
  | nil => intro z; rfl
  | cons a x ih => intro z; rw [Ms, ih, ih, List.cons_append, pr_cons]

lemma posOK_ok (S0 : 0 < S) (r : List ℝ) : ∀ {pos : List Bool} {ws : List WI} {as : List ℝ} {i : ℕ}, posOK pos ws = true → posAt pos i = true → Bd S ws as →
    ∃ w y, 0 < w ∧ (sgs ws as).Perm (w :: y) ∧ ∀ z, Ms p r (sgs ws as) (i + 1) z = pr p (y ++ r) (z + (1 - p) * w) := by
  intro pos
  induction pos with
  | nil => intro ws as i _ h; exact absurd h Bool.false_ne_true
  | cons b pos ih =>
    intro ws as i h hi hb
    cases ws with
    | nil => exact absurd h Bool.false_ne_true
    | cons w ws =>
      cases as with
      | nil => exact hb.elim
      | cons a as =>
        have h : ((Bool.rec (motive := fun _ => Bool) true (w.s && Nat.blt 0 w.lo) b) && posOK pos ws) = true := h
        rw [Bool.and_eq_true] at h
        obtain ⟨b0, b1, b2, b3⟩ := hb
        cases i with
        | zero =>
          have hi : b = true := hi
          subst hi
          have h1 : (w.s && Nat.blt 0 w.lo) = true := h.1
          rw [Bool.and_eq_true] at h1
          have lo : (0 : ℝ) < w.lo := by exact_mod_cast blt_lt h1.2
          have e : sg w a = a := by simp [sg, h1.1]
          refine ⟨a, sgs ws as, pos_of_mul_pos_left (lo.trans_le b1) S0.le, by rw [sgs, e], fun z => ?_⟩
          rw [sgs, e, Ms, Ms_zero]
        | succ i =>
          obtain ⟨v, y, v0, hp, hM⟩ := ih (i := i) h.2 hi b3
          refine ⟨v, sg w a :: y, v0, (hp.cons _).trans (List.Perm.swap _ _ _), fun z => ?_⟩
          rw [sgs, Ms, hM, hM, List.cons_append, pr_cons]
          rw [show z - p * sg w a + (1 - p) * v = z + (1 - p) * v - p * sg w a by ring,
            show z + (1 - p) * sg w a + (1 - p) * v = z + (1 - p) * v + (1 - p) * sg w a by ring]

lemma ent_ok {l : ℕ → ℕ → ℕ} {p₁ p₂ q₁ q₂ : ℕ} (hb : Bias4 p₁ p₂ q₁ q₂ p S) {r : List ℝ} (hl : LOk l p S r) {u : List (List ℤ)} (full : List ℝ) (b : Bs) :
    ∀ {ws : List WI} {as xs : List ℝ} {x s : List ℤ} {P M P' M' : ℕ}, ent l p₁ p₂ q₁ q₂ u b ws x s P M P' M' = true → Bd S ws as →
      full = (sgs ws as).reverse ++ xs → (P : ℝ) - M ≤ lin x xs * S * S - p₁ * (lin s xs * S) → (P' : ℝ) - M' ≤ lin x xs * S * S - p₂ * (lin s xs * S) →
      ∀ i, b.F p (fun f => pr p r (fv p f (u.map (lin · full)))) i ≤ Ms p r (sgs ws as) i (lin x xs - p * lin s xs) := by
  have S0 := hb.b.S0
  induction b with
  | val v =>
    intro ws as xs x s P M P' M' h hc ef h1 h2 i
    cases ws with
    | cons => exact absurd h Bool.false_ne_true
    | nil =>
      have h : (v : ℝ) ≤ ev l p₁ p₂ q₁ q₂ [] P M P' M' := by exact_mod_cast Nat.le_of_ble_eq_true h
      have k := ev_le hb hl (ws := []) (as := []) trivial P M P' M' _ _ h1 h2
      rw [show (lin x xs * S - p * (lin s xs * S)) / S = lin x xs - p * lin s xs by field_simp] at k
      have e : sgs [] as = [] := by cases as <;> rfl
      rw [e]
      change (v : ℝ) / 65536 ≤ pr p r _
      refine le_trans ?_ k
      gcongr
  | act f =>
    intro ws as xs x s P M P' M' h hc ef h1 h2 i
    cases ws with
    | cons => exact absurd h Bool.false_ne_true
    | nil =>
      have h : (Nat.beq f.length u.length && eqP (comb Co.g f u) x && eqP (comb Co.sg f u) s) = true := h
      simp only [Bool.and_eq_true] at h
      have e : sgs [] as = [] := by cases as <;> rfl
      rw [e] at ef ⊢
      change pr p r _ ≤ pr p r _
      rw [ef, List.reverse_nil, List.nil_append, fv_comb, lin_eqP _ h.1.2, lin_eqP _ h.2]
  | nd bl br il ir =>
    intro ws as xs x s P M P' M' h hc ef h1 h2 i
    cases ws with
    | nil => exact absurd h Bool.false_ne_true
    | cons w ws =>
      cases as with
      | nil => exact hc.elim
      | cons a as =>
        obtain ⟨a0, c1, c2, c3⟩ := hc
        have e1 := hb.q1
        have e2 := hb.q2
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
        have ef' : full = (sgs ws as).reverse ++ (sg w a :: xs) := by rw [ef, sgs, List.reverse_cons, List.append_assoc]; rfl
        -- the two halves
        have two : (∀ i, bl.F p (fun f => pr p r (fv p f (u.map (lin · full)))) i ≤ Ms p r (sgs ws as) i (lin x xs - p * lin s xs - p * sg w a)) ∧
            ∀ i, br.F p (fun f => pr p r (fv p f (u.map (lin · full)))) i ≤ Ms p r (sgs ws as) i (lin x xs - p * lin s xs + (1 - p) * sg w a) := by
          have z0 : lin (0 :: x) (sg w a :: xs) - p * lin (1 :: s) (sg w a :: xs) = lin x xs - p * lin s xs - p * sg w a := by
            simp only [lin]; push_cast; ring
          have z1 : lin (1 :: x) (sg w a :: xs) - p * lin (1 :: s) (sg w a :: xs) = lin x xs - p * lin s xs + (1 - p) * sg w a := by
            simp only [lin]; push_cast; ring
          rw [← z0, ← z1]
          obtain ⟨sw, lo, hi⟩ := w
          cases sw
          · have h : ((frc (P + p₁ * lo) fun P => frc (P' + p₂ * lo) fun P' => ent l p₁ p₂ q₁ q₂ u bl ws (0 :: x) (1 :: s) P M P' M') &&
              frc (M + q₁ * hi) fun M => frc (M' + q₂ * hi) fun M' => ent l p₁ p₂ q₁ q₂ u br ws (1 :: x) (1 :: s) P M P' M') = true := h
            simp only [frc_eq, Bool.and_eq_true] at h
            have e : sg ⟨false, lo, hi⟩ a = -a := by simp [sg]
            rw [e] at ef' ⊢
            dsimp only at *
            constructor
            · refine il h.1 c3 ef' ?_ ?_ <;> simp only [lin] <;> push_cast <;> linarith
            · refine ir h.2 c3 ef' ?_ ?_ <;> simp only [lin] <;> push_cast <;> (first | rw [e1] | rw [e2]) <;> linarith
          · have h : ((frc (M + p₁ * hi) fun M => frc (M' + p₂ * hi) fun M' => ent l p₁ p₂ q₁ q₂ u bl ws (0 :: x) (1 :: s) P M P' M') &&
              frc (P + q₁ * lo) fun P => frc (P' + q₂ * lo) fun P' => ent l p₁ p₂ q₁ q₂ u br ws (1 :: x) (1 :: s) P M P' M') = true := h
            simp only [frc_eq, Bool.and_eq_true] at h
            have e : sg ⟨true, lo, hi⟩ a = a := by simp [sg]
            rw [e] at ef' ⊢
            dsimp only at *
            constructor
            · refine il h.1 c3 ef' ?_ ?_ <;> simp only [lin] <;> push_cast <;> linarith
            · refine ir h.2 c3 ef' ?_ ?_ <;> simp only [lin] <;> push_cast <;> (first | rw [e1] | rw [e2]) <;> linarith
        have q0 : 0 ≤ 1 - p := by linarith [hb.h1]
        rcases i with _ | _ | i
        · exact add_le_add (mul_le_mul_of_nonneg_left (two.1 0) q0) (mul_le_mul_of_nonneg_left (two.2 0) hb.h0)
        · exact two.2 0
        · exact add_le_add (mul_le_mul_of_nonneg_left (two.1 (i + 1)) q0) (mul_le_mul_of_nonneg_left (two.2 (i + 1)) hb.h0)

lemma posLe_ok : ∀ {l m : List Bool} {i : ℕ}, posLe l m = true → posAt l i = true → posAt m i = true := by
  intro l
  induction l with
  | nil => intro m i _ h; exact absurd h Bool.false_ne_true
  | cons a l ih =>
    intro m i h hi
    cases m with
    | nil => exact absurd h Bool.false_ne_true
    | cons b m =>
      simp only [posLe, Bool.and_eq_true] at h
      cases i with
      | zero => have hi : a = true := hi; subst hi; have k : b = true := by simpa using h.1
                exact k
      | succ i => exact ih (i := i) h.2 hi

lemma posAt_lt : ∀ {l : List Bool} {i : ℕ}, posAt l i = true → i < l.length := by
  intro l
  induction l with
  | nil => intro i h; exact absurd h Bool.false_ne_true
  | cons a l ih => intro i h; cases i with
    | zero => simp
    | succ i => have := ih (i := i) h; simpa using this

lemma dotB_ok {p₁ p₂ q₁ q₂ : ℕ} (hb : Bias4 p₁ p₂ q₁ q₂ p S) {k : ℕ → ℕ → ℕ → ℕ → Bool} (f : List Co) :
    ∀ {ys : List WI} {y : List ℝ} {P M P' M' : ℕ} {α β : ℝ}, By S ys y → (P : ℝ) - M ≤ α * S - p₁ * β → (P' : ℝ) - M' ≤ α * S - p₂ * β →
      dotB p₁ p₂ q₁ q₂ k f ys P M P' M' = true → ∃ P M P' M', k P M P' M' = true ∧
        (P : ℝ) - M ≤ (α + lin (f.map Co.g) y * S) * S - p₁ * (β + lin (f.map Co.sg) y * S) ∧
        (P' : ℝ) - M' ≤ (α + lin (f.map Co.g) y * S) * S - p₂ * (β + lin (f.map Co.sg) y * S) := by
  have S0 := hb.b.S0
  have eS := hb.b.eS
  induction f with
  | nil =>
    intro ys y P M P' M' α β hy h h' g
    cases ys with
    | nil => exact ⟨P, M, P', M', g, by simpa [lin] using h, by simpa [lin] using h'⟩
    | cons => exact absurd g Bool.false_ne_true
  | cons c f ih =>
    intro ys y P M P' M' α β hy h h' g
    cases ys with
    | nil => exact absurd g Bool.false_ne_true
    | cons w ys =>
      cases y with
      | nil => exact hy.elim
      | cons y yt =>
        obtain ⟨c1, c2, c3⟩ := hy
        have n1 := c.k.n_eq eS hb.q1
        have n2 := c.k.n_eq eS hb.q2
        have a1 := mul_le_mul_of_nonneg_left c1 (Nat.cast_nonneg (α := ℝ) (c.k.n p₁ q₁))
        have a1' := mul_le_mul_of_nonneg_left c1 (Nat.cast_nonneg (α := ℝ) (c.k.n p₂ q₂))
        have a2 := mul_le_mul_of_nonneg_left c2 (Nat.cast_nonneg (α := ℝ) (c.k.n p₁ q₁))
        have a2' := mul_le_mul_of_nonneg_left c2 (Nat.cast_nonneg (α := ℝ) (c.k.n p₂ q₂))
        have eg : α + lin ((c :: f).map Co.g) (y :: yt) * S = α + c.g * y * S + lin (f.map Co.g) yt * S := by simp only [List.map_cons, lin]; ring
        have es : β + lin ((c :: f).map Co.sg) (y :: yt) * S = β + c.sg * y * S + lin (f.map Co.sg) yt * S := by simp only [List.map_cons, lin]; ring
        rw [eg, es]
        have e8 : ((8 * SS : ℕ) : ℝ) = 8 * S := by rw [Nat.cast_mul, ← eS]; norm_num
        have r1 : (c.k.n p₁ q₁ : ℝ) * ((y + 8) * S) = c.k.n p₁ q₁ * (8 * S) + (c.k.g * S - p₁ * c.k.sg) * (y * S) := by rw [← n1]; ring
        have r2 : (c.k.n p₂ q₂ : ℝ) * ((y + 8) * S) = c.k.n p₂ q₂ * (8 * S) + (c.k.g * S - p₂ * c.k.sg) * (y * S) := by rw [← n2]; ring
        rw [r1] at a1 a2
        rw [r2] at a1' a2'
        obtain ⟨s, kd⟩ := c
        cases s
        · have g : (frc (kd.n p₁ q₁) fun a => frc (kd.n p₂ q₂) fun a' => frc (P + a * (8 * SS)) fun P => frc (M + a * w.hi) fun M =>
            frc (P' + a' * (8 * SS)) fun P' => frc (M' + a' * w.hi) fun M' => dotB p₁ p₂ q₁ q₂ k f ys P M P' M') = true := g
          simp only [frc_eq] at g
          simp only [Co.g, Co.sg, Bool.cond_false]
          refine ih c3 ?_ ?_ g <;> rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, e8, Nat.cast_mul] <;> push_cast <;> linarith
        · have g : (frc (kd.n p₁ q₁) fun a => frc (kd.n p₂ q₂) fun a' => frc (P + a * w.lo) fun P => frc (M + a * (8 * SS)) fun M =>
            frc (P' + a' * w.lo) fun P' => frc (M' + a' * (8 * SS)) fun M' => dotB p₁ p₂ q₁ q₂ k f ys P M P' M') = true := g
          simp only [frc_eq] at g
          simp only [Co.g, Co.sg, Bool.cond_true]
          refine ih c3 ?_ ?_ g <;> rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, e8] <;> linarith

lemma fv_lin (p : ℝ) : ∀ (f : List Co) (y : List ℝ), fv p f y = lin (f.map Co.g) y - p * lin (f.map Co.sg) y := by
  intro f
  induction f with
  | nil => intro y; cases y <;> simp [fv, lin]
  | cons c f ih => intro y; cases y with
    | nil => simp [fv, lin]
    | cons a y => simp only [List.map_cons, fv, lin, ih]; ring

lemma entK_ok {l : ℕ → ℕ → ℕ} {p₁ p₂ q₁ q₂ : ℕ} (hb : Bias4 p₁ p₂ q₁ q₂ p S) {r : List ℝ} (hl : LOk l p S r) {u : List (List ℤ)} {ys ws : List WI}
    {y as : List ℝ} (hy : By S ys y) (hw : Bd S ws as) (b : Bs) : ∀ {b' : Bs} {pos : List Bool},
      entK (fun b' x s => ent l p₁ p₂ q₁ q₂ u b' ws x s) (fun f k => dotB p₁ p₂ q₁ q₂ k f ys 0 0 0 0) b b' pos = true → ∀ i ≤ pos.length,
        b'.F p (fun f => pr p r (fv p f (u.map (lin · ((sgs ws as).reverse ++ y))))) i ≤ b.F p (fun f => pr p (sgs ws as ++ r) (fv p f y)) i := by
  have S0 := hb.b.S0
  induction b with
  | val v =>
    intro b' pos h i hi
    cases b' with
    | val v' =>
      have h : (pos.isEmpty && Nat.ble v' v) = true := h
      rw [Bool.and_eq_true] at h
      have : (v' : ℝ) ≤ v := by exact_mod_cast Nat.le_of_ble_eq_true h.2
      change (v' : ℝ) / 65536 ≤ (v : ℝ) / 65536
      gcongr
    | act => have h : (pos.isEmpty && false) = true := h; simp at h
    | nd => have h : (pos.isEmpty && false) = true := h; simp at h
  | act f =>
    intro b' pos h i hi
    have h : (pos.isEmpty && dotB p₁ p₂ q₁ q₂ (ent l p₁ p₂ q₁ q₂ u b' ws (f.map Co.g) (f.map Co.sg)) f ys 0 0 0 0) = true := h
    rw [Bool.and_eq_true] at h
    have e : pos = [] := List.isEmpty_iff.1 h.1
    rw [e] at hi
    have hi : i = 0 := Nat.le_zero.1 hi
    subst hi
    obtain ⟨P, M, P', M', g, g1, g2⟩ := dotB_ok hb f (α := 0) (β := 0) hy (by simp) (by simp) h.2
    have k := ent_ok hb hl _ b' g hw rfl (by linarith) (by linarith) 0
    rw [Ms_zero, ← fv_lin] at k
    exact k
  | nd bl br il ir =>
    intro b' pos h i hi
    cases b' with
    | val => exact absurd h Bool.false_ne_true
    | act => exact absurd h Bool.false_ne_true
    | nd l' r' =>
      have h := (Bool.and_eq_true _ _).mp h
      have q0 : 0 ≤ 1 - p := by linarith [hb.h1]
      rcases i with _ | _ | i
      · exact add_le_add (mul_le_mul_of_nonneg_left (il h.1 0 (Nat.zero_le _)) q0) (mul_le_mul_of_nonneg_left (ir h.2 0 (Nat.zero_le _)) hb.h0)
      · exact ir h.2 0 (Nat.zero_le _)
      · have hi : i + 1 ≤ pos.tail.length := by rw [List.length_tail]; omega
        exact add_le_add (mul_le_mul_of_nonneg_left (il h.1 (i + 1) hi) q0) (mul_le_mul_of_nonneg_left (ir h.2 (i + 1) hi) hb.h0)

lemma Prob.leaf_ok (hC : C.Ok p S t L) (K : Prob) {Ks : List Prob} (hK : ∀ K ∈ Ks, C.TieOK K) {q₁ q₂ : ℕ} (e1 : q₁ = SS - C.p₁) (e2 : q₂ = SS - C.p₂) :
    (K.leaf C Ks q₁ q₂).Ok S (K.Good p t L) := by
  intro k i j r₂ r₁ ys ws T₁ T₂ c h y hy as b r b0 hc hb hr h1 h2
  have S0 := hC.b.S0
  have hb4 : Bias4 C.p₁ C.p₂ q₁ q₂ p S := ⟨hC.b, hC.p0, by linarith [hC.half], e1, e2⟩
  unfold Prob.leaf at h
  rw [Bool.and_eq_true, frc_eq] at h
  have lk := look_le hC h.1 h1 h2 fun v hv => (mul_le_mul_of_nonneg_right (hr v hv) S0.le).trans hb
  have h := h.2
  cases k with
  | zero =>
    obtain ⟨K', KK, h⟩ := pick_ok h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨k1, k2⟩, k3⟩ := h
    have e := entK_ok hb4 lk hy (hc.bd b0) K.b k3
    rcases hK K' KK p S t L hC (K'.u.map (lin · ((sgs ws as).reverse ++ y))) r (by rw [List.length_map]; exact Nat.eq_of_beq_eq_true k1) with g | ⟨i, g1, g2⟩
    · exact Or.inl (g.trans_le (e 0 (Nat.zero_le _)))
    · have g1 := posLe_ok k2 g1
      exact Or.inr ⟨i, g1, g2.trans (e (i + 1) (posAt_lt g1))⟩
  | succ k =>
    refine win_ok (i := k) hC e1 e2 h fun f => ?_
    have := dotV_le hb4 (ev_le hb4 lk (hc.bd b0)) f (P := 0) (M := 0) (P' := 0) (M' := 0) (α := 0) (β := 0) hy (by simp) (by simp)
    simpa using this

/-! ### Scaling -/

lemma fv_smul (p c : ℝ) (f : List Co) : ∀ y, fv p f (y.map (c * ·)) = c * fv p f y := by
  induction f with
  | nil => intro y; cases y <;> simp [fv]
  | cons a f ih =>
    intro y
    cases y with
    | nil => simp [fv]
    | cons b y => simp only [List.map_cons, fv, ih]; ring

lemma Prob.Good.of_smul {K : Prob} {c : ℝ} (hc : 0 < c) {y l : List ℝ} (h : K.Good p t L (y.map (c * ·)) (l.map (c * ·))) : K.Good p t L y l := by
  unfold Prob.Good at h ⊢
  simpa only [fv_smul, pr_smul p hc] using h

lemma By.cube {S : ℝ} (S0 : 0 < S) (eS : S = (SS : ℕ)) : ∀ {y : List ℝ}, (∀ v ∈ y, |v| ≤ 8) → By S (cube y.length) y := by
  intro y
  induction y with
  | nil => intro _; trivial
  | cons a y ih =>
    intro h
    have ha := abs_le.1 (h a List.mem_cons_self)
    refine ⟨?_, ?_, ih fun v hv => h v (List.mem_cons_of_mem _ hv)⟩
    · rw [Nat.cast_zero]; exact mul_nonneg (by linarith) S0.le
    · change (a + 8) * S ≤ ((16 * SS : ℕ) : ℝ)
      rw [Nat.cast_mul, ← eS]; push_cast; exact mul_le_mul_of_nonneg_right (by linarith) S0.le

lemma seven {a S : ℝ} (S0 : 0 < S) (eS : S = (SS : ℕ)) (h : |a| ≤ 1) : ((7 * SS : ℕ) : ℝ) ≤ (a + 8) * S ∧ (a + 8) * S ≤ ((9 * SS : ℕ) : ℝ) := by
  have h := abs_le.1 h
  rw [Nat.cast_mul, Nat.cast_mul, ← eS]; push_cast
  exact ⟨mul_le_mul_of_nonneg_right (by linarith) S0.le, mul_le_mul_of_nonneg_right (by linarith) S0.le⟩

lemma By.sevens {S : ℝ} (S0 : 0 < S) (eS : S = (SS : ℕ)) : ∀ {y : List ℝ}, (∀ v ∈ y, |v| ≤ 1) →
    By S (Nat.rec (motive := fun _ => List WI) [] (fun _ l => ⟨true, 7 * SS, 9 * SS⟩ :: l) y.length) y := by
  intro y
  induction y with
  | nil => intro _; trivial
  | cons a y ih =>
    intro h
    exact ⟨(seven S0 eS (h a List.mem_cons_self)).1, (seven S0 eS (h a List.mem_cons_self)).2, ih fun v hv => h v (List.mem_cons_of_mem _ hv)⟩

lemma By.face {S : ℝ} (S0 : 0 < S) (eS : S = (SS : ℕ)) : ∀ {y : List ℝ} {v : ℝ}, (∀ w ∈ y, |w| ≤ 1) → v ∈ y → |v| = 1 →
    ∃ b < y.length, ∃ s, By S (face s y.length b) y := by
  intro y
  induction y with
  | nil => intro v _ h; cases h
  | cons a y ih =>
    intro v h hv v1
    by_cases ha : |a| = 1
    · rcases (abs_eq zero_le_one).1 ha with e | e
      · refine ⟨0, Nat.succ_pos _, true, ?_, ?_, By.sevens S0 eS fun w hw => h w (List.mem_cons_of_mem _ hw)⟩
        · change ((9 * SS : ℕ) : ℝ) ≤ _; rw [Nat.cast_mul, ← eS, e]; norm_num
        · change _ ≤ ((9 * SS : ℕ) : ℝ); rw [Nat.cast_mul, ← eS, e]; norm_num
      · refine ⟨0, Nat.succ_pos _, false, ?_, ?_, By.sevens S0 eS fun w hw => h w (List.mem_cons_of_mem _ hw)⟩
        · change ((7 * SS : ℕ) : ℝ) ≤ _; rw [Nat.cast_mul, ← eS, e]; norm_num
        · change _ ≤ ((7 * SS : ℕ) : ℝ); rw [Nat.cast_mul, ← eS, e]; norm_num
    · have hv : v ∈ y := by
        rcases List.mem_cons.1 hv with rfl | hv
        · exact absurd v1 ha
        · exact hv
      obtain ⟨b, hb, s, B⟩ := ih (fun w hw => h w (List.mem_cons_of_mem _ hw)) hv v1
      have k := seven S0 eS (h a List.mem_cons_self)
      exact ⟨b + 1, Nat.succ_lt_succ hb, s, k.1, k.2, B⟩

lemma SC.eval_eq (C : SC) (k : SC → ℕ → ℕ → Bool) : C.eval k = k C (SS - C.p₁) (SS - C.p₂) := by unfold SC.eval; simp only [frc_eq]; rfl

/-- **A run of the checker proves the problem**, given its inner problems. -/
theorem Prob.run_ok {K : Prob} {Ks : List Prob} {z : ℕ} {a : Tr} {fs : List (Tr × Tr)} (h0 : nth C.h 0 = 0) (hK : ∀ K ∈ Ks, C.TieOK K)
    (h : K.run C Ks z a fs = true) : C.TieOK K := by
  intro p S t L hC y l hy
  have S0 := hC.b.S0
  have eS := hC.b.eS
  unfold Prob.run at h
  rw [SC.eval_eq, frc_eq] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h3 := allBelow_iff.1 h3
  have lf := Prob.leaf_ok hC K hK (q₁ := SS - C.p₁) (q₂ := SS - C.p₂) rfl rfl
  have hp : ∀ (y l l' : List ℝ), l.Perm l' → K.Good p t L y l → K.Good p t L y l' := fun y l l' e g => by
    unfold Prob.Good at g ⊢; simpa only [pr_perm p e] using g
  by_cases y0 : ∀ v ∈ y, v = 0
  · refine win_ok hC rfl rfl h1 fun f => ?_
    have : ∀ (f : List Co) (y : List ℝ), (∀ v ∈ y, v = 0) → fv p f y = 0 := by
      intro f
      induction f with
      | nil => intro y _; cases y <;> rfl
      | cons c f ih =>
        intro y h
        cases y with
        | nil => rfl
        | cons a y => simp only [fv, h a List.mem_cons_self, ih y fun v hv => h v (List.mem_cons_of_mem _ hv), mul_zero, add_zero]
    rw [this f y y0]; exact hC.zero h0 l
  push Not at y0
  obtain ⟨v₀, hv₀, v0⟩ := y0
  obtain ⟨v, y', hp', hm⟩ := exists_max_abs (List.ne_nil_of_mem hv₀)
  have vy : v ∈ y := hp'.symm.subset List.mem_cons_self
  have vp : 0 < |v| := (abs_pos.2 v0).trans_le (hm v₀ hv₀)
  have cap : ∀ {c b : ℝ}, 0 ≤ b → c ^ 2 * sq2 l ≤ b ^ 2 → ∀ w ∈ l.map (c * ·), |w| ≤ b := fun {c b} b0 h w hw => by
    have := sq_le_sq2 hw
    rw [sq2_smul] at this
    exact abs_le_of_sq_le_sq (this.trans h) b0
  by_cases big : |v| ≤ 8 * √(sq2 l)
  · have ρ0 : 0 < √(sq2 l) := by linarith
    have ρ2 : √(sq2 l) ^ 2 = sq2 l := sq_sqrt (sq2_nonneg l)
    generalize √(sq2 l) = ρ at big ρ0 ρ2
    have c0 := inv_pos.2 ρ0
    have n1 : ρ⁻¹ ^ 2 * sq2 l = 1 := by rw [← ρ2]; field_simp
    refine Prob.Good.of_smul c0 ?_
    have cb : By S (cube K.d) (y.map (ρ⁻¹ * ·)) := by
      have := By.cube S0 eS (y := y.map (ρ⁻¹ * ·)) fun w hw => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw
        rw [abs_mul, abs_of_pos c0, inv_mul_le_iff₀ ρ0]; linarith [hm x hx]
      rwa [List.length_map, hy] at this
    exact Tr.sound S0 eS lf hp a h2 _ cb [] 1 _ zero_le_one (le_refl (1 : ℝ)) (by rw [one_mul, eS]) (cap zero_le_one (by rw [n1]; norm_num))
      (by rw [sq2_smul, n1, one_mul, eS]) (by rw [sq2_smul, n1, one_mul, eS])
  · have big := not_le.1 big
    have c0 := inv_pos.2 vp
    have s2 : |v|⁻¹ ^ 2 * sq2 l ≤ (1 / 8) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) big.le 2
      rw [mul_pow, sq_sqrt (sq2_nonneg l)] at this
      rw [inv_pow, inv_mul_le_iff₀ (by positivity)]; linarith
    refine Prob.Good.of_smul c0 ?_
    obtain ⟨b, hb, s, B⟩ := By.face S0 eS (y := y.map (|v|⁻¹ * ·)) (v := |v|⁻¹ * v) (fun w hw => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw
      rw [abs_mul, abs_inv, abs_abs, inv_mul_le_iff₀ vp, mul_one]; exact hm x hx) (List.mem_map.2 ⟨v, vy, rfl⟩)
      (by rw [abs_mul, abs_inv, abs_abs]; exact inv_mul_cancel₀ vp.ne')
    rw [List.length_map, hy] at hb B
    obtain ⟨f, -, h3⟩ := pick_ok (h3 b hb)
    rw [Bool.and_eq_true] at h3
    have e64 : S / 64 ≤ ((Nat.div SS 64 : ℕ) : ℝ) := by rw [eS]; norm_num [SS]
    have e8 : 1 / 8 * S ≤ ((Nat.div SS 8 : ℕ) : ℝ) := by rw [eS]; norm_num [SS]
    have t2 : sq2 (l.map (|v|⁻¹ * ·)) * S ≤ ((Nat.div SS 64 : ℕ) : ℝ) := by
      refine le_trans ?_ e64
      rw [sq2_smul]; have := mul_le_mul_of_nonneg_right s2 S0.le; linarith
    have t1 : ((0 : ℕ) : ℝ) ≤ sq2 (l.map (|v|⁻¹ * ·)) * S := by rw [Nat.cast_zero]; exact mul_nonneg (sq2_nonneg _) S0.le
    cases s
    · exact Tr.sound S0 eS lf hp f.1 h3.1 _ B [] (1 / 8) _ (by norm_num) (show (1 / 8 : ℝ) ≤ 1 by norm_num) e8 (cap (by norm_num) s2) t1 t2
    · exact Tr.sound S0 eS lf hp f.2 h3.2 _ B [] (1 / 8) _ (by norm_num) (show (1 / 8 : ℝ) ≤ 1 by norm_num) e8 (cap (by norm_num) s2) t1 t2

lemma SC.leafT_ok (hC : C.Ok p S t L) (hs : C.S1 p s₁) (hz : C.Zero p) {N : List Nd} (hN : ∀ n ∈ N, C.Cl n) {Ks : List Prob} (hK : ∀ K ∈ Ks, C.TieOK K) {q₁ q₂ : ℕ}
    (e1 : q₁ = SS - C.p₁) (e2 : q₂ = SS - C.p₂) : (C.leafT N Ks q₁ q₂).Ok S (fun _ l => Good p t L s₁ l) := by
  intro k i j r₂ r₁ ys ws T₁ T₂ c h
  cases k with
  | succ k => exact SC.leaf_ok hC hs hz hN e1 e2 k i j r₂ r₁ ys ws T₁ T₂ c h
  | zero =>
    intro y hy as b r b0 hc hb hr h1 h2
    have S0 := hC.b.S0
    have hb4 : Bias4 C.p₁ C.p₂ q₁ q₂ p S := ⟨hC.b, hC.p0, by linarith [hC.half], e1, e2⟩
    have h : (parOK (nth C.h j) T₁ T₂ c r₂ r₁ && frc (nth C.W j) fun w => pick Ks i fun K => Nat.beq K.u.length K.d &&
      posOK K.pos ws && ent (look C.g w r₂ r₁) C.p₁ C.p₂ q₁ q₂ K.u K.b ws [] [] 0 0 0 0) = true := h
    rw [Bool.and_eq_true, frc_eq] at h
    have lk := look_le hC h.1 h1 h2 fun v hv => (mul_le_mul_of_nonneg_right (hr v hv) S0.le).trans hb
    obtain ⟨K, KK, h⟩ := pick_ok h.2
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨k1, k2⟩, k3⟩ := h
    have hbd := hc.bd b0
    have e := ent_ok hb4 lk (sgs ws as).reverse K.b (xs := []) (x := []) (s := []) k3 hbd (by simp) (by simp [lin]) (by simp [lin])
    simp only [lin, mul_zero, sub_zero] at e
    rcases hK K KK p S t L hC (K.u.map (lin · (sgs ws as).reverse)) r (by rw [List.length_map]; exact Nat.eq_of_beq_eq_true k1) with g | ⟨i, g1, g2⟩
    · left; rw [← Ms_zero]; exact g.trans_le (e 0)
    · obtain ⟨w, v, w0, hp, hM⟩ := posOK_ok (p := p) S0 r k2 g1 hbd
      refine Or.inr (Or.inl ⟨w, v ++ r, hp.append_right r, w0, g2.trans ?_⟩)
      have := e (i + 1)
      rwa [hM, zero_add] at this

/-- **A run of the checker with ties proves its node**, given the nodes and the problems it refers to. -/
theorem SC.runT_ok {N : List Nd} {Ks : List Prob} {a : Tr} {n : Nd} (h0 : nth C.h 0 = 0) (hN : ∀ n ∈ N, C.Cl n) (hK : ∀ K ∈ Ks, C.TieOK K)
    (h : C.runT N Ks a n = true) : C.Cl n := by
  intro p S t L s₁ hC hs
  unfold SC.runT at h
  rw [SC.eval_eq] at h
  exact Tr.sound hC.b.S0 hC.b.eS (SC.leafT_ok hC hs (hC.zero h0) hN hK rfl rfl) (fun _ _ _ e g => g.perm e) a h

end

end KSums
