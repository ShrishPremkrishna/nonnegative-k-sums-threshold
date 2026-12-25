import KSums.Interface

/-!
# The parts give the theorems

No further assumption is used. The steps: the cover and the two zones give the uniform gap (`core_of_parts`); the comparison of
`k`-sets with independent trials and the two stability parts give the exact minimum for total zero (`exact_zero`); subtracting the
mean gives it for every nonnegative total.
-/

namespace KSums

open Finset Real

/-- Theorem A for lists, in the form that is used: a probability near the target forces a weight, or three weights of negative sum
with small remaining squares, that decide the event up to `δ`. -/
def Core (P : ℝ) : Prop :=
  ∀ δ > 0, ∃ γ > 0, ∀ p : ℝ, 1 / 4 ≤ p → p < P → ∀ l, pr p l 0 < tgt p + γ →
    (∃ w r, l.Perm (w :: r) ∧ 1 - δ ≤ pr p r ((1 - p) * w)) ∨
    ∃ a b c r, l.Perm (a :: b :: c :: r) ∧ a + b + c < 0 ∧ 10 * sq2 r ≤ (a + b + c) ^ 2 ∧ 1 - δ ≤ pr p r (-(p * (a + b + c)))

lemma ex_swap {E : Type*} [AddCommGroup E] [Module ℝ E] (p : ℝ) (f : ℝ → E) (v w : ℝ) (l : List ℝ) (x : ℝ) :
    ex p f (v :: w :: l) x = ex p f (w :: v :: l) x := by
  simp only [ex, smul_add, smul_smul]
  rw [show x - p * v - p * w = x - p * w - p * v by ring, show x - p * v + (1 - p) * w = x + (1 - p) * w - p * v by ring,
    show x + (1 - p) * v - p * w = x - p * w + (1 - p) * v by ring,
    show x + (1 - p) * v + (1 - p) * w = x + (1 - p) * w + (1 - p) * v by ring, mul_comm p (1 - p)]
  abel

lemma ex_perm {E : Type*} [AddCommGroup E] [Module ℝ E] (p : ℝ) (f : ℝ → E) {l l' : List ℝ} (h : l.Perm l') (x : ℝ) :
    ex p f l x = ex p f l' x := by
  induction h generalizing x with
  | nil => rfl
  | cons w _ ih => simp only [ex, ih]
  | swap v w l => exact ex_swap p f w v l x
  | trans _ _ h1 h2 => rw [h1, h2]

lemma pr_perm (p : ℝ) {l l' : List ℝ} (h : l.Perm l') (z : ℝ) : pr p l z = pr p l' z := ex_perm p _ h z

lemma pr_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (l : List ℝ) (z : ℝ) : 0 ≤ pr p l z := by
  have := ex_mono h0 h1 (f := fun _ => (0 : ℝ)) (g := fun y => if 0 ≤ y then 1 else 0) (fun y => by split_ifs <;> norm_num) l z
  rwa [ex_const] at this

lemma pr_le_one {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (l : List ℝ) (z : ℝ) : pr p l z ≤ 1 := by
  have := ex_mono h0 h1 (f := fun y => if 0 ≤ y then (1 : ℝ) else 0) (g := fun _ => 1) (fun y => by split_ifs <;> norm_num) l z
  rwa [ex_const] at this

lemma pr_zero_ge {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (w : ℝ) (l : List ℝ) (z : ℝ) :
    (1 - p) * pr p l (z - p * w) ≤ pr p (w :: l) z := by
  have := mul_nonneg h0 (pr_nonneg h0 h1 l (z + (1 - p) * w))
  simp only [pr, ex, smul_eq_mul] at this ⊢; linarith

lemma pr_one_ge {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (w : ℝ) (l : List ℝ) : p * pr p l ((1 - p) * w) ≤ pr p (w :: l) 0 := by
  have := mul_nonneg (sub_nonneg.2 h1) (pr_nonneg h0 h1 l (0 - p * w))
  simp only [pr, ex, smul_eq_mul, zero_add] at this ⊢; linarith

lemma pr_three_ge {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (a b c : ℝ) (l : List ℝ) :
    (1 - p) ^ 3 * pr p l (-(p * (a + b + c))) ≤ pr p (a :: b :: c :: l) 0 := by
  have q0 := sub_nonneg.2 h1
  have e := pr_zero_ge h0 h1 c l (0 - p * a - p * b)
  rw [show 0 - p * a - p * b - p * c = -(p * (a + b + c)) by ring] at e
  have e2 := (mul_le_mul_of_nonneg_left e q0).trans (pr_zero_ge h0 h1 b (c :: l) (0 - p * a))
  have e3 := (mul_le_mul_of_nonneg_left e2 q0).trans (pr_zero_ge h0 h1 a (b :: c :: l) 0)
  linarith

/-- A positive room for each member of a list gives one for all. -/
lemma exists_room {α : Type*} (bs : List α) (Q : α → ℝ → Prop) (hQ : ∀ B x y, x ≤ y → Q B y → Q B x)
    (h : ∀ B ∈ bs, ∃ γ > 0, Q B γ) : ∃ γ > 0, ∀ B ∈ bs, Q B γ := by
  induction bs with
  | nil => exact ⟨1, one_pos, by simp⟩
  | cons B bs ih =>
    obtain ⟨x, hx, h1⟩ := h B (by simp)
    obtain ⟨y, hy, h2⟩ := ih fun C hC => h C (by simp [hC])
    refine ⟨min x y, lt_min hx hy, fun C hC => ?_⟩
    rcases List.mem_cons.1 hC with rfl | hC
    · exact hQ _ _ _ (min_le_left _ _) h1
    · exact hQ _ _ _ (min_le_right _ _) (h2 C hC)

theorem core_of_parts {P : ℝ} (h1 : Part1) (h2 : Part2) (h3 : Part3) (hc : Cover P) : Core P := by
  intro δ hδ
  obtain ⟨bs, ok, cov⟩ := hc
  obtain ⟨γ, hγ, H⟩ := exists_room bs (fun B γ => ∀ p, B.p₁ ≤ p → p ≤ B.p₂ → ∀ l, pr p l 0 < tgt p + γ →
      (∃ w r, l.Perm (w :: r) ∧ 1 - δ ≤ pr p r ((1 - p) * w)) ∨
      ∃ a b c r, l.Perm (a :: b :: c :: r) ∧ a + b + c < 0 ∧ 10 * sq2 r ≤ (a + b + c) ^ 2 ∧
        1 - δ ≤ pr p r (-(p * (a + b + c))))
    (fun B x y hxy h p a b l hl => h p a b l (by linarith)) (fun B hB => by
      have o := ok B hB
      obtain ⟨κ, hκ, ht⟩ := o.target
      obtain ⟨η, hη, hz⟩ := o.zones δ hδ
      refine ⟨min κ η, lt_min hκ hη, fun p hp1 hp2 l hl => ?_⟩
      have p1 : 1 / 4 ≤ p := o.lo.trans hp1
      have p2 : p ≤ 1 / 3 := hp2.trans o.hi
      have l1 : pr p l 0 < tgt p + κ := hl.trans_le (by linarith [min_le_left κ η])
      have l2 : pr p l 0 < tgt p + η := hl.trans_le (by linarith [min_le_right κ η])
      rcases o.closed p hp1 hp2 l with g | ⟨w, r, hp, hw, g⟩ | ⟨a, b, c, r, hp, ha, hb, hc, g⟩
      · linarith [ht p hp1 hp2]
      · rw [pr_perm p hp] at l2
        exact Or.inl ⟨w, r, hp, (h2 h1 p B.h B.L₁ δ η p1 p2 hδ hη (o.half p hp1 hp2) (hz p hp1 hp2).1 w r hw g l2).le⟩
      · rw [pr_perm p hp] at l2
        refine Or.inr ⟨a, b, c, r, hp, by linarith, ?_, (h3 h1 p B.s₁ δ η p1 p2 hδ hη (hz p hp1 hp2).2 a b c r ha hb hc g l2).le⟩
        have := mul_le_mul_of_nonneg_right o.s_le (sq_nonneg (a + b + c))
        linarith)
  refine ⟨γ, hγ, fun p p1 p2 l hl => ?_⟩
  obtain ⟨B, hB, b1, b2⟩ := cov p p1 p2
  exact H B hB p b1 b2 l hl

/-! ### Samples from a population of nonnegative total -/

lemma dens_nonneg {n : ℕ} (k : ℕ) (A : Finset (Fin n) → Prop) : 0 ≤ dens k A := by unfold dens; positivity

lemma dens_mono {n : ℕ} (k : ℕ) {A A' : Finset (Fin n) → Prop} (h : ∀ S, #S = k → A S → A' S) : dens k A ≤ dens k A' := by
  classical
  unfold dens
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine Nat.cast_le.2 (card_le_card fun S hS => ?_)
  obtain ⟨u, v⟩ := mem_filter.1 hS
  exact mem_filter.2 ⟨u, h S (mem_powersetCard.1 u).2 v⟩

lemma dens_wins {n : ℕ} (k : ℕ) (x : Fin n → ℝ) : dens k (fun S => 0 ≤ ∑ i ∈ S, x i) = #(wins k x) / (n.choose k : ℝ) := by
  unfold dens wins; congr!

/-- Subtracting the mean. -/
noncomputable def cen {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ := x i - (∑ j, x j) / n

lemma sum_cen {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) : ∑ i, cen x i = 0 := by
  have : (n : ℝ) ≠ 0 := by positivity
  simp only [cen, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp; ring

lemma cen_le {n : ℕ} {x : Fin n → ℝ} (hx : 0 ≤ ∑ i, x i) (i : Fin n) : cen x i ≤ x i := by
  unfold cen; have : 0 ≤ (∑ j, x j) / n := by positivity
  linarith

lemma pat_empty {n : ℕ} (S : Finset (Fin n)) : S ∩ ∅ = ∅ := inter_empty S

theorem halfSlice_of_parts {P : ℝ} (h10 : Part10) (hT : Transfer) (hP : P ≤ 1 / 3) (hc : Cover P) : HalfSlice P := by
  obtain ⟨bs, ok, cov⟩ := hc
  obtain ⟨K, hK⟩ := hT (1 / 25) (by norm_num)
  refine ⟨max K 1, fun k hk m a1 a2 x hx => ?_⟩
  have k1 : 1 ≤ k := le_trans (le_max_right _ _) hk
  have k0 : (0 : ℝ) < k := by exact_mod_cast k1
  have mk0 : (0 : ℝ) < (m + k : ℕ) := by positivity
  rw [le_div_iff₀ mk0] at a1
  have b2 := a2.trans_le hP
  rw [div_lt_iff₀ mk0] at b2
  push_cast at a1 b2
  have m1 : 2 * k ≤ m := by have : (2 * k : ℝ) ≤ m := by linarith
                            exact_mod_cast this
  have m2 : m ≤ 4 * k := by have : (m : ℝ) ≤ 4 * k := by linarith
                            exact_mod_cast this
  have m0 : 0 < m := by omega
  have m0' : (0 : ℝ) < m := by exact_mod_cast m0
  obtain ⟨b, hb⟩ := hK k (le_trans (le_max_left _ _) hk) m m1 m2 (cen x) (sum_cen m0 x)
  have t := (hb ∅ ∅ (by simp) (by simp)).1
  simp only [inter_empty, and_true] at t
  rw [h10.total] at t
  obtain ⟨B, hB, c1, c2⟩ := cov (k / (m + k : ℕ)) (by rw [le_div_iff₀ mk0]; push_cast; linarith) a2
  have e : bb (k / (m + k : ℕ)) = k / m := by
    unfold bb; push_cast
    have : (m + k : ℝ) ≠ 0 := by positivity
    rw [show (1 : ℝ) - k / (m + k) = m / (m + k) by field_simp; ring]
    field_simp
  have g := (ok B hB).half _ c1 c2 (List.ofFn fun i => cen x i - b)
  rw [e] at g
  have mono : dens k (fun S => 0 ≤ ∑ i ∈ S, cen x i) ≤ dens k (fun S => 0 ≤ ∑ i ∈ S, x i) :=
    dens_mono k fun S _ h => h.trans (sum_le_sum fun i _ => cen_le hx i)
  linarith [(abs_le.1 t).1, (ok B hB).h_ge]

/-! ### The exact minimum -/

lemma tgt_le_left (p : ℝ) : tgt p ≤ p := min_le_left _ _
lemma tgt_le_right (p : ℝ) : tgt p ≤ (1 - p) ^ 3 := min_le_right _ _

/-- The claim for one population: at most `minCount` nonnegative sums force one of the two families. -/
def Exact {n : ℕ} (k : ℕ) (x : Fin n → ℝ) : Prop :=
  #(wins k x) ≤ minCount n k →
    (∃ i, wins k x = star k i ∧ minCount n k = (n - 1).choose (k - 1)) ∨
    ∃ J : Finset (Fin n), #J = 3 ∧ wins k x = avoid k J ∧ minCount n k = (n - 3).choose k

theorem exact_zero {P : ℝ} (hP : P ≤ 1 / 3) (core : Core P) (h10 : Part10) (hT : Transfer) (hS : StarStable P)
    (h17 : Part17) (hs : SmallSets) (h18 : Part18) :
    ∃ K : ℕ, ∀ k ≥ K, 1 ≤ k ∧ ∀ n : ℕ, n < 4 * k → (k : ℝ) < P * n → ∀ x : Fin n → ℝ, ∑ i, x i = 0 → Exact k x := by
  obtain ⟨η₁, e1, K₁, H1⟩ := hS
  obtain ⟨η₂, e2, K₂, H2⟩ := h17 hs
  set δ := min (min η₁ η₂ / 2) (1 / 100) with hδ
  have d0 : 0 < δ := by have := lt_min e1 e2; exact lt_min (by linarith) (by norm_num)
  have d1 : δ ≤ η₁ / 2 := (min_le_left _ _).trans (by linarith [min_le_left η₁ η₂])
  have d2 : δ ≤ η₂ / 2 := (min_le_left _ _).trans (by linarith [min_le_right η₁ η₂])
  have d3 : δ ≤ 1 / 100 := min_le_right _ _
  obtain ⟨γ, g0, G⟩ := core δ d0
  obtain ⟨K₃, H3⟩ := hT (min δ (γ / 2)) (lt_min d0 (by linarith))
  refine ⟨max (max K₁ K₂) (max K₃ 1), fun k hk => ?_⟩
  have k1 : K₁ ≤ k := le_trans (by simp) hk
  have k2 : K₂ ≤ k := le_trans (by simp) hk
  have k3 : K₃ ≤ k := le_trans (by simp) hk
  have k4 : 1 ≤ k := le_trans (by simp) hk
  refine ⟨k4, fun n n4 nP x hx hcount => ?_⟩
  have k0 : (0 : ℝ) < k := by exact_mod_cast k4
  have nn : (0 : ℝ) ≤ n := by positivity
  have n3' : (3 * k : ℝ) < n := by nlinarith
  have n3 : 3 * k < n := by exact_mod_cast n3'
  have n0 : (0 : ℝ) < n := by linarith
  have n4' : (n : ℝ) < 4 * k := by exact_mod_cast n4
  set p : ℝ := k / n with hp
  have p1 : 1 / 4 ≤ p := by rw [hp, le_div_iff₀ n0]; linarith
  have p2 : p < P := by rw [hp, div_lt_iff₀ n0]; exact nP
  have p0 : 0 ≤ p := by linarith
  have p1' : p ≤ 1 := by linarith
  have q0 : 0 ≤ 1 - p := by linarith
  have q3 : (1 - p) ^ 3 ≤ 1 := pow_le_one₀ q0 (by linarith)
  have C0 : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos (by omega)
  obtain ⟨b, hb⟩ := H3 k k3 n (by omega) n4.le x hx
  set y : Fin n → ℝ := fun i => x i - b with hy
  -- the total probability is near the target
  have t0 := (hb ∅ ∅ (by simp) (by simp)).1
  simp only [inter_empty, and_true] at t0
  rw [dens_wins, h10.total] at t0
  have f1 : (#(wins k x) : ℝ) / n.choose k ≤ tgt p := by
    rw [div_le_iff₀ C0, tgt, min_mul_of_nonneg _ _ C0.le]
    refine le_min ?_ ?_
    · rw [hp, ← h18.starFrac k n k4 (by omega)]; exact_mod_cast hcount.trans (min_le_left _ _)
    · exact le_trans (by exact_mod_cast hcount.trans (min_le_right _ _)) (h18.tripleFrac k n n3 k4)
  have near : pr p (List.ofFn y) 0 < tgt p + γ := by linarith [(abs_le.1 t0).1, min_le_right δ (γ / 2)]
  rcases G p p1 p2 _ near with ⟨w, r, hperm, hw⟩ | ⟨a, b', c, r, hperm, hneg, hsq, hw⟩
  · -- near a star
    obtain ⟨i, -, hi⟩ := h10.one p n y w r hperm
    have t := (hb {i} {i} (by simp) (by simp)).2
    have pat : ∀ S : Finset (Fin n), S ∩ {i} = {i} ↔ i ∈ S := fun S => by rw [inter_eq_right, singleton_subset_iff]
    simp only [pat] at t
    rw [hi] at t
    have : dens k (fun S => ¬0 ≤ ∑ j ∈ S, x j ∧ i ∈ S) ≤ η₁ := by
      have : p * (1 - pr p r ((1 - p) * w)) ≤ 1 * δ := mul_le_mul p1' (by linarith)
        (sub_nonneg.2 (pr_le_one p0 p1' r _)) zero_le_one
      linarith [(abs_le.1 t).2, min_le_left δ (γ / 2)]
    have sub := H1 k k1 n n4 nP x i hx.ge (hcount.trans (min_le_left _ _)) this
    have cs := h18.cardStar k n i k4
    have e := eq_of_subset_of_card_le sub (by rw [cs]; exact hcount.trans (min_le_left _ _))
    refine Or.inl ⟨i, e.symm, le_antisymm (min_le_left _ _) ?_⟩
    rw [← cs, e]; exact hcount
  · -- near a triple
    obtain ⟨J, J3, hJ, hJc, hi⟩ := h10.three p n y a b' c r hperm
    have t := (hb J ∅ J3.le (by simp)).2
    have pat : ∀ S : Finset (Fin n), S ∩ J = ∅ ↔ Disjoint J S := fun S => by rw [disjoint_comm, disjoint_iff_inter_eq_empty]
    simp only [pat] at t
    rw [hi] at t
    have u0 : 0 ≤ 1 - pr p r (-(p * (a + b' + c))) := sub_nonneg.2 (pr_le_one p0 p1' r _)
    have small : dens k (fun S => ¬0 ≤ ∑ j ∈ S, x j ∧ Disjoint J S) ≤ η₂ := by
      have : (1 - p) ^ 3 * (1 - pr p r (-(p * (a + b' + c)))) ≤ 1 * δ := mul_le_mul q3 (by linarith) u0 zero_le_one
      linarith [(abs_le.1 t).2, min_le_left δ (γ / 2)]
    -- the bias is at least 31/100
    have p31 : 31 / 100 ≤ p := by
      have lower : (1 - p) ^ 3 * pr p r (-(p * (a + b' + c))) ≤ pr p (List.ofFn y) 0 := by
        rw [pr_perm p hperm]
        exact pr_three_ge p0 p1' _ _ _ _
      by_contra hlt
      push Not at hlt
      have up : pr p (List.ofFn y) 0 ≤ p + δ := by linarith [(abs_le.1 t0).1, min_le_left δ (γ / 2), tgt_le_left p]
      have : (69 / 100 : ℝ) ^ 3 ≤ (1 - p) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      have : (69 / 100 : ℝ) ^ 3 * (99 / 100) ≤ (1 - p) ^ 3 * pr p r (-(p * (a + b' + c))) :=
        mul_le_mul this (by linarith) (by norm_num) (by positivity)
      norm_num at this
      linarith
    have n31 : 31 * n ≤ 100 * k := by
      rw [hp, le_div_iff₀ n0] at p31
      have : (31 * n : ℝ) ≤ 100 * k := by linarith
      exact_mod_cast this
    have sub := H2 k k2 n n3 n31 x b J hx J3 (by rw [← hy] at *; simpa [hy] using hJ ▸ hneg)
      (by have e1 : ∑ i ∈ Jᶜ, (x i - b) ^ 2 = sq2 r := hJc
          have e2 : ∑ i ∈ J, (x i - b) = a + b' + c := hJ
          rw [e1, e2]; exact hsq) (hcount.trans (min_le_right _ _)) small
    have cs := h18.cardAvoid k n J J3
    have e := eq_of_subset_of_card_le sub (by rw [cs]; exact hcount.trans (min_le_right _ _))
    refine Or.inr ⟨J, J3, e.symm, le_antisymm (min_le_right _ _) ?_⟩
    rw [← cs, e]; exact hcount

/-- From total zero to nonnegative total. -/
lemma exact_of_zero {n k : ℕ} (hn : 0 < n) (h18 : Part18) (hk : 1 ≤ k) (H : ∀ x : Fin n → ℝ, ∑ i, x i = 0 → Exact k x)
    (x : Fin n → ℝ) (hx : 0 ≤ ∑ i, x i) : minCount n k ≤ #(wins k x) ∧ Exact k x := by
  have sub : wins k (cen x) ⊆ wins k x := fun S hS => by
    unfold wins at hS ⊢
    rw [mem_filter] at hS ⊢
    exact ⟨hS.1, hS.2.trans (sum_le_sum fun i _ => cen_le hx i)⟩
  have key : #(wins k x) ≤ minCount n k → wins k (cen x) = wins k x ∧ #(wins k x) = minCount n k := fun h => by
    have c : #(wins k (cen x)) = minCount n k := by
      rcases H (cen x) (sum_cen hn x) ((card_le_card sub).trans h) with ⟨i, e, m⟩ | ⟨J, J3, e, m⟩
      · rw [e, m, h18.cardStar k n i hk]
      · rw [e, m, h18.cardAvoid k n J J3]
    have e := eq_of_subset_of_card_le sub (by rw [c]; exact h)
    exact ⟨e, by rw [← e, c]⟩
  refine ⟨?_, fun h => ?_⟩
  · by_contra hlt
    exact hlt (key (not_le.1 hlt).le).2.ge
  · have := H (cen x) (sum_cen hn x) ((card_le_card sub).trans h)
    rwa [(key h).1] at this

/-- **The parts give the exact minimum** on `(1/4, P)`. -/
theorem exactMinimum_of_parts {P : ℝ} (hP : P ≤ 1 / 3) (h1 : Part1) (h2 : Part2) (h3 : Part3) (h4 : Part4) (h5 : Part5)
    (h6 : Part6) (h7 : Part7) (h8 : Part8) (h9 : Part9 P) (h10 : Part10) (h11 : Part11) (h12 : Part12) (h13 : Part13)
    (h14 : Part14) (h15 : Part15) (h16 : Part16) (h17 : Part17) (h18 : Part18) : ExactMinimum P := by
  have hc := h9 h4 h5 h6 h7 h8
  have hT := h12 h10 h11
  have hs := h15 h13 h14
  obtain ⟨K, H⟩ := exact_zero hP (core_of_parts h1 h2 h3 hc) h10 hT (h16 hs P hP (halfSlice_of_parts h10 hT hP hc))
    h17 hs h18
  refine ⟨K, fun k hk n n4 nP => ?_⟩
  obtain ⟨k1, H⟩ := H k hk
  have k0 : (0 : ℝ) < k := by exact_mod_cast k1
  have n3 : 3 * k < n := by
    have : (3 * k : ℝ) < n := by nlinarith [(by positivity : (0 : ℝ) ≤ n)]
    exact_mod_cast this
  refine ⟨h18.exStar k n k1 (by omega), h18.exTriple k n k1 n3, fun x hx => ?_⟩
  obtain ⟨le, ex⟩ := exact_of_zero (by omega) h18 k1 (H n n4 nP) x hx
  refine ⟨le, fun e => ?_⟩
  rcases ex e.le with ⟨i, h, -⟩ | ⟨J, J3, h, -⟩
  · exact Or.inl ⟨i, h⟩
  · exact Or.inr ⟨J, J3, h⟩

/-- The exact minimum up to any `P` above the root of `p = (1 - p) ^ 3` gives the whole threshold. -/
theorem threshold_of_exactMinimum {P : ℝ} (hP : (1 - P) ^ 3 < P) (h : ExactMinimum P) (h18 : Part18) : Threshold := by
  obtain ⟨K, H⟩ := h
  refine ⟨⟨max K 1, fun k hk n n3 n4 => ?_⟩, h18.tail⟩
  have k1 : 1 ≤ k := le_trans (le_max_right _ _) hk
  have n0 : (0 : ℝ) < n := by have : 0 < n := by omega
                              exact_mod_cast this
  rw [h18.crossed_iff k n k1 n3]
  constructor
  · intro sb
    obtain ⟨x, hx, hc⟩ := h18.exTriple k n k1 n3
    exact (sb x hx).trans hc.le
  · intro hle x hx
    have cu := h18.crossed_cubic k n k1 n3 ((h18.crossed_iff k n k1 n3).2 hle)
    have lt : (k : ℝ) / n < P := by
      by_contra hge
      push Not at hge
      have kn : (k : ℝ) / n ≤ 1 := by
        rw [div_le_one n0]; have : k ≤ n := by omega
        exact_mod_cast this
      have := pow_le_pow_left₀ (by linarith : 0 ≤ 1 - (k : ℝ) / n) (by linarith : 1 - (k : ℝ) / n ≤ 1 - P) 3
      linarith
    have := ((H k (le_trans (le_max_left _ _) hk) n n4 ((div_lt_iff₀ n0).1 lt)).2.2 x hx).1
    rwa [minCount, min_eq_left hle] at this

/-- **The parts give the threshold**, with a certificate for biases up to `8/25` only. -/
theorem threshold_of_parts (h1 : Part1) (h2 : Part2) (h3 : Part3) (h4 : Part4) (h5 : Part5) (h6 : Part6) (h7 : Part7)
    (h8 : Part8) (h9 : Part9 (8 / 25)) (h10 : Part10) (h11 : Part11) (h12 : Part12) (h13 : Part13) (h14 : Part14)
    (h15 : Part15) (h16 : Part16) (h17 : Part17) (h18 : Part18) : Threshold :=
  threshold_of_exactMinimum (by norm_num)
    (exactMinimum_of_parts (by norm_num) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18) h18

/-! ### Theorem A -/

lemma prodP_symm {ι : Type} [Fintype ι] (p : ℝ) (H S : Finset ι → Prop) :
    prodP p (fun B => ¬(H B ↔ S B)) = 2 * prodP p (fun B => ¬H B ∧ S B) + prodP p H - prodP p S := by
  unfold prodP
  rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun B _ => ?_
  by_cases h : H B <;> by_cases s : S B <;> simp [h, s]; ring

/-- **The parts give Theorem A.** -/
theorem theoremA_of_core {P : ℝ} (hP : P ≤ 1 / 3) (core : Core P) (h10 : Part10) : TheoremA P := by
  intro δ hδ
  obtain ⟨γ, g0, G⟩ := core (δ / 3) (by linarith)
  refine ⟨min γ (δ / 3), lt_min g0 (by linarith), fun p p1 p2 m a h => ?_⟩
  have p0 : 0 ≤ p := by linarith
  have p1' : p ≤ 1 := by linarith
  have q3 : (1 - p) ^ 3 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hh : pr p (List.ofFn a) 0 < tgt p + min γ (δ / 3) := by rw [← h10.total]; exact h
  rcases G p p1 p2 _ (hh.trans_le (by linarith [min_le_left γ (δ / 3)])) with ⟨w, r, hp, hw⟩ | ⟨u, v, w, r, hp, -, -, hw⟩
  · obtain ⟨i, -, hi⟩ := h10.one p m a w r hp
    refine Or.inl ⟨i, ?_⟩
    rw [prodP_symm, hi, h10.total, h10.star]
    have : p * (1 - pr p r ((1 - p) * w)) ≤ 1 * (δ / 3) :=
      mul_le_mul p1' (by linarith) (sub_nonneg.2 (pr_le_one p0 p1' r _)) zero_le_one
    linarith [min_le_right γ (δ / 3), tgt_le_left p]
  · obtain ⟨J, J3, -, -, hi⟩ := h10.three p m a u v w r hp
    refine Or.inr ⟨J, J3, ?_⟩
    rw [prodP_symm, hi, h10.total, h10.avoid p m J J3]
    have : (1 - p) ^ 3 * (1 - pr p r (-(p * (u + v + w)))) ≤ 1 * (δ / 3) :=
      mul_le_mul q3 (by linarith) (sub_nonneg.2 (pr_le_one p0 p1' r _)) zero_le_one
    linarith [min_le_right γ (δ / 3), tgt_le_right p]

/-- The bound of Theorem A for every finite list, without an error. -/
theorem bound_of_core {P : ℝ} (hP : P ≤ 1 / 3) (core : Core P) (h10 : Part10) : TheoremABound P := by
  intro p p1 p2 m a
  rw [h10.total]
  change tgt p ≤ _
  by_contra hlt
  push Not at hlt
  have p0 : 0 ≤ p := by linarith
  have p1' : p ≤ 1 := by linarith
  have q3 : (1 - p) ^ 3 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have q30 : 0 ≤ (1 - p) ^ 3 := pow_nonneg (by linarith) 3
  obtain ⟨γ, g0, G⟩ := core ((tgt p - pr p (List.ofFn a) 0) / 2) (by linarith)
  rcases G p p1 p2 _ (by linarith) with ⟨w, r, hp, hw⟩ | ⟨u, v, w, r, hp, -, -, hw⟩
  · have h := pr_one_ge p0 p1' w r
    rw [← pr_perm p hp] at h
    nlinarith [mul_le_mul_of_nonneg_left hw p0, tgt_le_left p]
  · have h := pr_three_ge p0 p1' u v w r
    rw [← pr_perm p hp] at h
    nlinarith [mul_le_mul_of_nonneg_left hw q30, tgt_le_right p]

end KSums
