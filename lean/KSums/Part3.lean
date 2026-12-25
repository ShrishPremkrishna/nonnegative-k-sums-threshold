import KSums.Part2

/-!
# Part 3: the triple zone

As Part 2, with Cantelli's inequality for the signed sum. `σ = -(a + b + c)`; the event "exactly the weight of smallest size among the
three is present" replaces the event "`w` is absent".
-/

namespace KSums

open Finset Real

/-- Cantelli, also for offset 0. (The same proof as in the file `Cantelli`, which needs the table files.) -/
lemma cantelli_pr {p z : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hz : 0 < z) (l : List ℝ) : z ^ 2 / (z ^ 2 + p * (1 - p) * sq2 l) ≤ pr p l z := by
  have sq : ∀ (c : ℝ) (l : List ℝ) (z : ℝ), ex p (fun y => (y - c) ^ 2) l z = (z - c) ^ 2 + p * (1 - p) * sq2 l := fun c l => by
    induction l with
    | nil => intro z; simp [ex, sq2]
    | cons w l ih => intro z; simp only [ex, smul_eq_mul]; rw [ih, ih, sq2_cons]; ring
  have q0 : 0 ≤ 1 - p := by linarith
  set V := p * (1 - p) * sq2 l with hV
  have V0 : 0 ≤ V := mul_nonneg (mul_nonneg h0 q0) (sq2_nonneg l)
  have z2 : 0 < z ^ 2 + V := by positivity
  set c := (z ^ 2 + V) / z with hc
  have c0 : 0 < c := by positivity
  have pt : ∀ y : ℝ, 1 + -(1 / c ^ 2) * (y - c) ^ 2 ≤ (if 0 ≤ y then (1 : ℝ) else 0) := fun y => by
    split_ifs with h
    · have : 0 ≤ 1 / c ^ 2 * (y - c) ^ 2 := by positivity
      linarith
    · have : c ^ 2 ≤ (y - c) ^ 2 := by nlinarith [not_le.1 h]
      have : 1 ≤ 1 / c ^ 2 * (y - c) ^ 2 := by rw [one_div, inv_mul_eq_div, one_le_div (by positivity)]; exact this
      linarith
  have m := ex_mono h0 h1 pt l z
  rw [ex_add, ex_const, ex_mul, sq] at m
  refine le_trans (le_of_eq ?_) m
  have e : z - c = -(V / z) := by rw [hc]; field_simp; ring
  rw [← hV, e, hc]; field_simp; ring

/-- Three weights: none of them, or only the first. -/
lemma pr_three_two {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (a b c : ℝ) (r : List ℝ) :
    (1 - p) ^ 3 * pr p r (-(p * (a + b + c))) + p * (1 - p) ^ 2 * pr p r (a - p * (a + b + c)) ≤ pr p (a :: b :: c :: r) 0 := by
  have q0 := sub_nonneg.2 h1
  have n := fun z => pr_nonneg h0 h1 r z
  have t : ∀ {u v s : ℝ}, 0 ≤ u → 0 ≤ v → 0 ≤ s → 0 ≤ u * v * s := fun a b c => mul_nonneg (mul_nonneg a b) c
  simp only [pr_cons]
  rw [show 0 - p * a - p * b - p * c = -(p * (a + b + c)) by ring, show 0 + (1 - p) * a - p * b - p * c = a - p * (a + b + c) by ring]
  have k1 := mul_nonneg (t q0 q0 h0) (n (0 - p * a - p * b + (1 - p) * c))
  have k2 := mul_nonneg (t q0 h0 q0) (n (0 - p * a + (1 - p) * b - p * c))
  have k3 := mul_nonneg (t q0 h0 h0) (n (0 - p * a + (1 - p) * b + (1 - p) * c))
  have k4 := mul_nonneg (t h0 q0 h0) (n (0 + (1 - p) * a - p * b + (1 - p) * c))
  have k5 := mul_nonneg (t h0 h0 q0) (n (0 + (1 - p) * a + (1 - p) * b - p * c))
  have k6 := mul_nonneg (t h0 h0 h0) (n (0 + (1 - p) * a + (1 - p) * b + (1 - p) * c))
  linarith

/-- The zone when the first weight has the smallest size. -/
lemma triple_first (P1 : Part1) {p s₁ δ η : ℝ} (p1 : 1 / 4 ≤ p) (p2 : p ≤ 1 / 3) (hδ : 0 < δ) (ok : TripleOK p s₁ δ η) {a b c : ℝ} {r : List ℝ}
    (hs : a + b + c < 0) (ha : a + b + c ≤ 3 * a) (hr : sq2 r ≤ s₁ * (a + b + c) ^ 2) (hpr : pr p (a :: b :: c :: r) 0 < tgt p + η) :
    1 - δ < pr p r (-(p * (a + b + c))) := by
  by_contra hc
  push Not at hc
  have h0 : 0 < p := by linarith
  have q0 : 0 < 1 - p := by linarith
  obtain ⟨hb, b0, b1⟩ := bb_facts h0.le (by linarith)
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = -(a + b + c) := ⟨_, rfl⟩
  have σ0 : 0 < σ := by linarith
  have e0 : a + b + c = -σ := by linarith
  have three := pr_three_two h0.le (by linarith) a b c r
  rw [e0] at hr hc three
  rw [neg_sq] at hr
  rw [show -(p * -σ) = p * σ by ring] at hc three
  -- the two tails
  have hU : ex p (ind (Set.Iio (-(p * σ)))) r 0 = 1 - pr p r (p * σ) := by rw [ex_Iio, zero_sub, neg_neg]
  have hV : ex p (ind (Set.Ici ((1 / 3 - p) * σ))) r 0 = pr p r (-((1 / 3 - p) * σ)) := by rw [pr_eq_ind, zero_sub]
  have pV := pr_mono h0.le (by linarith) r (show -((1 / 3 - p) * σ) ≤ a - p * -σ by linarith)
  set u := 1 - pr p r (p * σ)
  set V := pr p r (-((1 / 3 - p) * σ))
  have u1 : u ≤ 1 := by have := pr_nonneg h0.le (by linarith : p ≤ 1) r (p * σ); simp only [u]; linarith
  have δu : δ ≤ u := by simp only [u]; linarith
  have total : p * (1 - p) ^ 2 * V ≤ tgt p - (1 - p) ^ 3 + (1 - p) ^ 3 * u + η := by
    have h1 := mul_le_mul_of_nonneg_left pV (by positivity : 0 ≤ p * (1 - p) ^ 2)
    have h2 : (1 - p) ^ 3 * pr p r (p * σ) = (1 - p) ^ 3 - (1 - p) ^ 3 * u := by simp only [u]; ring
    linarith
  -- the size of `u`
  obtain ⟨s, hsd⟩ : ∃ s, s = sq2 r / σ ^ 2 := ⟨_, rfl⟩
  have hsq : sq2 r = s * σ ^ 2 := by rw [hsd]; field_simp
  have s0 : 0 ≤ s := by rw [hsd]; exact div_nonneg (sq2_nonneg r) (sq_nonneg σ)
  have hs1 : s ≤ s₁ := by rw [hsd, div_le_iff₀ (by positivity)]; exact hr
  have hu : u * ((1 - p) * s + p) ≤ (1 - p) * s := by
    have h1 := cantelli_pr h0.le (by linarith) (mul_pos h0 σ0) r
    have h2 : (p * σ) ^ 2 / ((p * σ) ^ 2 + p * (1 - p) * sq2 r) = p / (p + (1 - p) * s) := by
      rw [hsq]
      have : 0 < p + (1 - p) * s := by positivity
      have : 0 < (p * σ) ^ 2 + p * (1 - p) * (s * σ ^ 2) := by positivity
      rw [div_eq_div_iff (by positivity) (by positivity)]; ring
    rw [h2, div_le_iff₀ (by positivity)] at h1
    simp only [u]; linarith
  have spos : 0 < s := by
    rcases s0.eq_or_lt with h | h
    · rw [← h] at hu; exfalso; nlinarith
    · exact h
  have lt := ok s u V spos hs1 δu u1 hu (pr_nonneg h0.le (by linarith) r _) (pr_le_one h0.le (by linarith) r _) total
  have hbp : bb p * p + p = bb p := by linear_combination (-1) * hb
  have b3 : 1 / 3 ≤ bb p := by rw [bb, div_le_div_iff₀ (by norm_num) q0]; linarith
  refine absurd (tails P1 h0 (by linarith) r ?_ hU hV (hδ.trans_le δu) fun x hx acc hacc => ?_) (not_le.2 lt)
  · have : 0 < p * σ := mul_pos h0 σ0
    have : 0 ≤ (1 / 3 - p) * σ := mul_nonneg (by linarith) σ0.le
    linarith
  · have hz : (bb p * p + p - 1 / 3) * σ < -(bb p * x) - (1 / 3 - p) * σ := by
      have b0' : 0 < bb p := by linarith
      nlinarith [mul_lt_mul_of_pos_left hx b0']
    have e00 : 0 ≤ (bb p * p + p - 1 / 3) * σ := mul_nonneg (by linarith) σ0.le
    set z := -(bb p * x) - (1 / 3 - p) * σ
    have z0 : 0 < z := e00.trans_lt hz
    refine le_trans ?_ (cantelli_pr b0 b1 z0 acc)
    set e := bb p * p + p - 1 / 3
    have v0 : 0 ≤ bb p * (1 - bb p) := mul_nonneg b0 (by linarith)
    have hac : bb p * (1 - bb p) * sq2 acc ≤ s * (bb p * (1 - bb p)) * σ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hacc v0; rw [hsq] at this; linarith
    have hz2 : (e * σ) ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ e00 hz.le 2
    have sv : 0 ≤ s * (bb p * (1 - bb p)) := mul_nonneg s0 v0
    have ac0 : 0 ≤ bb p * (1 - bb p) * sq2 acc := mul_nonneg v0 (sq2_nonneg acc)
    rcases (add_nonneg (sq_nonneg e) sv).eq_or_lt with h | h
    · rw [← h, div_zero]; positivity
    · rw [div_le_div_iff₀ h (by positivity)]
      have h1 := mul_le_mul_of_nonneg_left hac (sq_nonneg e)
      have h2 := mul_le_mul_of_nonneg_right hz2 sv
      nlinarith

theorem part3 : Part3 := by
  intro P1 p s₁ δ η p1 p2 hδ _ ok a b c r ha hb hc hr hpr
  have hs : a + b + c < 0 := by linarith
  rcases le_total (a + b + c) (3 * a) with h | h
  · exact triple_first P1 p1 p2 hδ ok hs h hr hpr
  rcases le_total (a + b + c) (3 * b) with h' | h'
  · have e : b + a + c = a + b + c := by ring
    have := triple_first P1 (a := b) (b := a) (c := c) p1 p2 hδ ok (by linarith) (by linarith) (by rwa [e]) (by rwa [pr_perm p (List.Perm.swap a b (c :: r))])
    rwa [e] at this
  · have e : c + a + b = a + b + c := by ring
    have pm : (c :: a :: b :: r).Perm (a :: b :: c :: r) := (List.Perm.swap a c (b :: r)).trans ((List.Perm.swap b c r).cons a)
    have := triple_first P1 (a := c) (b := a) (c := b) p1 p2 hδ ok (by linarith) (by linarith) (by rwa [e]) (by rwa [pr_perm p pm])
    rwa [e] at this

end KSums
