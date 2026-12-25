import KSums.Assembly

/-!
# Part 5: the one-pass table lemma

Also the scaling and sign lemmas for `pr`, which the rules of the search use again.
-/

namespace KSums

open Real

lemma sq2_cons (w : ℝ) (l : List ℝ) : sq2 (w :: l) = w ^ 2 + sq2 l := by simp [sq2]

lemma sq2_perm {l l' : List ℝ} (h : l.Perm l') : sq2 l = sq2 l' := (h.map _).sum_eq

lemma sq2_smul (c : ℝ) (l : List ℝ) : sq2 (l.map (c * ·)) = c ^ 2 * sq2 l := by
  induction l with
  | nil => simp [sq2]
  | cons w l ih => rw [List.map_cons, sq2_cons, sq2_cons, ih]; ring

lemma sq_le_sq2 {l : List ℝ} {w : ℝ} (h : w ∈ l) : w ^ 2 ≤ sq2 l := by
  rw [sq2_perm (List.perm_cons_erase h), sq2_cons]; linarith [sq2_nonneg (l.erase w)]

lemma eq_zero_of_sq2 {l : List ℝ} (h : sq2 l = 0) {w : ℝ} (hw : w ∈ l) : w = 0 := by
  have := sq_le_sq2 hw; rw [h] at this; nlinarith [sq_nonneg w]

/-- Scaling: the probability depends on the weights and the offset only up to a positive factor. -/
lemma pr_smul (p : ℝ) {c : ℝ} (hc : 0 < c) (l : List ℝ) (z : ℝ) : pr p (l.map (c * ·)) (c * z) = pr p l z := by
  induction l generalizing z with
  | nil => simp [pr, ex, mul_nonneg_iff_of_pos_left hc]
  | cons w l ih =>
    simp only [pr, List.map_cons, ex] at ih ⊢
    rw [← ih (z - p * w), ← ih (z + (1 - p) * w)]
    ring_nf

lemma pr_cons (p w : ℝ) (l : List ℝ) (z : ℝ) :
    pr p (w :: l) z = (1 - p) * pr p l (z - p * w) + p * pr p l (z + (1 - p) * w) := by simp [pr, ex]

/-- A list of zeros. -/
lemma pr_zeros (p : ℝ) {l : List ℝ} (h : ∀ w ∈ l, w = 0) (z : ℝ) : pr p l z = ind (Set.Ici 0) z := by
  induction l generalizing z with
  | nil => simp [pr, ex, ind]
  | cons w l ih =>
    have hw : w = 0 := h w (by simp)
    rw [pr_cons, ih (fun v hv => h v (by simp [hv])), ih (fun v hv => h v (by simp [hv])), hw]; ring_nf

/-- An element of largest size. -/
lemma exists_max_abs {l : List ℝ} (h : l ≠ []) : ∃ w t, l.Perm (w :: t) ∧ ∀ v ∈ l, |v| ≤ |w| := by
  classical
  obtain ⟨w, hw, hm⟩ := l.toFinset.exists_max_image (fun v => |v|) (by simpa using h)
  exact ⟨w, l.erase w, List.perm_cons_erase (by simpa using hw), fun v hv => hm v (by simpa using hv)⟩

theorem part5 : Part5 := by
  intro p B W h0 h1 hB hW
  suffices H : ∀ n : ℕ, ∀ l : List ℝ, l.length = n → ∀ z r, 0 ≤ r → sq2 l = 1 → (∀ w ∈ l, |w| * r ≤ 1) → W z r ≤ pr p l z from
    fun z r l => H _ l rfl z r
  intro n
  induction n with
  | zero => intro l hl z r _ hs _; rw [List.length_eq_zero_iff.1 hl] at hs; simp [sq2] at hs
  | succ n ih =>
    intro l hl z r hr hs hc
    rcases hW z r hr with h | h
    · exact h.trans (hB z r l hr hs hc)
    obtain ⟨w, t, hp, hm⟩ := exists_max_abs (l := l) (by rintro rfl; simp at hl)
    have hwl : w ∈ l := hp.mem_iff.2 (by simp)
    have w0 : w ≠ 0 := by
      rintro rfl
      have := pr_zeros p (l := l) (fun v hv => by simpa using hm v hv) 0
      have h2 : sq2 l = 0 := by
        have : l.map (· ^ 2) = l.map (fun _ => (0 : ℝ)) :=
          List.map_congr_left fun v hv => by have : v = 0 := by simpa using hm v hv
                                             simp [this]
        simp [sq2, this]
      linarith
    have hst : w ^ 2 + sq2 t = 1 := by rw [← sq2_cons, ← sq2_perm hp, hs]
    have a0 : 0 < |w| := abs_pos.2 w0
    have a1 : |w| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; linarith [sq2_nonneg t]
    have hs' : w / |w| = 1 ∨ w / |w| = -1 := by
      rcases abs_choice w with e | e <;> rw [e]
      · left; exact div_self w0
      · right; field_simp
    have hρ : 1 ≤ 1 / |w| := by rw [le_div_iff₀ a0]; linarith
    have key := h (1 / |w|) (w / |w|) hρ (by rw [le_div_iff₀ a0, mul_comm]; exact hc w hwl) hs'
    refine key.trans ?_
    rw [pr_perm p hp, pr_cons]
    unfold step
    have ew : |w| * (w / |w|) = w := by field_simp
    split_ifs with h1'
    · have aw : |w| = 1 := by rw [div_eq_iff a0.ne'] at h1'; linarith
      have : sq2 t = 0 := by have := sq_abs w; rw [aw] at this; linarith
      have hz : ∀ v ∈ t, v = 0 := fun v hv => eq_zero_of_sq2 this hv
      rw [pr_zeros p hz, pr_zeros p hz, aw, div_one]
    · have lt : |w| < 1 := lt_of_le_of_ne a1 fun e => h1' (by rw [e]; norm_num)
      set R := √((1 / |w|) ^ 2 - 1) with hR
      have pos : 0 < (1 / |w|) ^ 2 - 1 := by
        have : 1 < 1 / |w| := by rw [lt_div_iff₀ a0]; linarith
        nlinarith
      have R0 : 0 < R := sqrt_pos.2 pos
      have R2 : R ^ 2 = (1 / |w|) ^ 2 - 1 := sq_sqrt pos.le
      have Rw : R ^ 2 * w ^ 2 = 1 - w ^ 2 := by rw [R2, div_pow, sq_abs]; field_simp
      have c0 : 0 < 1 / |w| / R := by positivity
      have len : (t.map (1 / |w| / R * ·)).length = n := by
        have := hp.length_eq; simp at this ⊢; omega
      have sq : sq2 (t.map (1 / |w| / R * ·)) = 1 := by
        rw [sq2_smul, div_pow, div_pow, sq_abs, show sq2 t = R ^ 2 * w ^ 2 by linarith]; field_simp
      have cap : ∀ v ∈ t.map (1 / |w| / R * ·), |v| * R ≤ 1 := by
        intro v hv
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
        have := hm u (hp.mem_iff.2 (by simp [hu]))
        rw [abs_mul, abs_of_pos c0]
        calc _ = |u| / |w| := by field_simp
          _ ≤ 1 := by rw [div_le_one a0]; exact this
      have q0 : 0 ≤ 1 - p := by linarith
      have e1 : (z * (1 / |w|) - p * (w / |w|)) / R = 1 / |w| / R * (z - p * w) := by field_simp
      have e2 : (z * (1 / |w|) + (1 - p) * (w / |w|)) / R = 1 / |w| / R * (z + (1 - p) * w) := by field_simp
      rw [e1, e2, ← pr_smul p c0 t (z - p * w), ← pr_smul p c0 t (z + (1 - p) * w)]
      gcongr
      · exact ih _ len _ _ R0.le sq cap
      · exact ih _ len _ _ R0.le sq cap

end KSums
