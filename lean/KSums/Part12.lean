import KSums.Layers

/-!
# Part 12: uniform `k`-sets against independent trials

A set `B` of independent successes is paired with a `k`-set `S` with `S ⊆ B` or `B ⊆ S`, and both are moved by one random permutation.
Then `S` is uniform, and the few points where the two sets differ are a uniform set of size `|#B - k|` (`couple`). The shift `b` is the
mean of the numbers outside a set `H` of `h` indices that leaves the least variance: then a large change of the sum outside `H` is
unlikely, and either the rest is spread or all numbers in `H` are large, so that Part 11 applies.
-/

namespace KSums

open Finset Real

section
variable {n : ℕ}

/-- The weight of a set of successes. -/
noncomputable def wt (p : ℝ) (B : Finset (Fin n)) : ℝ := p ^ #B * (1 - p) ^ (n - #B)

lemma wt_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (B : Finset (Fin n)) : 0 ≤ wt p B :=
  mul_nonneg (pow_nonneg h0 _) (pow_nonneg (sub_nonneg.2 h1) _)

lemma wt_sum (p : ℝ) : ∑ B : Finset (Fin n), wt p B = 1 := by
  have := sum_pow_mul_eq_add_pow p (1 - p) (univ : Finset (Fin n))
  rw [powerset_univ, card_univ, Fintype.card_fin, add_sub_cancel, one_pow] at this
  exact this

/-- The mean may be taken layer by layer. -/
lemma wt_layers (p : ℝ) (F : Finset (Fin n) → ℝ) : ∑ B, wt p B * F B = ∑ B : Finset (Fin n), wt p B * lmean univ (#B) F := by
  have h : ∀ σ : Equiv.Perm (Fin n), ∑ B, wt p B * F (B.map σ.toEmbedding) = ∑ B, wt p B * F B := fun σ => by
    rw [← Equiv.sum_comp σ.finsetCongr fun B => wt p B * F B]
    exact sum_congr rfl fun B _ => by simp [wt]
  have c2 : (0 : ℝ) < (Fintype.card (Fin n)).factorial := by exact_mod_cast Nat.factorial_pos _
  simp only [← perm_mean, mul_div_assoc', ← sum_div]
  rw [eq_div_iff c2.ne']
  simp only [mul_sum]
  rw [sum_comm, sum_congr rfl fun σ _ => h σ, sum_const, card_univ, Fintype.card_perm, nsmul_eq_mul]; ring

/-- One step of the coupling: a fixed `B` and a `k`-set `S` nested with it, moved together. -/
lemma couple_one (h2 : 2 ≤ n) {S B E : Finset (Fin n)} {u v G : Finset (Fin n) → ℝ} {t V : ℝ} {ζ : Fin n → ℝ}
    (hζ : ∑ i, ζ i = 0) (hV : ∑ i, ζ i ^ 2 = V) (ht : 0 ≤ t)
    (h : ∀ σ : Equiv.Perm (Fin n), |u (S.map σ.toEmbedding) - v (B.map σ.toEmbedding)| ≤
      ∑ i ∈ E, (if i ∈ (symmDiff S B).map σ.toEmbedding then 1 else 0) + t * (∑ i ∈ (symmDiff S B).map σ.toEmbedding, ζ i) ^ 2 +
        G (B.map σ.toEmbedding)) :
    |lmean univ (#S) u - lmean univ (#B) v| ≤ (#E / n + t * V / n) * #(symmDiff S B) + lmean univ (#B) G := by
  have c2 : (0 : ℝ) < (Fintype.card (Fin n)).factorial := by exact_mod_cast Nat.factorial_pos _
  set C := symmDiff S B
  have hC : #C ≤ #(univ : Finset (Fin n)) := card_le_univ C
  have hn : #(univ : Finset (Fin n)) = n := by simp
  have n0 : (2 : ℝ) ≤ n := by exact_mod_cast h2
  have hC' : (#C : ℝ) ≤ n := by rw [hn] at hC; exact_mod_cast hC
  calc |lmean univ (#S) u - lmean univ (#B) v|
      = |∑ σ : Equiv.Perm (Fin n), (u (S.map σ.toEmbedding) - v (B.map σ.toEmbedding))| / (Fintype.card (Fin n)).factorial := by
        rw [← perm_mean, ← perm_mean, ← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos c2]
    _ ≤ (∑ σ : Equiv.Perm (Fin n), (∑ i ∈ E, (if i ∈ C.map σ.toEmbedding then 1 else 0) + t * (∑ i ∈ C.map σ.toEmbedding, ζ i) ^ 2 +
        G (B.map σ.toEmbedding))) / (Fintype.card (Fin n)).factorial :=
        div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun σ _ => h σ)) c2.le
    _ = lmean univ (#C) (fun C => ∑ i ∈ E, (if i ∈ C then 1 else 0) + t * (∑ i ∈ C, ζ i) ^ 2) + lmean univ (#B) G := by
        rw [sum_add_distrib, add_div, perm_mean, perm_mean C fun C => ∑ i ∈ E, (if i ∈ C then 1 else 0) + t * (∑ i ∈ C, ζ i) ^ 2]
    _ ≤ _ := by
        gcongr
        rw [lmean_add, lmean_sum, lmean_mul, sum_congr rfl fun i _ => mean_mem (mem_univ i) hC, var_lin hζ hC (by rwa [hn]), hV, hn,
          sum_const, nsmul_eq_mul]
        have V0 : 0 ≤ V := hV ▸ sum_nonneg fun _ _ => sq_nonneg _
        have : (#C : ℝ) * (n - #C) / (n * (n - 1)) ≤ #C / n := by
          rcases Nat.eq_zero_or_pos (#C) with h0 | h0
          · simp [h0]
          have : (1 : ℝ) ≤ #C := by exact_mod_cast h0
          rw [div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
          nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ #C) (by linarith : (0 : ℝ) ≤ n)) (sub_nonneg.2 this)]
        calc _ ≤ #E * (#C / n : ℝ) + t * (#C / n * V) := by gcongr
          _ = _ := by ring

lemma dens_eq (k : ℕ) (A : Finset (Fin n) → Prop) [DecidablePred A] : dens k A = lmean univ k (fun S => if A S then 1 else 0) := by
  classical
  rw [dens, lmean, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.card_fin]; congr!

lemma prodP_eq (p : ℝ) (A : Finset (Fin n) → Prop) [DecidablePred A] : prodP p A = ∑ B, wt p B * if A B then 1 else 0 := by
  unfold prodP wt
  exact sum_congr rfl fun B _ => by rw [Fintype.card_fin]; split_ifs <;> simp

lemma exists_nested {k : ℕ} (hk : k ≤ n) (B : Finset (Fin n)) : ∃ S : Finset (Fin n), #S = k ∧ (S ⊆ B ∨ B ⊆ S) := by
  rcases le_total k (#B) with h | h
  · obtain ⟨S, h1, h2⟩ := exists_subset_card_eq h; exact ⟨S, h2, .inl h1⟩
  · obtain ⟨S, h1, -, h2⟩ := exists_subsuperset_card_eq (subset_univ B) h (by simpa using hk); exact ⟨S, h2, .inr h1⟩

lemma card_nested {S B : Finset (Fin n)} (h : S ⊆ B ∨ B ⊆ S) : (#(symmDiff S B) : ℝ) = |(#B : ℝ) - #S| := by
  rcases h with h | h
  · rw [symmDiff_of_le h, Finset.card_sdiff_of_subset h, Nat.cast_sub (card_le_card h), abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast card_le_card h))]
  · rw [symmDiff_of_ge h, Finset.card_sdiff_of_subset h, Nat.cast_sub (card_le_card h), abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast card_le_card h))]

/-- The coupling. -/
lemma couple {k : ℕ} (hk : k ≤ n) (h2 : 2 ≤ n) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {A A' : Finset (Fin n) → Prop} {E : Finset (Fin n)}
    {t V : ℝ} (ht : 0 ≤ t) {ζ : Fin n → ℝ} (hζ : ∑ i, ζ i = 0) (hV : ∑ i, ζ i ^ 2 = V) {G : Finset (Fin n) → ℝ} (hG : ∀ B, 0 ≤ G B)
    (hpt : ∀ S B, #S = k → (S ⊆ B ∨ B ⊆ S) → Disjoint E (symmDiff S B) → t * (∑ i ∈ symmDiff S B, ζ i) ^ 2 < 1 → G B < 1 → (A S ↔ A' B)) :
    |dens k A - prodP p A'| ≤ (#E / n + t * V / n) * ∑ B : Finset (Fin n), wt p B * |(#B : ℝ) - k| + ∑ B, wt p B * G B := by
  classical
  have key : ∀ B, |lmean univ k (fun S => if A S then 1 else 0) - lmean univ (#B) (fun B => if A' B then 1 else 0)| ≤
      (#E / n + t * V / n) * |(#B : ℝ) - k| + lmean univ (#B) G := fun B => by
    obtain ⟨S, hS, hn⟩ := exists_nested hk B
    rw [← hS, ← card_nested hn]
    refine couple_one h2 hζ hV ht fun σ => ?_
    have hm : (symmDiff S B).map σ.toEmbedding = symmDiff (S.map σ.toEmbedding) (B.map σ.toEmbedding) := by
      ext x; simp only [mem_map_equiv, mem_symmDiff]
    rw [hm]
    set S' := S.map σ.toEmbedding
    set B' := B.map σ.toEmbedding
    have a1 : 0 ≤ ∑ i ∈ E, (if i ∈ symmDiff S' B' then (1 : ℝ) else 0) := sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have a2 : 0 ≤ t * (∑ i ∈ symmDiff S' B', ζ i) ^ 2 := by positivity
    have a3 := hG B'
    have a4 : |(if A S' then (1 : ℝ) else 0) - if A' B' then 1 else 0| ≤ 1 := by split_ifs <;> simp
    by_cases d1 : Disjoint E (symmDiff S' B')
    · by_cases d2 : t * (∑ i ∈ symmDiff S' B', ζ i) ^ 2 < 1
      · by_cases d3 : G B' < 1
        · have := hpt S' B' (by rw [card_map, hS]) (hn.imp (map_subset_map.2 ·) (map_subset_map.2 ·)) d1 d2 d3
          simp only [this, sub_self, abs_zero]; positivity
        · linarith
      · linarith
    · obtain ⟨i, hi, hi'⟩ := not_disjoint_iff.1 d1
      have : (1 : ℝ) ≤ ∑ i ∈ E, (if i ∈ symmDiff S' B' then (1 : ℝ) else 0) := by
        refine le_trans (by rw [ite_eq_left hi']) (single_le_sum (f := fun i => if i ∈ symmDiff S' B' then (1 : ℝ) else 0) (fun _ _ => by split_ifs <;> norm_num) hi)
      linarith
  rw [dens_eq, prodP_eq, wt_layers p (fun B => if A' B then 1 else 0), wt_layers p G]
  calc _ = |∑ B : Finset (Fin n), wt p B * (lmean univ k (fun S => if A S then 1 else 0) - lmean univ (#B) (fun B => if A' B then 1 else 0))| := by
        simp only [mul_sub, sum_sub_distrib, ← sum_mul, wt_sum, one_mul]
    _ ≤ ∑ B : Finset (Fin n), wt p B * ((#E / n + t * V / n) * |(#B : ℝ) - k| + lmean univ (#B) G) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun B _ => ?_)
        rw [abs_mul, abs_of_nonneg (wt_nonneg h0 h1 B)]
        exact mul_le_mul_of_nonneg_left (key B) (wt_nonneg h0 h1 B)
    _ = _ := by
        rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun B _ => by ring

/-- The mean distance of the number of successes from its mean. -/
lemma dev_le {k : ℕ} (hk : k ≤ n) (h2 : 2 ≤ n) : ∑ B : Finset (Fin n), wt (k / n) B * |(#B : ℝ) - k| ≤ √n / 2 := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have s0 := sqrt_pos.2 n0
  set p : ℝ := k / n
  have h0 : 0 ≤ p := by positivity
  have h1 : p ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk) n0.le
  have sq : ∀ (l : List ℝ) (z : ℝ), ex p (fun y => y ^ 2) l z = z ^ 2 + p * (1 - p) * sq2 l := fun l => by
    induction l with
    | nil => intro z; simp [ex, sq2]
    | cons w l ih => intro z; simp only [ex, ih, sq2, List.map_cons, List.sum_cons, smul_eq_mul]; ring
  have e : ∑ B : Finset (Fin n), wt p B * |(#B : ℝ) - k| = ex p (fun y => |y|) (List.ofFn fun _ : Fin n => (1 : ℝ)) 0 := by
    rw [← mean_ex]
    refine sum_congr rfl fun B _ => ?_
    unfold wt
    have : p * n = k := by simp only [p]; field_simp
    simp [this]
  have e2 : sq2 (List.ofFn fun _ : Fin n => (1 : ℝ)) = n := by
    simp [sq2, List.ofFn_const]
  rw [e]
  refine (ex_mono h0 h1 (g := fun y => 1 / √n * y ^ 2 + √n / 4) (fun y => ?_) _ _).trans ?_
  · have h : 0 ≤ (|y| - √n / 2) ^ 2 := sq_nonneg _
    have h3 : √n * (1 / √n * y ^ 2 + √n / 4) = y ^ 2 + √n ^ 2 / 4 := by field_simp
    have : √n * |y| ≤ √n * (1 / √n * y ^ 2 + √n / 4) := by rw [h3]; nlinarith [sq_abs y]
    exact le_of_mul_le_mul_left this s0
  · rw [ex_add, ex_mul, ex_const, sq, e2]
    have : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
    have h3 : 1 / √n * (0 ^ 2 + p * (1 - p) * n) = p * (1 - p) * √n := by
      rw [div_mul_eq_mul_div, div_eq_iff s0.ne', mul_assoc _ (√n), mul_self_sqrt n0.le]; ring
    rw [h3]; nlinarith

/-- The shift: the mean outside a set `H` of `h` indices, no number outside `H` being further from it than a number of `H`. -/
lemma exists_shift (x : Fin n → ℝ) {h : ℕ} (hn : h < n) : ∃ (b : ℝ) (H : Finset (Fin n)), #H = h ∧ ∑ i ∈ Hᶜ, (x i - b) = 0 ∧
    ∀ i ∉ H, ∀ j ∈ H, (x i - b) ^ 2 ≤ (x j - b) ^ 2 := by
  let m : Finset (Fin n) → ℝ := fun H => (∑ i ∈ Hᶜ, x i) / (n - h)
  have n0 : (0 : ℝ) < n - h := sub_pos.2 (by exact_mod_cast hn)
  have cc : ∀ H : Finset (Fin n), #H = h → (#Hᶜ : ℝ) = n - h := fun H hH => by
    rw [card_compl, Fintype.card_fin, hH, Nat.cast_sub hn.le]
  have m0 : ∀ H : Finset (Fin n), #H = h → ∑ i ∈ Hᶜ, (x i - m H) = 0 := fun H hH => by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, cc H hH]; simp only [m]; field_simp; ring
  obtain ⟨H, hH, hmin⟩ := exists_min_image (powersetCard h univ) (fun H => ∑ i ∈ Hᶜ, (x i - m H) ^ 2)
    (powersetCard_nonempty.2 (by simpa using hn.le))
  have hH := (mem_powersetCard.1 hH).2
  refine ⟨m H, H, hH, m0 H hH, fun i hi j hj => ?_⟩
  have hij : i ≠ j := by rintro rfl; exact hi hj
  set H' := insert i (H.erase j)
  have hH' : #H' = h := by rw [card_insert_of_notMem (by simp [hi]), card_erase_of_mem hj, hH]; have := card_pos.2 ⟨j, hj⟩; omega
  have h1 := hmin H' (mem_powersetCard.2 ⟨subset_univ _, hH'⟩)
  have h2 : ∑ x_1 ∈ H'ᶜ, (x x_1 - m H') ^ 2 ≤ ∑ x_1 ∈ H'ᶜ, (x x_1 - m H) ^ 2 := by
    have : ∑ i ∈ H'ᶜ, (x i - m H) ^ 2 = ∑ i ∈ H'ᶜ, (x i - m H') ^ 2 + 2 * (m H' - m H) * ∑ i ∈ H'ᶜ, (x i - m H') + #H'ᶜ * (m H' - m H) ^ 2 := by
      rw [mul_sum, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [this, m0 H' hH']; have : 0 ≤ (#H'ᶜ : ℝ) * (m H' - m H) ^ 2 := by positivity
    linarith
  have e : insert i H'ᶜ = insert j Hᶜ := by
    ext y; simp only [H', mem_insert, mem_compl, mem_erase, not_or, not_and]
    by_cases h1 : y = i <;> by_cases h2 : y = j <;> simp_all
  have h3 : (x i - m H) ^ 2 + ∑ y ∈ H'ᶜ, (x y - m H) ^ 2 = (x j - m H) ^ 2 + ∑ y ∈ Hᶜ, (x y - m H) ^ 2 := by
    rw [← sum_insert (f := fun y => (x y - m H) ^ 2) (by simp [H']), e, sum_insert (by simpa using hj)]
  have h4 := h1.trans h2
  linarith

/-- The two events agree for nested sets that differ little. -/
lemma agree {k : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : ∑ i, x i = 0) {b : ℝ} {H D S B : Finset (Fin n)} (hS : #S = k)
    (hSB : S ⊆ B ∨ B ⊆ S) (hd : Disjoint (H ∪ D) (symmDiff S B))
    (hW : |∑ i ∈ symmDiff S B, (if i ∈ H then 0 else x i - b)| < |∑ i ∈ B, (x i - b) - k / n * ∑ i, (x i - b)| ∨
      ∑ i ∈ symmDiff S B, (if i ∈ H then 0 else x i - b) = 0) :
    (0 ≤ ∑ i ∈ S, x i ↔ Half (k / n : ℝ) (fun i => x i - b) B) ∧ S ∩ D = B ∩ D := by
  constructor
  · unfold Half
    have n0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have e1 : ∑ i ∈ S, x i = ∑ i ∈ S, (x i - b) - k / n * ∑ i, (x i - b) := by
      rw [sum_sub_distrib, sum_sub_distrib, hx, sum_const, sum_const, hS, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
      field_simp; ring
    have e2 : ∑ i ∈ symmDiff S B, (if i ∈ H then 0 else x i - b) = ∑ i ∈ symmDiff S B, (x i - b) :=
      sum_congr rfl fun i hi => ite_eq_right fun h => disjoint_left.1 hd (mem_union_left _ h) hi
    rw [e2] at hW
    have e3 : |∑ i ∈ symmDiff S B, (x i - b)| = |∑ i ∈ S, (x i - b) - ∑ i ∈ B, (x i - b)| := by
      rcases hSB with h | h
      · rw [symmDiff_of_le h, ← sum_sdiff h, sub_add_cancel_right, abs_neg]
      · rw [symmDiff_of_ge h, ← sum_sdiff h, add_sub_cancel_right]
    rw [e1]
    rcases hW with hW | hW
    · rw [e3] at hW
      set W := ∑ i ∈ B, (x i - b) - k / n * ∑ i, (x i - b)
      rw [show ∑ i ∈ S, (x i - b) - k / n * ∑ i, (x i - b) = W + (∑ i ∈ S, (x i - b) - ∑ i ∈ B, (x i - b)) by ring]
      set d := ∑ i ∈ S, (x i - b) - ∑ i ∈ B, (x i - b)
      have h1 := neg_abs_le d
      have h2 := le_abs_self d
      constructor <;> intro h
      · by_contra hc; rw [abs_of_neg (not_le.1 hc)] at hW; linarith
      · rw [abs_of_nonneg h] at hW; linarith
    · rw [hW, abs_zero, eq_comm, abs_eq_zero, sub_eq_zero] at e3
      rw [e3]
  · ext i; simp only [mem_inter]
    refine and_congr_left fun hi => ?_
    have : i ∉ symmDiff S B := fun h => disjoint_left.1 hd (mem_union_right _ hi) h
    rw [mem_symmDiff] at this; tauto

theorem part12 : Part12 := by
  intro _ h11 ε hε
  obtain ⟨M, hM, small⟩ := h11 (ε / 2) (by positivity)
  set h := ⌈M⌉₊
  have hh : M ≤ h := Nat.le_ceil M
  refine ⟨h + 2 + ⌈(2 * (h + 3) / ε) ^ 2⌉₊ + ⌈(2 * M / ε) ^ 2⌉₊, fun k hk n hn1 hn2 x hx => ?_⟩
  have k1 : (2 * (h + 3) / ε) ^ 2 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈(2 * (h + 3) / ε) ^ 2⌉₊ ≤ n))
  have k2 : (2 * M / ε) ^ 2 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈(2 * M / ε) ^ 2⌉₊ ≤ n))
  have r1 : 2 * (h + 3) ≤ ε * √n := (div_le_iff₀' hε).1 (le_sqrt_of_sq_le k1)
  have r2 : 2 * M ≤ ε * √n := (div_le_iff₀' hε).1 (le_sqrt_of_sq_le k2)
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have s0 := sqrt_pos.2 n0
  obtain ⟨b, H, hH, hb0, hbH⟩ := exists_shift x (h := h) (by omega)
  refine ⟨b, fun D e hD _ => ?_⟩
  set p : ℝ := k / n
  have p1 : 1 / 4 ≤ p := by rw [div_le_div_iff₀ (by norm_num) n0]; exact_mod_cast (by omega : 1 * n ≤ k * 4)
  have p2 : p ≤ 1 / 2 := by rw [div_le_div_iff₀ n0 (by norm_num)]; exact_mod_cast (by omega : k * 2 ≤ 1 * n)
  let ζ : Fin n → ℝ := fun i => if i ∈ H then 0 else x i - b
  have split : ∀ f : Fin n → ℝ, ∑ i, (if i ∈ H then 0 else f i) = ∑ i ∈ Hᶜ, f i := fun f => by
    rw [← sum_compl_add_sum H, sum_eq_zero (s := H) fun i hi => by simp [hi], add_zero]
    exact sum_congr rfl fun i hi => by simp [mem_compl.1 hi]
  have hζ : ∑ i, ζ i = 0 := (split _).trans hb0
  obtain ⟨V, hV⟩ : ∃ V, ∑ i, ζ i ^ 2 = V := ⟨_, rfl⟩
  have V0 : 0 ≤ V := hV ▸ sum_nonneg fun _ _ => sq_nonneg _
  have hE : (#(H ∪ D) : ℝ) ≤ h + 3 := by exact_mod_cast (card_union_le H D).trans (by omega)
  -- the common bound, from the agreement of the events and the bound for the exceptional sets
  suffices main : ∃ (t : ℝ) (G : Finset (Fin n) → ℝ), 0 ≤ t ∧ (∀ B, 0 ≤ G B) ∧ t * V ≤ ε * √n / 2 ∧ ∑ B, wt p B * G B ≤ ε / 2 ∧
      ∀ S B, #S = k → (S ⊆ B ∨ B ⊆ S) → Disjoint (H ∪ D) (symmDiff S B) → t * (∑ i ∈ symmDiff S B, ζ i) ^ 2 < 1 → G B < 1 →
        (0 ≤ ∑ i ∈ S, x i ↔ Half p (fun i => x i - b) B) ∧ S ∩ D = B ∩ D by
    obtain ⟨t, G, ht, hG, htV, hGs, hpt⟩ := main
    have dv := dev_le (n := n) (k := k) (by omega) (by omega)
    have bd : (#(H ∪ D) / n + t * V / n) * ∑ B : Finset (Fin n), wt p B * |(#B : ℝ) - k| + ∑ B, wt p B * G B ≤ ε := by
      have h1 : (#(H ∪ D) / n + t * V / n : ℝ) ≤ ε * √n / n := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) n0.le
      have h2 := mul_le_mul h1 dv (sum_nonneg fun B _ => mul_nonneg (wt_nonneg (by linarith) (by linarith) B) (abs_nonneg _)) (by positivity)
      have h3 : ε * √n / n * (√n / 2) = ε / 2 := by
        rw [div_mul_div_comm, mul_assoc, mul_self_sqrt n0.le]; field_simp
      linarith
    constructor
    · refine (couple (by omega) (by omega) (by linarith) (by linarith) ht hζ hV hG fun S B a1 a2 a3 a4 a5 => ?_).trans bd
      obtain ⟨g1, g2⟩ := hpt S B a1 a2 a3 a4 a5
      rw [g1, g2]
    · refine (couple (by omega) (by omega) (by linarith) (by linarith) ht hζ hV hG fun S B a1 a2 a3 a4 a5 => ?_).trans bd
      obtain ⟨g1, g2⟩ := hpt S B a1 a2 a3 a4 a5
      rw [g1, g2]
  rcases V0.eq_or_lt with hV0 | hV0
  · refine ⟨0, fun _ => 0, le_rfl, fun _ => le_rfl, by rw [zero_mul]; exact div_nonneg (mul_nonneg hε.le s0.le) (by norm_num), by simp; linarith, fun S B a1 a2 a3 _ _ => ?_⟩
    refine agree (by omega) hx a1 a2 a3 (.inr (sum_eq_zero fun i _ => ?_))
    have := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (ζ i)).1 (hV.trans hV0.symm) i (mem_univ i)
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  · set t := ε * √n / (2 * V)
    have t0 : 0 < t := by positivity
    set lam := √(1 / t)
    have l0 : 0 < lam := sqrt_pos.2 (by positivity)
    have l2 : lam ^ 2 = 1 / t := sq_sqrt (by positivity)
    have hs := small p lam 0 (List.ofFn fun i => x i - b) p1 p2 l0 (by
      have MV : M * lam ^ 2 ≤ V := by
        rw [l2, mul_one_div, div_le_iff₀ t0]
        have : V * t = ε * √n / 2 := by simp only [t]; field_simp
        rw [this]; linarith
      rw [List.map_ofFn, List.sum_ofFn]
      simp only [Function.comp]
      by_cases hc : ∀ i ∉ H, (x i - b) ^ 2 ≤ lam ^ 2
      · refine MV.trans ?_
        rw [← hV]
        refine sum_le_sum fun i _ => ?_
        by_cases hi : i ∈ H
        · simp only [ζ, hi, ite_true]; rw [zero_pow two_ne_zero]; positivity
        · simp only [ζ, hi, ite_false, min_eq_left (hc i hi), le_refl]
      · push Not at hc
        obtain ⟨i, hi, hi'⟩ := hc
        calc M * lam ^ 2 ≤ #H * lam ^ 2 := by rw [hH]; gcongr
          _ = ∑ j ∈ H, min ((x j - b) ^ 2) (lam ^ 2) := by
            rw [← nsmul_eq_mul, ← sum_const]
            exact sum_congr rfl fun j hj => (min_eq_right (hi'.le.trans (hbH i hi j hj))).symm
          _ ≤ _ := sum_le_univ_sum_of_nonneg fun j => by positivity)
    refine ⟨t, fun B => ind (Set.Icc (-lam) lam) (0 + (∑ i ∈ B, (x i - b) - p * ∑ i, (x i - b))), t0.le, fun B => ?_, ?_, ?_, ?_⟩
    · show 0 ≤ ind _ _
      unfold ind; split_ifs <;> norm_num
    · refine le_of_eq ?_; simp only [t]; field_simp
    · rw [← mean_ex] at hs; exact hs
    · intro S B a1 a2 a3 a4 a5
      refine agree (by omega) hx a1 a2 a3 (.inl ?_)
      have b1 : |∑ i ∈ symmDiff S B, ζ i| < lam := by
        refine abs_lt_of_sq_lt_sq ?_ l0.le
        rw [l2, lt_div_iff₀ t0]; linarith
      have b2 : lam < |∑ i ∈ B, (x i - b) - p * ∑ i, (x i - b)| := by
        by_contra hc
        have : (0 + (∑ i ∈ B, (x i - b) - p * ∑ i, (x i - b))) ∈ Set.Icc (-lam) lam := by rw [zero_add]; exact abs_le.1 (not_lt.1 hc)
        simp only [ind, this, ite_true] at a5; exact lt_irrefl _ a5
      exact b1.trans b2

end

end KSums
