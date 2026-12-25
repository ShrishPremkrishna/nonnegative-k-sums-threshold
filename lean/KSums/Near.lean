import KSums.Part15

/-!
# Tools for Parts 16 and 17

`SmallSets` on a subset of the ground set, layers with one more point, Cantelli's inequality on a layer, and the last step: a density
that is small and satisfies the inequality of `SmallSets` with a gap is 0.
-/

namespace KSums

open Finset Real

open Classical in
/-- The indicator of a property of sets. -/
noncomputable def chi {ι : Type*} (P : Finset ι → Prop) (S : Finset ι) : ℝ := if P S then 1 else 0

lemma chi_nonneg {ι : Type*} (P : Finset ι → Prop) (S : Finset ι) : 0 ≤ chi P S := by unfold chi; split_ifs <;> norm_num

lemma chi_le_one {ι : Type*} (P : Finset ι → Prop) (S : Finset ι) : chi P S ≤ 1 := by unfold chi; split_ifs <;> norm_num

lemma lmean_map {κ ι : Type*} (e : κ ↪ ι) (Ω : Finset κ) (a : ℕ) (f : Finset ι → ℝ) :
    lmean (Ω.map e) a f = lmean Ω a (fun S => f (S.map e)) := by
  rw [lmean, lmean, powersetCard_map, sum_map, card_map]; rfl

section
variable {ι : Type} [DecidableEq ι]

/-- `SmallSets` for subsets of a finite set `Ω`. -/
lemma small_on {C : ℝ} (h : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (a b : ℕ) (U V : Finset (Finset ι)) (u v : ℝ), 1 ≤ a → 1 ≤ b →
    a + b ≤ Fintype.card ι → Fintype.card ι ≤ 5 * a → Fintype.card ι ≤ 5 * b →
    u = layerMean a (fun S => if S ∈ U then 1 else 0) → v = layerMean b (fun T => if T ∈ V then 1 else 0) →
    pairMean a b (fun S => if S ∈ U then 1 else 0) (fun T => if T ∈ V then 1 else 0) ≤
      u * v + C * (u * v) ^ (3 / 4 : ℝ) + sing2 (Fintype.card ι) a b * √(u * v))
    (Ω : Finset ι) (a b : ℕ) (U V : Finset ι → Prop) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b ≤ #Ω) (ha5 : #Ω ≤ 5 * a) (hb5 : #Ω ≤ 5 * b) :
    lmean Ω a (fun S => chi U S * lmean (Ω \ S) b (chi V)) ≤ lmean Ω a (chi U) * lmean Ω b (chi V) +
      C * (lmean Ω a (chi U) * lmean Ω b (chi V)) ^ (3 / 4 : ℝ) + sing2 #Ω a b * √(lmean Ω a (chi U) * lmean Ω b (chi V)) := by
  classical
  let e : {x // x ∈ Ω} ↪ ι := Function.Embedding.subtype _
  have he : (univ : Finset {x // x ∈ Ω}).map e = Ω := by ext x; simp [e]
  have hc : Fintype.card {x // x ∈ Ω} = #Ω := Fintype.card_coe Ω
  have pull : ∀ (c : ℕ) (P : Finset ι → Prop) (A : Finset {x // x ∈ Ω}), lmean (A.map e) c (chi P) =
      lmean A c (fun S => if S ∈ univ.filter (fun S : Finset {x // x ∈ Ω} => P (S.map e)) then 1 else 0) := fun c P A => by
    rw [lmean_map]; refine lmean_congr fun S _ _ => ?_
    unfold chi; simp only [mem_filter, mem_univ, true_and]
  have key := h {x // x ∈ Ω} a b (univ.filter fun S => U (S.map e)) (univ.filter fun S => V (S.map e)) (lmean Ω a (chi U)) (lmean Ω b (chi V))
    ha hb (hc ▸ hab) (hc ▸ ha5) (hc ▸ hb5) (by rw [layerMean_eq, ← pull, he]) (by rw [layerMean_eq, ← pull, he])
  rw [hc, pair_left] at key
  refine le_trans (le_of_eq ?_) key
  conv_lhs => rw [← he, lmean_map]
  refine lmean_congr fun S _ _ => ?_
  have hs : (univ.map e) \ S.map e = Sᶜ.map e := by rw [← map_sdiff, compl_eq_univ_sdiff]
  rw [hs, pull]
  congr 1
  unfold chi; simp only [mem_filter, mem_univ, true_and]

/-- A layer of a set with one more point. -/
lemma sum_layer_insert {Ω : Finset ι} {i : ι} (hi : i ∉ Ω) (k : ℕ) (f : Finset ι → ℝ) :
    ∑ S ∈ powersetCard (k + 1) (insert i Ω), f S = ∑ S ∈ powersetCard (k + 1) Ω, f S + ∑ A ∈ powersetCard k Ω, f (insert i A) := by
  have ni : ∀ A ∈ powersetCard k Ω, i ∉ A := fun A hA h => hi ((mem_powersetCard.1 hA).1 h)
  rw [powersetCard_succ_insert hi, sum_union, sum_image]
  · intro A hA B hB hAB
    rw [← erase_insert (ni A hA), ← erase_insert (ni B hB)]; exact congrArg (·.erase i) hAB
  · rw [disjoint_left]; intro S hS hS'
    obtain ⟨A, _, rfl⟩ := mem_image.1 hS'
    exact hi ((mem_powersetCard.1 hS).1 (mem_insert_self i A))

omit [DecidableEq ι] in
/-- If the mean is 0, the property fails on the layer. -/
lemma chi_zero {Ω : Finset ι} {a : ℕ} {P : Finset ι → Prop} (h : lmean Ω a (chi P) = 0) {S : Finset ι} (hS : S ∈ powersetCard a Ω) : ¬P S := by
  intro hp
  have c := choose_cast_pos (n := #Ω) (a := a) (by rw [← (mem_powersetCard.1 hS).2]; exact card_le_card (mem_powersetCard.1 hS).1)
  have h1 := (div_eq_zero_iff.1 h).resolve_right c.ne'
  have h2 := (sum_eq_zero_iff_of_nonneg fun S _ => chi_nonneg P S).1 h1 S hS
  simp [chi, hp] at h2

/-- The variance of a linear function is at most a multiple of the sum of squares. -/
lemma var_le {Ω : Finset ι} {a : ℕ} (y : ι → ℝ) (h : a ≤ #Ω) (h2 : 2 ≤ #Ω) :
    lmean Ω a (fun S => (∑ i ∈ S, y i - a / #Ω * ∑ i ∈ Ω, y i) ^ 2) ≤ a * (#Ω - a) / (#Ω * (#Ω - 1)) * ∑ i ∈ Ω, y i ^ 2 := by
  have n0 : (2 : ℝ) ≤ #Ω := by exact_mod_cast h2
  have h' : (a : ℝ) ≤ #Ω := by exact_mod_cast h
  set μ := (∑ i ∈ Ω, y i) / #Ω with hμ
  have hs : ∑ i ∈ Ω, y i = #Ω * μ := by rw [hμ]; field_simp
  have h0 : ∑ i ∈ Ω, (y i - μ) = 0 := by rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hs, sub_self]
  have e : lmean Ω a (fun S => (∑ i ∈ S, y i - a / #Ω * ∑ i ∈ Ω, y i) ^ 2) = lmean Ω a (fun S => (∑ i ∈ S, (y i - μ)) ^ 2) :=
    lmean_congr fun S _ hS => by rw [sum_sub_distrib, sum_const, hS, nsmul_eq_mul, hμ]; ring
  rw [e, var_lin h0 h h2]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (mul_nonneg (by linarith) (by linarith)))
  have : ∑ i ∈ Ω, (y i - μ) ^ 2 = ∑ i ∈ Ω, y i ^ 2 - #Ω * μ ^ 2 := by
    have : ∑ i ∈ Ω, (y i - μ) ^ 2 = ∑ i ∈ Ω, y i ^ 2 - 2 * μ * ∑ i ∈ Ω, y i + #Ω * μ ^ 2 := by
      rw [mul_sum, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
    rw [this, hs]; ring
  rw [this]; have : (0 : ℝ) ≤ #Ω * μ ^ 2 := by positivity
  linarith

omit [DecidableEq ι] in
/-- Cantelli's inequality on a layer. -/
lemma cantelli_layer {Ω : Finset ι} {a : ℕ} (h : a ≤ #Ω) (Z : Finset ι → ℝ) {μ d w : ℝ} (hd : 0 < d) (hμ : d ≤ μ) (hw : 0 ≤ w)
    (hm : lmean Ω a Z = μ) (hv : lmean Ω a (fun S => (Z S - μ) ^ 2) ≤ w) :
    d ^ 2 / (d ^ 2 + w) ≤ lmean Ω a (chi fun S => 0 ≤ Z S) := by
  have m0 : 0 < μ := hd.trans_le hμ
  set t := w / μ
  have t0 : 0 ≤ t := by positivity
  have s0 : 0 < (μ + t) ^ 2 := by positivity
  have h1 : 1 - (w + t ^ 2) / (μ + t) ^ 2 ≤ lmean Ω a (chi fun S => 0 ≤ Z S) := by
    have p : lmean Ω a (fun S => 1 + (-1 / (μ + t) ^ 2) * ((Z S - μ) ^ 2 + ((-2 * t) * Z S + (2 * t * μ + t ^ 2)))) ≤ lmean Ω a (chi fun S => 0 ≤ Z S) :=
      lmean_mono fun S _ _ => by
        have e : (Z S - μ) ^ 2 + ((-2 * t) * Z S + (2 * t * μ + t ^ 2)) = (Z S - μ - t) ^ 2 := by ring
        rw [e]
        by_cases hz : 0 ≤ Z S
        · simp only [chi, hz, ite_true]
          have : 0 ≤ (Z S - μ - t) ^ 2 / (μ + t) ^ 2 := by positivity
          calc _ = 1 - (Z S - μ - t) ^ 2 / (μ + t) ^ 2 := by ring
            _ ≤ 1 := by linarith
        · simp only [chi, hz, ite_false]
          have : 1 ≤ (Z S - μ - t) ^ 2 / (μ + t) ^ 2 := by rw [one_le_div s0]; nlinarith [not_le.1 hz]
          calc _ = 1 - (Z S - μ - t) ^ 2 / (μ + t) ^ 2 := by ring
            _ ≤ 0 := by linarith
    rw [lmean_add, lmean_const h, lmean_mul, lmean_add, lmean_add, lmean_mul, lmean_const h, hm] at p
    refine le_trans ?_ p
    have : (lmean Ω a (fun S => (Z S - μ) ^ 2) + t ^ 2) / (μ + t) ^ 2 ≤ (w + t ^ 2) / (μ + t) ^ 2 := by gcongr
    calc _ ≤ 1 - (lmean Ω a (fun S => (Z S - μ) ^ 2) + t ^ 2) / (μ + t) ^ 2 := by linarith
      _ = _ := by ring
  refine le_trans ?_ h1
  have e : 1 - (w + t ^ 2) / (μ + t) ^ 2 = μ ^ 2 / (μ ^ 2 + w) := by simp only [t]; field_simp; ring
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd.le hμ 2) hw]

end

lemma card_wins {n : ℕ} (k : ℕ) (x : Fin n → ℝ) : (#(wins k x) : ℝ) = ∑ S ∈ powersetCard k univ, chi (fun S => 0 ≤ ∑ i ∈ S, x i) S := by
  unfold wins chi; rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

lemma sum_eq_lmean {ι : Type*} {Ω : Finset ι} {a : ℕ} (h : a ≤ #Ω) (f : Finset ι → ℝ) :
    ∑ S ∈ powersetCard a Ω, f S = lmean Ω a f * (#Ω).choose a := by
  rw [lmean, div_mul_cancel₀ _ (choose_cast_pos h).ne']

/-- The last step of Parts 16 and 17. -/
lemma small_gap {C u v θ L g : ℝ} (hC : 0 < C) (hg : 0 < g) (u0 : 0 ≤ u) (u1 : u ≤ 1) (v0 : 0 ≤ v) (hv : v ≤ 3 * u)
    (h : L * u ≤ u * v + C * (u * v) ^ (3 / 4 : ℝ) + θ) (hθ : θ ≤ (L - g) * u) (hu : u < (g / (3 * (1 + C))) ^ 2) : u = 0 := by
  by_contra hne
  have up : 0 < u := lt_of_le_of_ne u0 (Ne.symm hne)
  have s0 := sqrt_pos.2 up
  have ss : √u * √u = u := mul_self_sqrt u0
  have s1 : √u ≤ 1 := sqrt_le_one.2 u1
  have h1 : (u * v) ^ (3 / 4 : ℝ) ≤ 3 * (u * √u) := by
    calc (u * v) ^ (3 / 4 : ℝ) ≤ (3 * u ^ 2) ^ (3 / 4 : ℝ) := rpow_le_rpow (by positivity) (by nlinarith) (by norm_num)
      _ = 3 ^ (3 / 4 : ℝ) * (u ^ 2) ^ (3 / 4 : ℝ) := mul_rpow (by norm_num) (by positivity)
      _ ≤ 3 * (u * √u) := by
        have a1 : (3 : ℝ) ^ (3 / 4 : ℝ) ≤ 3 := by
          calc (3 : ℝ) ^ (3 / 4 : ℝ) ≤ 3 ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 3 := rpow_one 3
        have a2 : (u ^ 2) ^ (3 / 4 : ℝ) = u * √u := by
          rw [← rpow_natCast, ← rpow_mul u0, sqrt_eq_rpow]
          nth_rw 2 [← rpow_one u]
          rw [← rpow_add up]; norm_num
        rw [a2]; gcongr
  have h2 : g * u ≤ 3 * (1 + C) * (u * √u) := by nlinarith [mul_le_mul_of_nonneg_left h1 hC.le, mul_nonneg u0 s0.le]
  have h3 : g ≤ 3 * (1 + C) * √u := le_of_mul_le_mul_right (by linarith) up
  have h4 : g / (3 * (1 + C)) ≤ √u := by rw [div_le_iff₀ (by positivity)]; linarith
  have h5 : (g / (3 * (1 + C))) ^ 2 ≤ √u ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
  rw [sq_sqrt u0] at h5; linarith

end KSums
