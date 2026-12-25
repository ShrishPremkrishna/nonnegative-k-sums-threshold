import KSums.Part10

/-!
# Means over the `a`-subsets of a finite set

`lmean Ω a f` is the mean of `f` over the `a`-subsets of `Ω`; first and second moments of linear functions, and the mean over
permutations.
-/

namespace KSums

open Finset Real

section
variable {ι : Type*}

/-- The mean of `f` over the `a`-subsets of `Ω`. -/
noncomputable def lmean (Ω : Finset ι) (a : ℕ) (f : Finset ι → ℝ) : ℝ := (∑ S ∈ powersetCard a Ω, f S) / (#Ω).choose a

lemma choose_cast_pos {n a : ℕ} (h : a ≤ n) : (0 : ℝ) < n.choose a := by exact_mod_cast Nat.choose_pos h

/-- `C(n, a) = n / (n + 1 - a) C(n + 1, a)` and its companion, without division. -/
lemma choose_down (n a : ℕ) (h : a ≤ n) : ((n + 1 : ℕ) : ℝ) * n.choose a = (n + 1 - a : ℝ) * (n + 1).choose a := by
  have h1 := Nat.choose_mul_succ_eq n a
  have h2 : ((n.choose a * (n + 1) : ℕ) : ℝ) = ((n + 1).choose a * (n + 1 - a) : ℕ) := by exact_mod_cast h1
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)] at h2
  push_cast at h2 ⊢; linarith

variable {Ω : Finset ι} {a : ℕ}

lemma lmean_add (f g : Finset ι → ℝ) : lmean Ω a (fun S => f S + g S) = lmean Ω a f + lmean Ω a g := by
  rw [lmean, sum_add_distrib, add_div]; rfl

lemma lmean_mul (c : ℝ) (f : Finset ι → ℝ) : lmean Ω a (fun S => c * f S) = c * lmean Ω a f := by
  rw [lmean, ← mul_sum, mul_div_assoc]; rfl

lemma lmean_sum {κ : Type*} (s : Finset κ) (f : κ → Finset ι → ℝ) : lmean Ω a (fun S => ∑ i ∈ s, f i S) = ∑ i ∈ s, lmean Ω a (f i) := by
  rw [lmean, sum_comm, sum_div]; rfl

lemma lmean_congr {f g : Finset ι → ℝ} (h : ∀ S, S ⊆ Ω → #S = a → f S = g S) : lmean Ω a f = lmean Ω a g := by
  rw [lmean, lmean, sum_congr rfl fun S hS => h S (mem_powersetCard.1 hS).1 (mem_powersetCard.1 hS).2]

lemma lmean_mono {f g : Finset ι → ℝ} (h : ∀ S, S ⊆ Ω → #S = a → f S ≤ g S) : lmean Ω a f ≤ lmean Ω a g :=
  div_le_div_of_nonneg_right (sum_le_sum fun S hS => h S (mem_powersetCard.1 hS).1 (mem_powersetCard.1 hS).2) (Nat.cast_nonneg _)

lemma lmean_nonneg {f : Finset ι → ℝ} (h : ∀ S, S ⊆ Ω → #S = a → 0 ≤ f S) : 0 ≤ lmean Ω a f :=
  div_nonneg (sum_nonneg fun S hS => h S (mem_powersetCard.1 hS).1 (mem_powersetCard.1 hS).2) (Nat.cast_nonneg _)

lemma lmean_const (h : a ≤ #Ω) (c : ℝ) : lmean Ω a (fun _ => c) = c := by
  rw [lmean, sum_const, card_powersetCard, nsmul_eq_mul, mul_div_cancel_left₀ _ (choose_cast_pos h).ne']

variable [DecidableEq ι]

/-- The fraction of the `a`-sets without the points of `J`. -/
lemma lmean_avoid {J : Finset ι} (hJ : J ⊆ Ω) :
    lmean Ω a (fun S => if Disjoint J S then 1 else 0) = (#Ω - #J).choose a / (#Ω).choose a := by
  have e : (powersetCard a Ω).filter (fun S => Disjoint J S) = powersetCard a (Ω \ J) := by
    ext S; simp only [mem_filter, mem_powersetCard, subset_sdiff, disjoint_comm (a := J)]; tauto
  rw [lmean, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, ← card_sdiff_of_subset hJ, e, card_powersetCard]

lemma avoid_one {i : ι} (hi : i ∈ Ω) (h : a ≤ #Ω) : lmean Ω a (fun S => if i ∈ S then 0 else 1) = 1 - a / #Ω := by
  have e : lmean Ω a (fun S => if i ∈ S then 0 else 1) = lmean Ω a (fun S => if Disjoint {i} S then 1 else 0) :=
    lmean_congr fun S _ _ => by by_cases h : i ∈ S <;> simp [h]
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (card_ne_zero_of_mem hi)
  rw [e, lmean_avoid (by simpa using hi), card_singleton, hn, Nat.succ_eq_add_one, Nat.add_sub_cancel]
  rw [hn] at h
  have hc := choose_cast_pos h
  rcases Nat.lt_or_ge n a with h' | h'
  · obtain rfl : a = n + 1 := by omega
    rw [Nat.choose_eq_zero_of_lt h']; simp
    rw [div_self (by positivity)]; simp
  · have := choose_down n a h'
    rw [div_eq_iff hc.ne']; push_cast at this ⊢; field_simp; linarith

lemma mean_mem {i : ι} (hi : i ∈ Ω) (h : a ≤ #Ω) : lmean Ω a (fun S => if i ∈ S then 1 else 0) = a / #Ω := by
  have e : lmean Ω a (fun S => (if i ∈ S then 1 else 0) + (if i ∈ S then 0 else 1)) = lmean Ω a (fun _ => 1) :=
    lmean_congr fun S _ _ => by split_ifs <;> simp
  rw [lmean_add, avoid_one hi h, lmean_const h] at e; linarith

lemma avoid_two {i j : ι} (hi : i ∈ Ω) (hj : j ∈ Ω) (hij : i ≠ j) (h : a ≤ #Ω) :
    lmean Ω a (fun S => (if i ∈ S then 0 else 1) * if j ∈ S then 0 else 1) = ((#Ω : ℝ) - a) * (#Ω - 1 - a) / (#Ω * (#Ω - 1)) := by
  have e : lmean Ω a (fun S => (if i ∈ S then 0 else 1) * if j ∈ S then 0 else 1) = lmean Ω a (fun S => if Disjoint {i, j} S then 1 else 0) :=
    lmean_congr fun S _ _ => by by_cases h : i ∈ S <;> by_cases h' : j ∈ S <;> simp [h, h']
  have h2 : ({i, j} : Finset ι) ⊆ Ω := by simp [insert_subset_iff, hi, hj]
  have c2 := card_le_card h2
  rw [card_pair hij] at c2
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' c2
  rw [e, lmean_avoid h2, card_pair hij, hn, Nat.add_sub_cancel]
  rw [hn] at h
  have hc := choose_cast_pos h
  rw [div_eq_iff hc.ne']
  push_cast
  rcases Nat.lt_or_ge n a with h' | h'
  · rw [Nat.choose_eq_zero_of_lt h']
    have : (((n : ℝ) + 2 - a) * (n + 2 - 1 - a)) = 0 := by
      rcases (by omega : a = n + 1 ∨ a = n + 2) with rfl | rfl <;> push_cast <;> ring
    rw [this]; simp
  · have h1 := choose_down n a h'
    have h2 := choose_down (n + 1) a (by omega)
    push_cast at h1 h2
    rw [show n + 1 + 1 = n + 2 from rfl] at h2
    have p1 : (0 : ℝ) < n + 1 := by positivity
    have p2 : (0 : ℝ) < n + 2 := by positivity
    rw [show (n : ℝ) + 2 - 1 = n + 1 by ring]
    field_simp
    linear_combination ((n : ℝ) + 2) * h1 + ((n : ℝ) + 1 - a) * h2

/-- The mean of a linear function. -/
lemma mean_lin (y : ι → ℝ) (h : a ≤ #Ω) : lmean Ω a (fun S => ∑ i ∈ S, y i) = a / #Ω * ∑ i ∈ Ω, y i := by
  have e : lmean Ω a (fun S => ∑ i ∈ S, y i) = lmean Ω a (fun S => ∑ i ∈ Ω, y i * if i ∈ S then 1 else 0) :=
    lmean_congr fun S hS _ => by simp only [mul_ite, mul_one, mul_zero]; rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 hS]
  rw [e, lmean_sum, mul_sum]
  exact sum_congr rfl fun i hi => by rw [lmean_mul, mean_mem hi h]; ring

/-- The second moment of a linear function of total 0. -/
lemma var_lin {y : ι → ℝ} (hy : ∑ i ∈ Ω, y i = 0) (h : a ≤ #Ω) (h2 : 2 ≤ #Ω) :
    lmean Ω a (fun S => (∑ i ∈ S, y i) ^ 2) = a * (#Ω - a) / (#Ω * (#Ω - 1)) * ∑ i ∈ Ω, y i ^ 2 := by
  have e : lmean Ω a (fun S => (∑ i ∈ S, y i) ^ 2) =
      lmean Ω a (fun S => ∑ i ∈ Ω, ∑ j ∈ Ω, y i * y j * ((if i ∈ S then 0 else 1) * if j ∈ S then 0 else 1)) :=
    lmean_congr fun S hS _ => by
      have : ∑ i ∈ S, y i = -∑ i ∈ Ω, y i * if i ∈ S then 0 else 1 := by
        have h1 : ∑ i ∈ Ω, (y i * if i ∈ S then 0 else 1) = ∑ i ∈ Ω \ S, y i := by
          rw [← sum_sdiff hS, sum_eq_zero (s := S) fun i hi => by simp [hi], add_zero]
          exact sum_congr rfl fun i hi => by simp [(mem_sdiff.1 hi).2]
        rw [h1]; linarith [sum_sdiff hS (f := y)]
      rw [this, neg_sq, sq, sum_mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have N1 : (0 : ℝ) < #Ω := by exact_mod_cast (by omega : 0 < #Ω)
  have N2 : (0 : ℝ) < #Ω - 1 := by
    have : (2 : ℝ) ≤ #Ω := by exact_mod_cast h2
    linarith
  set β : ℝ := ((#Ω : ℝ) - a) * (#Ω - 1 - a) / (#Ω * (#Ω - 1)) with hβ
  have inner : ∀ i ∈ Ω, ∑ j ∈ Ω, lmean Ω a (fun S => y i * y j * ((if i ∈ S then 0 else 1) * if j ∈ S then 0 else 1)) =
      (1 - a / #Ω - β) * y i ^ 2 := fun i hi => by
    have : ∀ j ∈ Ω, lmean Ω a (fun S => y i * y j * ((if i ∈ S then 0 else 1) * if j ∈ S then 0 else 1)) =
        β * y i * y j + if j = i then (1 - a / #Ω - β) * y i ^ 2 else 0 := fun j hj => by
      rw [lmean_mul]
      split_ifs with hij
      · subst hij
        rw [← avoid_one hi h]
        have : lmean Ω a (fun S => (if j ∈ S then 0 else 1) * if j ∈ S then (0 : ℝ) else 1) = lmean Ω a (fun S => if j ∈ S then 0 else 1) :=
          lmean_congr fun S _ _ => by split_ifs <;> simp
        rw [this]; ring
      · rw [avoid_two hi hj (Ne.symm hij) h]; ring
    rw [sum_congr rfl this, sum_add_distrib, ← mul_sum, hy, sum_ite_eq' Ω i, ite_eq_left hi]; ring
  rw [e, lmean_sum]
  simp only [lmean_sum]
  rw [sum_congr rfl inner, ← mul_sum]
  congr 1
  rw [hβ]; field_simp; ring

variable [Fintype ι]

lemma exists_perm {P S : Finset ι} (h : #P = #S) : ∃ τ : Equiv.Perm ι, P.map τ.toEmbedding = S := by
  let e : {x // x ∈ P} ≃ {x // x ∈ S} := P.equivOfCardEq h
  refine ⟨e.extendSubtype, eq_of_subset_of_card_le (fun x hx => ?_) (by rw [card_map, h])⟩
  obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
  exact e.extendSubtype_mem y hy

/-- The mean over all permutations of a function of the image of a fixed set. -/
lemma perm_mean (P : Finset ι) (F : Finset ι → ℝ) :
    (∑ σ : Equiv.Perm ι, F (P.map σ.toEmbedding)) / (Fintype.card ι).factorial = lmean univ (#P) F := by
  have h1 : ∀ S ∈ powersetCard (#P) (univ : Finset ι), ∑ σ : Equiv.Perm ι, F (S.map σ.toEmbedding) = ∑ σ : Equiv.Perm ι, F (P.map σ.toEmbedding) := fun S hS => by
    obtain ⟨τ, rfl⟩ := exists_perm (mem_powersetCard.1 hS).2.symm
    rw [← Equiv.sum_comp (Equiv.mulRight τ) fun σ : Equiv.Perm ι => F (P.map σ.toEmbedding)]
    exact sum_congr rfl fun σ _ => by rw [map_map]; rfl
  have h2 : ∀ σ : Equiv.Perm ι, ∑ S ∈ powersetCard (#P) (univ : Finset ι), F (S.map σ.toEmbedding) = ∑ S ∈ powersetCard (#P) (univ : Finset ι), F S := fun σ =>
    sum_equiv σ.finsetCongr (fun S => by simp [mem_powersetCard]) fun S _ => rfl
  have h3 := sum_congr rfl h1
  rw [sum_comm, sum_congr rfl fun σ _ => h2 σ, sum_const, sum_const, card_powersetCard, card_univ, card_univ, Fintype.card_perm,
    nsmul_eq_mul, nsmul_eq_mul] at h3
  have c1 := choose_cast_pos (card_le_univ P)
  have c2 : (0 : ℝ) < (Fintype.card ι).factorial := by exact_mod_cast Nat.factorial_pos _
  rw [lmean, card_univ, div_eq_div_iff c2.ne' c1.ne']; linarith

end

end KSums
