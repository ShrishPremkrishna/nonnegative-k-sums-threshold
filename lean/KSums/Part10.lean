import KSums.Part5

/-!
# Part 10: lists and sets of indices

`sum_powerset_ex`: the mean of a function of a weighted sum over the subsets of `U` is the mean `ex` over a list that enumerates `U`.
Everything else is a case of it.
-/

namespace KSums

open Finset Real

section
variable {ι : Type*} [DecidableEq ι]

/-- The mean over subsets of the set of a list without repetitions is the mean over the list. -/
lemma sum_powerset_ex (p : ℝ) (y : ι → ℝ) (f : ℝ → ℝ) : ∀ (L : List ι), L.Nodup → ∀ z,
    ∑ B ∈ L.toFinset.powerset, p ^ #B * (1 - p) ^ (#L.toFinset - #B) * f (z + (∑ i ∈ B, y i - p * ∑ i ∈ L.toFinset, y i)) =
      ex p f (L.map y) z := by
  intro L
  induction L with
  | nil => intro _ z; simp [ex]
  | cons i L ih =>
    intro hL z
    obtain ⟨hi, hL⟩ := List.nodup_cons.1 hL
    have hi' : i ∉ L.toFinset := by simpa using hi
    rw [List.toFinset_cons, sum_powerset_insert hi', card_insert_of_notMem hi', sum_insert hi', List.map_cons, ex, ← ih hL, ← ih hL,
      smul_eq_mul, smul_eq_mul]
    refine congrArg₂ (· + ·) (Eq.trans (sum_congr rfl fun B hB => ?_) (mul_sum _ _ _).symm)
      (Eq.trans (sum_congr rfl fun B hB => ?_) (mul_sum _ _ _).symm)
    · have h1 := card_le_card (mem_powerset.1 hB)
      rw [Nat.succ_sub h1, pow_succ,
        show z + (∑ i ∈ B, y i - p * (y i + ∑ i ∈ L.toFinset, y i)) = z - p * y i + (∑ i ∈ B, y i - p * ∑ i ∈ L.toFinset, y i) by ring]
      ring
    · have h2 : i ∉ B := fun h => hi' (mem_powerset.1 hB h)
      rw [card_insert_of_notMem h2, sum_insert h2, Nat.add_sub_add_right, pow_succ,
        show z + (y i + ∑ i ∈ B, y i - p * (y i + ∑ i ∈ L.toFinset, y i)) = z + (1 - p) * y i + (∑ i ∈ B, y i - p * ∑ i ∈ L.toFinset, y i) by ring]
      ring

/-- One element of a permuted image. -/
lemma perm_map_cons {L : List ι} {y : ι → ℝ} {w : ℝ} {r : List ℝ} (h : (L.map y).Perm (w :: r)) :
    ∃ i L', L.Perm (i :: L') ∧ y i = w ∧ (L'.map y).Perm r := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (h.mem_iff.2 List.mem_cons_self)
  refine ⟨i, L.erase i, List.perm_cons_erase hi, rfl, ?_⟩
  exact (((List.perm_cons_erase hi).map y).symm.trans h).cons_inv

variable [Fintype ι]

/-- The sum over the sets that avoid `J`. -/
lemma sum_avoid (p : ℝ) (J : Finset ι) (Φ : Finset ι → ℝ) :
    ∑ B : Finset ι, (if Disjoint J B then p ^ #B * (1 - p) ^ (Fintype.card ι - #B) * Φ B else 0) =
      (1 - p) ^ #J * ∑ B ∈ Jᶜ.powerset, p ^ #B * (1 - p) ^ (#Jᶜ - #B) * Φ B := by
  rw [← sum_filter, mul_sum]
  refine sum_congr (by ext B; simp [subset_compl_iff_disjoint_left]) fun B hB => ?_
  have h1 := card_le_card (mem_powerset.1 hB)
  rw [show Fintype.card ι - #B = #J + (#Jᶜ - #B) by have := card_add_card_compl J; omega, pow_add]; ring

/-- The sum over the sets that contain `i`. -/
lemma sum_through (p : ℝ) (i : ι) (Φ : Finset ι → ℝ) :
    ∑ B : Finset ι, (if i ∈ B then p ^ #B * (1 - p) ^ (Fintype.card ι - #B) * Φ B else 0) =
      p * ∑ B ∈ ({i}ᶜ : Finset ι).powerset, p ^ #B * (1 - p) ^ (#({i}ᶜ : Finset ι) - #B) * Φ (insert i B) := by
  have e : (univ : Finset (Finset ι)) = (insert i ({i}ᶜ : Finset ι)).powerset := by
    ext B; simp only [mem_univ, mem_powerset, true_iff]; intro x _; simp
  have hi : i ∉ ({i}ᶜ : Finset ι) := by simp
  rw [e, sum_powerset_insert hi, sum_eq_zero fun B hB => ite_eq_right fun h => hi (mem_powerset.1 hB h), zero_add, mul_sum]
  refine sum_congr rfl fun B hB => ?_
  have h2 : i ∉ B := fun h => hi (mem_powerset.1 hB h)
  have h1 := card_le_card (mem_powerset.1 hB)
  have h3 := card_add_card_compl ({i} : Finset ι)
  rw [card_singleton] at h3
  rw [ite_eq_left (mem_insert_self i B), card_insert_of_notMem h2, pow_succ, show Fintype.card ι - (#B + 1) = #({i}ᶜ : Finset ι) - #B by omega]
  ring

end

section
variable {n : ℕ}

lemma mean_ex (p : ℝ) (y : Fin n → ℝ) (f : ℝ → ℝ) (z : ℝ) :
    ∑ B : Finset (Fin n), p ^ #B * (1 - p) ^ (n - #B) * f (z + (∑ i ∈ B, y i - p * ∑ i, y i)) = ex p f (List.ofFn y) z := by
  have := sum_powerset_ex p y f (List.finRange n) (List.nodup_finRange n) z
  rw [List.toFinset_finRange, powerset_univ, card_univ, Fintype.card_fin] at this
  rw [this, List.ofFn_eq_map]

/-- The probability of losing. -/
lemma ex_neg (p : ℝ) (l : List ℝ) (z : ℝ) : ex p (fun y => if 0 ≤ y then (0 : ℝ) else 1) l z = 1 - pr p l z := by
  rw [pr, eq_sub_iff_add_eq, ← ex_add]
  refine Eq.trans (congrArg (fun f => ex p f l z) (funext fun y => ?_)) (ex_const p (1 : ℝ) l z)
  split_ifs <;> simp

lemma ofFn_nodup {L : List (Fin n)} (h : (List.finRange n).Perm L) : L.Nodup := h.nodup_iff.1 (List.nodup_finRange n)

theorem part10 : Part10 where
  mean p n y f z := mean_ex p y f z
  total p n y := by
    rw [pr, ← mean_ex]; unfold prodP Half
    refine sum_congr rfl fun B _ => ?_
    simp only [zero_add, Fintype.card_fin]; split_ifs <;> simp
  one p n y w r h := by
    rw [List.ofFn_eq_map] at h
    obtain ⟨i, L, hL, hw, hr⟩ := perm_map_cons h
    refine ⟨i, hw, ?_⟩
    obtain ⟨hi, nd⟩ := List.nodup_cons.1 (ofFn_nodup hL)
    have hU : L.toFinset = {i}ᶜ := by
      ext x; have := hL.mem_iff (a := x); simp only [List.mem_finRange, true_iff, List.mem_cons] at this
      simp only [List.mem_toFinset, mem_compl, mem_singleton]; exact ⟨fun h e => hi (e ▸ h), fun e => this.resolve_left e⟩
    rw [← pr_perm p hr, ← ex_neg, ← sum_powerset_ex p y _ L nd, hU]
    have e := sum_through p i fun B => if 0 ≤ ∑ j ∈ B, y j - p * ∑ j, y j then 0 else 1
    refine Eq.trans ?_ (e.trans ?_)
    · unfold prodP Half
      refine sum_congr rfl fun B _ => ?_
      by_cases h1 : i ∈ B <;> by_cases h2 : 0 ≤ ∑ j ∈ B, y j - p * ∑ j, y j <;> simp only [h1, h2] <;> simp
    · congr 1
      refine sum_congr rfl fun B hB => ?_
      have h2 : i ∉ B := fun h => by simpa using mem_powerset.1 hB h
      rw [sum_insert h2, ← sum_add_sum_compl ({i} : Finset (Fin n)) y, sum_singleton, hw,
        show w + ∑ j ∈ B, y j - p * (w + ∑ j ∈ ({i}ᶜ : Finset (Fin n)), y j) = (1 - p) * w + (∑ j ∈ B, y j - p * ∑ j ∈ ({i}ᶜ : Finset (Fin n)), y j) by ring]
  three p n y a b c r h := by
    rw [List.ofFn_eq_map] at h
    obtain ⟨i, L, hL, ha, hr⟩ := perm_map_cons h
    obtain ⟨j, L', hL', hb, hr'⟩ := perm_map_cons hr
    obtain ⟨k, L'', hL'', hc, hr''⟩ := perm_map_cons hr'
    have hP : (List.finRange n).Perm (i :: j :: k :: L'') := hL.trans ((hL'.trans (hL''.cons j)).cons i)
    have nd := ofFn_nodup hP
    simp only [List.nodup_cons, List.mem_cons, not_or] at nd
    obtain ⟨⟨ij, ik, iL⟩, ⟨jk, jL⟩, kL, nd⟩ := nd
    have hU : L''.toFinset = ({i, j, k} : Finset (Fin n))ᶜ := by
      ext x; have := hP.mem_iff (a := x); simp only [List.mem_finRange, true_iff, List.mem_cons] at this
      simp only [List.mem_toFinset, mem_compl, mem_insert, mem_singleton]
      constructor
      · rintro h (rfl | rfl | rfl) <;> contradiction
      · tauto
    have hS : ∑ x ∈ ({i, j, k} : Finset (Fin n)), y x = a + b + c := by
      rw [sum_insert (by simp [ij, ik]), sum_insert (by simp [jk]), sum_singleton, ha, hb, hc]; ring
    refine ⟨{i, j, k}, card_eq_three.2 ⟨i, j, k, ij, ik, jk, rfl⟩, hS, ?_, ?_⟩
    · rw [← sq2_perm hr'', sq2, List.map_map, ← hU, List.sum_toFinset _ nd]; rfl
    · have h3 : #({i, j, k} : Finset (Fin n)) = 3 := card_eq_three.2 ⟨i, j, k, ij, ik, jk, rfl⟩
      rw [← pr_perm p hr'', ← ex_neg, ← sum_powerset_ex p y _ L'' nd, hU, ← h3,
        ← sum_avoid p {i, j, k} fun B => if 0 ≤ -(p * (a + b + c)) + (∑ j ∈ B, y j - p * ∑ x ∈ ({i, j, k} : Finset (Fin n))ᶜ, y x) then 0 else 1]
      unfold prodP Half
      refine sum_congr rfl fun B _ => ?_
      rw [← sum_add_sum_compl ({i, j, k} : Finset (Fin n)) y, hS]
      rw [show -(p * (a + b + c)) + (∑ j ∈ B, y j - p * ∑ x ∈ ({i, j, k} : Finset (Fin n))ᶜ, y x) =
        ∑ j ∈ B, y j - p * (a + b + c + ∑ x ∈ ({i, j, k} : Finset (Fin n))ᶜ, y x) by ring]
      by_cases h1 : Disjoint {i, j, k} B <;>
        by_cases h2 : 0 ≤ ∑ j ∈ B, y j - p * (a + b + c + ∑ x ∈ ({i, j, k} : Finset (Fin n))ᶜ, y x) <;> simp only [h1, h2] <;> simp
  star p n i := by
    have e := sum_through p i fun _ => 1
    simp only [mul_one, sum_pow_mul_eq_add_pow, add_sub_cancel, one_pow] at e
    rw [← e]; exact sum_congr rfl fun B _ => by congr
  avoid p n J hJ := by
    have e := sum_avoid p J fun _ => 1
    simp only [mul_one, sum_pow_mul_eq_add_pow, add_sub_cancel, one_pow, hJ] at e
    rw [← e]; exact sum_congr rfl fun B _ => by congr

end

end KSums
