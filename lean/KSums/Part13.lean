import KSums.Interface

/-!
# Part 13: the second singular value of the disjointness operator

`DD f g` is the sum of `f S * g T` over all disjoint pairs. For `f` on the `a`-sets and `g` on the `b`-sets of `Ω` it is bounded by
`√(K * ∑ f ^ 2 * ∑ g ^ 2)`, where `K` depends on what `f` is orthogonal to. One step (`step_bound`) passes from `Ω` to `Ω` without two
points `j`, `l`: the function `f (S + j) - f (S + l)` satisfies one orthogonality condition less, and `K` stays the same. The step
is the inequality for an eigenvector of `R* R`, with the sum over the swaps `j ↔ l` as a second operator.
-/

namespace KSums.Layer

open Finset Real

set_option linter.unusedSectionVars false

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `f` lives on the `a`-sets of `Ω`. -/
def Sup (Ω : Finset ι) (a : ℕ) (f : Finset ι → ℝ) : Prop := ∀ S, S ∉ powersetCard a Ω → f S = 0

/-- The sum over all disjoint pairs. -/
def DD (f g : Finset ι → ℝ) : ℝ := ∑ S, ∑ T, if Disjoint S T then f S * g T else 0

/-- The sum of the products. -/
def ip (f g : Finset ι → ℝ) : ℝ := ∑ S, f S * g S

/-- Exchange of two points, on sets. -/
def sw (j l : ι) : Finset ι ≃ Finset ι := (Equiv.swap j l).finsetCongr

/-- What `f` changes by under an exchange. -/
def hh (j l : ι) (f : Finset ι → ℝ) (S : Finset ι) : ℝ := f S - f (sw j l S)

/-- The sum of all changes. -/
noncomputable def AA (Ω : Finset ι) (f : Finset ι → ℝ) (S : Finset ι) : ℝ := (1 / 2) * ∑ j ∈ Ω, ∑ l ∈ Ω, hh j l f S

/-- The operator of `DD`, cut to the `b`-sets of `Ω`. -/
def RR (Ω : Finset ι) (b : ℕ) (f : Finset ι → ℝ) (T : Finset ι) : ℝ :=
  if T ∈ powersetCard b Ω then ∑ S, if Disjoint S T then f S else 0 else 0

/-- The difference function on the sets without `j`, `l`. -/
def dd (j l : ι) (f : Finset ι → ℝ) (S : Finset ι) : ℝ := if j ∉ S ∧ l ∉ S then f (insert j S) - f (insert l S) else 0

/-! ### Algebra -/

lemma ip_comm (f g : Finset ι → ℝ) : ip f g = ip g f := sum_congr rfl fun _ _ => mul_comm _ _

lemma ip_self_nonneg (f : Finset ι → ℝ) : 0 ≤ ip f f := sum_nonneg fun _ _ => mul_self_nonneg _

lemma ip_cs (f g : Finset ι → ℝ) : ip f g ^ 2 ≤ ip f f * ip g g := by
  have := sum_mul_sq_le_sq_mul_sq univ f g
  simpa only [ip, ← sq] using this

lemma DD_eq_left {Ω : Finset ι} {b : ℕ} (f : Finset ι → ℝ) {g : Finset ι → ℝ} (hg : Sup Ω b g) : DD f g = ip (RR Ω b f) g := by
  unfold DD ip RR
  rw [sum_comm]
  refine sum_congr rfl fun T _ => ?_
  split_ifs with h
  · rw [sum_mul]; exact sum_congr rfl fun S _ => by split_ifs <;> simp
  · simp [hg T h]

lemma DD_symm (f g : Finset ι → ℝ) : DD f g = DD g f := by
  unfold DD; rw [sum_comm]
  exact sum_congr rfl fun T _ => sum_congr rfl fun S _ => by simp only [disjoint_comm, mul_comm]

lemma DD_eq_right {Ω : Finset ι} {a : ℕ} {f : Finset ι → ℝ} (g : Finset ι → ℝ) (hf : Sup Ω a f) : DD f g = ip f (RR Ω a g) := by
  rw [DD_symm, DD_eq_left g hf, ip_comm]

lemma DD_sub_left (f f' g : Finset ι → ℝ) : DD (fun S => f S - f' S) g = DD f g - DD f' g := by
  simp only [DD, ← sum_sub_distrib]
  exact sum_congr rfl fun S _ => sum_congr rfl fun T _ => by split_ifs <;> ring

lemma DD_sub_right (f g g' : Finset ι → ℝ) : DD f (fun S => g S - g' S) = DD f g - DD f g' := by
  rw [DD_symm, DD_sub_left, DD_symm g, DD_symm g']

lemma sw_sw (j l : ι) (S : Finset ι) : sw j l (sw j l S) = S := by
  simp [sw, Equiv.finsetCongr, Finset.map_map]
  ext x; simp

lemma mem_sw {j l x : ι} {S : Finset ι} : x ∈ sw j l S ↔ Equiv.swap j l x ∈ S := by
  simp only [sw, Equiv.finsetCongr_apply, mem_map_equiv, Equiv.symm_swap]

lemma card_sw (j l : ι) (S : Finset ι) : #(sw j l S) = #S := by simp [sw]

lemma DD_sw (j l : ι) (f g : Finset ι → ℝ) : DD (fun S => f (sw j l S)) (fun S => g (sw j l S)) = DD f g := by
  unfold DD
  rw [← Equiv.sum_comp (sw j l)]
  refine sum_congr rfl fun S _ => ?_
  rw [← Equiv.sum_comp (sw j l)]
  refine sum_congr rfl fun T _ => ?_
  simp only [sw_sw]
  simp [sw]

lemma ip_sw (j l : ι) (f g : Finset ι → ℝ) : ip (fun S => f (sw j l S)) (fun S => g (sw j l S)) = ip f g :=
  Equiv.sum_comp (sw j l) fun S => f S * g S

lemma DD_hh (j l : ι) (f g : Finset ι → ℝ) : DD (hh j l f) g = 1 / 2 * DD (hh j l f) (hh j l g) := by
  have h1 := DD_sw j l f g
  have h2 := DD_sw j l (fun S => f (sw j l S)) g
  simp only [sw_sw] at h2
  unfold hh
  rw [DD_sub_right, DD_sub_left, DD_sub_left]
  linarith

lemma ip_hh (j l : ι) (f g : Finset ι → ℝ) : ip (hh j l f) g = 1 / 2 * ip (hh j l f) (hh j l g) := by
  have h1 := ip_sw j l f g
  have h2 := ip_sw j l (fun S => f (sw j l S)) g
  simp only [sw_sw] at h2
  simp only [ip, hh, sub_mul, mul_sub, sum_sub_distrib] at h1 h2 ⊢
  linarith

lemma DD_AA (Ω : Finset ι) (f g : Finset ι → ℝ) :
    DD (AA Ω f) g = 1 / 4 * ∑ j ∈ Ω, ∑ l ∈ Ω, DD (hh j l f) (hh j l g) := by
  have h : DD (AA Ω f) g = 1 / 2 * ∑ j ∈ Ω, ∑ l ∈ Ω, DD (hh j l f) g := by
    simp only [DD, AA]
    simp only [mul_sum]
    symm
    calc _ = ∑ j ∈ Ω, ∑ S, ∑ l ∈ Ω, ∑ T, 1 / 2 * (if Disjoint S T then hh j l f S * g T else 0) :=
          sum_congr rfl fun j _ => sum_comm
      _ = ∑ S, ∑ j ∈ Ω, ∑ T, ∑ l ∈ Ω, 1 / 2 * (if Disjoint S T then hh j l f S * g T else 0) := by
          rw [sum_comm]; exact sum_congr rfl fun S _ => sum_congr rfl fun j _ => sum_comm
      _ = ∑ S, ∑ T, ∑ j ∈ Ω, ∑ l ∈ Ω, 1 / 2 * (if Disjoint S T then hh j l f S * g T else 0) :=
          sum_congr rfl fun S _ => sum_comm
      _ = _ := by
          refine sum_congr rfl fun S _ => sum_congr rfl fun T _ => ?_
          split_ifs
          · simp only [sum_mul]; exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => by ring
          · simp
  rw [h]
  simp only [DD_hh _ _ f g, ← mul_sum]; ring

lemma ip_AA (Ω : Finset ι) (f g : Finset ι → ℝ) :
    ip (AA Ω f) g = 1 / 4 * ∑ j ∈ Ω, ∑ l ∈ Ω, ip (hh j l f) (hh j l g) := by
  have h : ip (AA Ω f) g = 1 / 2 * ∑ j ∈ Ω, ∑ l ∈ Ω, ip (hh j l f) g := by
    simp only [ip, AA, mul_sum]
    symm
    calc _ = ∑ j ∈ Ω, ∑ S, ∑ l ∈ Ω, 1 / 2 * (hh j l f S * g S) := sum_congr rfl fun j _ => sum_comm
      _ = ∑ S, ∑ j ∈ Ω, ∑ l ∈ Ω, 1 / 2 * (hh j l f S * g S) := sum_comm
      _ = _ := by
          refine sum_congr rfl fun S _ => ?_
          simp only [sum_mul]; exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => by ring
  rw [h]
  simp only [ip_hh _ _ f g, ← mul_sum]; ring

lemma DD_AA_comm (Ω : Finset ι) (f g : Finset ι → ℝ) : DD (AA Ω f) g = DD f (AA Ω g) := by
  rw [DD_AA, DD_symm f, DD_AA]; simp only [DD_symm (hh _ _ g)]

/-! ### Supports -/

lemma sw_mem {Ω : Finset ι} {a : ℕ} {j l : ι} (hj : j ∈ Ω) (hl : l ∈ Ω) {S : Finset ι} :
    sw j l S ∈ powersetCard a Ω ↔ S ∈ powersetCard a Ω := by
  have h : ∀ S, S ⊆ Ω → sw j l S ⊆ Ω := fun S h x hx => by
    have := h (mem_sw.1 hx)
    rw [Equiv.swap_apply_def] at this
    split_ifs at this with e e' <;> simp_all
  simp only [mem_powersetCard, card_sw]
  exact and_congr_left fun _ => ⟨fun H => by simpa [sw_sw] using h _ H, h S⟩

lemma Sup.AA {Ω : Finset ι} {a : ℕ} {f : Finset ι → ℝ} (h : Sup Ω a f) : Sup Ω a (AA Ω f) := fun S hS => by
  unfold Layer.AA hh
  rw [sum_eq_zero, mul_zero]
  exact fun j hj => sum_eq_zero fun l hl => by rw [h S hS, h _ (mt (sw_mem hj hl).1 hS), sub_zero]

lemma sup_RR (Ω : Finset ι) (b : ℕ) (f : Finset ι → ℝ) : Sup Ω b (RR Ω b f) := fun _ h => by simp [RR, h]

lemma sup_dd {Ω : Finset ι} {a : ℕ} (j l : ι) {f : Finset ι → ℝ} (h : Sup Ω (a + 1) f) :
    Sup (Ω \ {j, l}) a (dd j l f) := fun S hS => by
  unfold dd
  split_ifs with m
  · rw [h, h, sub_zero] <;> simp only [mem_powersetCard, not_and, subset_iff, mem_sdiff, mem_insert, mem_singleton] at hS ⊢ <;>
      intro H c <;> rw [card_insert_of_notMem (by tauto)] at c <;> refine hS (fun x hx => ⟨H (.inr hx), ?_⟩) (by omega) <;>
      rintro (rfl | rfl) <;> tauto
  · rfl

/-! ### Two points -/

lemma sum_split {j l : ι} (hjl : j ≠ l) (F : Finset ι → ℝ) (h : ∀ S, (j ∈ S ↔ l ∈ S) → F S = 0) :
    ∑ S, F S = ∑ S : Finset ι, if j ∉ S ∧ l ∉ S then F (insert j S) + F (insert l S) else 0 := by
  have e : (univ : Finset ι) = insert j (insert l (univ \ {j, l})) := by ext x; simp; tauto
  have e' : (univ : Finset (Finset ι)) = (insert j (insert l (univ \ {j, l}))).powerset := by rw [← e, powerset_univ]
  conv_lhs => rw [e', sum_powerset_insert (by simp [hjl]), sum_powerset_insert (by simp), sum_powerset_insert (by simp)]
  rw [← sum_filter, show (univ.filter fun S : Finset ι => j ∉ S ∧ l ∉ S) = (univ \ {j, l}).powerset by
    ext S; simp only [mem_filter, mem_univ, true_and, mem_powerset, subset_iff, mem_sdiff, mem_insert, mem_singleton]
    exact ⟨fun h x hx => by rintro (rfl | rfl) <;> tauto, fun h => ⟨fun H => h H (.inl rfl), fun H => h H (.inr rfl)⟩⟩, sum_add_distrib]
  have a1 : ∑ t ∈ (univ \ {j, l}).powerset, F t = 0 := sum_eq_zero fun S hS => h S (by
    simp only [mem_powerset, subset_iff, mem_sdiff, mem_insert, mem_singleton] at hS
    exact ⟨fun H => (hS H).2 (.inl rfl) |>.elim, fun H => (hS H).2 (.inr rfl) |>.elim⟩)
  have a2 : ∑ t ∈ (univ \ {j, l}).powerset, F (insert j (insert l t)) = 0 := sum_eq_zero fun S _ => h _ (by simp)
  rw [a1, a2]; ring

lemma hh_zero {j l : ι} (f : Finset ι → ℝ) {S : Finset ι} (h : j ∈ S ↔ l ∈ S) : hh j l f S = 0 := by
  have : sw j l S = S := by
    ext x; rw [mem_sw]
    rcases eq_or_ne x j with rfl | hj
    · simp [h]
    rcases eq_or_ne x l with rfl | hl
    · simp [h]
    rw [Equiv.swap_apply_of_ne_of_ne hj hl]
  simp [hh, this]

lemma sw_insert {j l : ι} {S : Finset ι} (hj : j ∉ S) (hl : l ∉ S) : sw j l (insert j S) = insert l S := by
  ext x; rw [mem_sw]
  rcases eq_or_ne x j with rfl | hj'
  · rcases eq_or_ne x l with rfl | hl' <;> simp_all [eq_comm]
  rcases eq_or_ne x l with rfl | hl'
  · simp
  rw [Equiv.swap_apply_of_ne_of_ne hj' hl']; simp [hj', hl']

lemma hh_left {j l : ι} (f : Finset ι → ℝ) {S : Finset ι} (h : j ∉ S ∧ l ∉ S) : hh j l f (insert j S) = dd j l f S := by
  rw [dd, ite_eq_left h, hh, sw_insert h.1 h.2]

lemma hh_right {j l : ι} (f : Finset ι → ℝ) {S : Finset ι} (h : j ∉ S ∧ l ∉ S) : hh j l f (insert l S) = -dd j l f S := by
  rw [dd, ite_eq_left h, hh, ← sw_insert h.1 h.2, sw_sw]; ring

lemma ip_dd {j l : ι} (hjl : j ≠ l) (f : Finset ι → ℝ) : ip (hh j l f) (hh j l f) = 2 * ip (dd j l f) (dd j l f) := by
  unfold ip
  rw [sum_split hjl _ fun S h => by rw [hh_zero f h, zero_mul], mul_sum]
  refine sum_congr rfl fun S _ => ?_
  split_ifs with h
  · rw [hh_left f h, hh_right f h]; ring
  · simp [dd, h]

lemma DD_dd {j l : ι} (hjl : j ≠ l) (f g : Finset ι → ℝ) : DD (hh j l f) (hh j l g) = -2 * DD (dd j l f) (dd j l g) := by
  unfold DD
  rw [sum_split hjl _ fun S h => by simp [hh_zero f h], mul_sum]
  refine sum_congr rfl fun S _ => ?_
  split_ifs with h
  · rw [← sum_add_distrib, sum_split hjl _ fun T hT => by simp [hh_zero g hT], mul_sum]
    refine sum_congr rfl fun T _ => ?_
    by_cases hT : j ∉ T ∧ l ∉ T
    · have d1 : ¬Disjoint (insert j S) (insert j T) := by simp
      have d2 : ¬Disjoint (insert l S) (insert l T) := by simp
      have d3 : Disjoint (insert j S) (insert l T) ↔ Disjoint S T := by simp [h, hT, hjl.symm]
      have d4 : Disjoint (insert l S) (insert j T) ↔ Disjoint S T := by simp [h, hT, hjl]
      rw [ite_eq_left hT]
      simp only [d1, d2, d3, d4, hh_left f h, hh_right f h, hh_left g hT, hh_right g hT]
      split_ifs <;> first | contradiction | ring
    · simp [dd, hT]
  · simp [dd, h]

/-! ### Counting -/

/-- The indicator of the `a`-sets of `Ω`. -/
def one (Ω : Finset ι) (a : ℕ) (S : Finset ι) : ℝ := if S ∈ powersetCard a Ω then 1 else 0

lemma sup_one (Ω : Finset ι) (a : ℕ) : Sup Ω a (one Ω a) := fun S h => by simp [one, h]

lemma mul_one' {Ω : Finset ι} {a : ℕ} {f : Finset ι → ℝ} (h : Sup Ω a f) (S : Finset ι) : f S * one Ω a S = f S := by
  unfold one; split_ifs with hS
  · ring
  · simp [h S hS]

lemma count {Ω S : Finset ι} {a b : ℕ} (hS : S ∈ powersetCard a Ω) :
    ∑ T, (if Disjoint S T then one Ω b T else 0) = ((#Ω - a).choose b : ℕ) := by
  obtain ⟨h1, h2⟩ := mem_powersetCard.1 hS
  rw [← h2, ← card_sdiff_of_subset h1, ← card_powersetCard, card_eq_sum_ones, Nat.cast_sum, ← sum_filter]
  simp only [one, Nat.cast_one]
  rw [← sum_filter, filter_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext T
  simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_sdiff, disjoint_comm]
  tauto

lemma count_mem {Ω S : Finset ι} {a b : ℕ} (hS : S ∈ powersetCard a Ω) {i : ι} (hi : i ∈ Ω) :
    ∑ T, (if Disjoint S T then if i ∈ T then one Ω b T else 0 else 0) =
      if i ∈ S then 0 else (((#Ω - a).choose b : ℕ) : ℝ) - ((#Ω - a - 1).choose b : ℕ) := by
  split_ifs with h
  · exact sum_eq_zero fun T _ => by
      split_ifs with h1 h2
      · exact (disjoint_left.1 h1 h h2).elim
      all_goals rfl
  · obtain ⟨h1, h2⟩ := mem_powersetCard.1 hS
    have hS' : S ∈ powersetCard a (Ω.erase i) :=
      mem_powersetCard.2 ⟨fun x hx => mem_erase.2 ⟨by rintro rfl; exact h hx, h1 hx⟩, h2⟩
    have c := count (b := b) hS'
    rw [card_erase_of_mem hi, Nat.sub_right_comm] at c
    rw [← count (b := b) hS, ← c, ← sum_sub_distrib]
    refine sum_congr rfl fun T _ => ?_
    by_cases hd : Disjoint S T <;> by_cases ht : i ∈ T <;> simp [hd, ht, one, subset_erase]

lemma sum_eq_ip {Ω : Finset ι} {a : ℕ} {f : Finset ι → ℝ} (h : Sup Ω a f) : ∑ S, f S = ip f (one Ω a) :=
  sum_congr rfl fun S _ => (mul_one' h S).symm

lemma sum_RR {Ω : Finset ι} {a b : ℕ} {f : Finset ι → ℝ} (h : Sup Ω a f) :
    ∑ T, RR Ω b f T = ((#Ω - a).choose b : ℕ) * ∑ S, f S := by
  rw [sum_eq_ip (sup_RR Ω b f), ← DD_eq_left f (sup_one Ω b), DD_eq_right _ h, ip, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  by_cases hS : S ∈ powersetCard a Ω
  · rw [RR, ite_eq_left hS]
    simp only [disjoint_comm (b := S)]
    rw [count hS]; ring
  · simp [h S hS]

lemma sum_RR_mem {Ω : Finset ι} {a b : ℕ} {f : Finset ι → ℝ} (h : Sup Ω a f) {i : ι} (hi : i ∈ Ω) :
    ∑ T, (if i ∈ T then RR Ω b f T else 0) =
      (((#Ω - a).choose b : ℕ) - ((#Ω - a - 1).choose b : ℕ) : ℝ) * (∑ S, f S - ∑ S, if i ∈ S then f S else 0) := by
  have s : Sup Ω b (fun T => if i ∈ T then one Ω b T else 0) := fun T hT => by simp [sup_one Ω b T hT]
  have e : ∑ T, (if i ∈ T then RR Ω b f T else 0) = ip (RR Ω b f) (fun T => if i ∈ T then one Ω b T else 0) :=
    sum_congr rfl fun T _ => by
      by_cases ht : i ∈ T
      · simp [ht, mul_one' (sup_RR Ω b f)]
      · simp [ht]
  rw [e, ← DD_eq_left f s, DD_eq_right _ h, ip, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  by_cases hS : S ∈ powersetCard a Ω
  · rw [RR, ite_eq_left hS]
    simp only [disjoint_comm (b := S)]
    rw [count_mem hS hi]; split_ifs <;> ring
  · simp [h S hS]

/-- The bound without conditions: rows and columns have at most `C(N - a, b)` and `C(N - b, a)` entries. -/
lemma bound_zero {Ω : Finset ι} {a b : ℕ} {f g : Finset ι → ℝ} (hf : Sup Ω a f) (hg : Sup Ω b g) :
    DD f g ^ 2 ≤ (((#Ω - a).choose b * (#Ω - b).choose a : ℕ) : ℝ) * (ip f f * ip g g) := by
  have e1 : DD f g = ∑ x ∈ univ.filter (fun x : Finset ι × Finset ι => Disjoint x.1 x.2),
      (f x.1 * one Ω b x.2) * (one Ω a x.1 * g x.2) := by
    rw [sum_filter, ← univ_product_univ, sum_product]
    refine sum_congr rfl fun S _ => sum_congr rfl fun T _ => ?_
    split_ifs
    · rw [show f S * one Ω b T * (one Ω a S * g T) = (f S * one Ω a S) * (g T * one Ω b T) by ring, mul_one' hf, mul_one' hg]
    · rfl
  have key : ∀ (a b : ℕ) (f : Finset ι → ℝ), Sup Ω a f →
      ∑ S, ∑ T, (if Disjoint S T then (f S * one Ω b T) ^ 2 else 0) = ((#Ω - a).choose b : ℕ) * ip f f := fun a b f hf => by
    rw [ip, mul_sum]
    refine sum_congr rfl fun S _ => ?_
    by_cases hS : S ∈ powersetCard a Ω
    · rw [← count hS, sum_mul]
      refine sum_congr rfl fun T _ => ?_
      split_ifs
      · unfold one; split_ifs <;> ring
      · ring
    · simp [hf S hS]
  rw [e1]
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans (le_of_eq ?_)
  rw [sum_filter, sum_filter, ← univ_product_univ, sum_product, sum_product_right, key a b f hf]
  have : ∑ T, ∑ S, (if Disjoint S T then (one Ω a S * g T) ^ 2 else 0) = ((#Ω - b).choose a : ℕ) * ip g g := by
    rw [← key b a g hg]
    exact sum_congr rfl fun T _ => sum_congr rfl fun S _ => by rw [mul_comm]; simp only [disjoint_comm]
  rw [this]
  push_cast; ring

/-! ### The step -/

lemma const_of_swaps {Ω : Finset ι} {f : Finset ι → ℝ} (h : ∀ j ∈ Ω, ∀ l ∈ Ω, ∀ S, hh j l f S = 0) {a : ℕ} {S' : Finset ι}
    (hS' : S' ∈ powersetCard a Ω) : ∀ n, ∀ S ∈ powersetCard a Ω, #(S \ S') = n → f S = f S' := by
  intro n
  induction n with
  | zero =>
    intro S hS h0
    rw [card_eq_zero, sdiff_eq_empty_iff_subset] at h0
    rw [eq_of_subset_of_card_le h0 (by rw [(mem_powersetCard.1 hS).2, (mem_powersetCard.1 hS').2])]
  | succ n ih =>
    intro S hS hn
    obtain ⟨hs1, hs2⟩ := mem_powersetCard.1 hS
    obtain ⟨hs1', hs2'⟩ := mem_powersetCard.1 hS'
    obtain ⟨j, hj⟩ := card_pos.1 (by omega : 0 < #(S \ S'))
    have : #(S' \ S) = #(S \ S') := card_sdiff_comm (hs2'.trans hs2.symm)
    obtain ⟨l, hl⟩ := card_pos.1 (by omega : 0 < #(S' \ S))
    rw [mem_sdiff] at hj hl
    have hjl : j ≠ l := by rintro rfl; exact hj.2 hl.1
    have e := h j (hs1 hj.1) l (hs1' hl.1) S
    rw [hh, sub_eq_zero] at e
    rw [e]
    refine ih _ ((sw_mem (hs1 hj.1) (hs1' hl.1)).2 hS) ?_
    have : sw j l S \ S' = (S \ S').erase j := by
      ext x; simp only [mem_sdiff, mem_erase, mem_sw]
      rcases eq_or_ne x j with rfl | h1
      · simp [hl.2]
      rcases eq_or_ne x l with rfl | h2
      · simp [hl.1]
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; simp [h1]
    rw [this, card_erase_of_mem (mem_sdiff.2 hj), hn]; rfl

/-- If no eigenvalue on an invariant space is above `K`, the quadratic form is at most `K`. -/
lemma le_of_eigen {X : Type} [Fintype X] (W : Submodule ℝ (X → ℝ)) (Q : (X → ℝ) →ₗ[ℝ] (X → ℝ))
    (sym : ∀ f ∈ W, ∀ g ∈ W, ∑ x, Q f x * g x = ∑ x, f x * Q g x) (inv : ∀ f ∈ W, Q f ∈ W) {K : ℝ}
    (h : ∀ f ∈ W, f ≠ 0 → ∀ μ : ℝ, Q f = μ • f → μ ≤ K) (f : X → ℝ) (hf : f ∈ W) :
    ∑ x, f x * Q f x ≤ K * ∑ x, f x * f x := by
  let e := WithLp.linearEquiv 2 ℝ (X → ℝ)
  let W' : Submodule ℝ (EuclideanSpace ℝ X) := W.comap e.toLinearMap
  let T : EuclideanSpace ℝ X →ₗ[ℝ] EuclideanSpace ℝ X := e.symm.toLinearMap ∘ₗ Q ∘ₗ e.toLinearMap
  have hT : ∀ v ∈ W', T v ∈ W' := fun v hv => inv _ hv
  let R := T.restrict hT
  have hin : ∀ u v : W', inner ℝ u v = ∑ x, e u x * e v x := fun u v => by
    rw [Submodule.coe_inner, PiLp.inner_apply]
    exact sum_congr rfl fun x _ => by simp [e, mul_comm]
  have hs : R.IsSymmetric := fun u v => by
    rw [hin, hin]; exact sym (e u) u.2 (e v) v.2
  let b := hs.eigenvectorBasis rfl
  let v : W' := ⟨e.symm f, hf⟩
  have e1 : ∑ x, f x * Q f x = inner ℝ v (R v) := (hin v (R v)).symm
  have e2 : ∑ x, f x * f x = inner ℝ v v := (hin v v).symm
  rw [e1, e2, ← b.sum_inner_mul_inner, ← b.sum_inner_mul_inner, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hb : R (b i) = hs.eigenvalues rfl i • b i := hs.apply_eigenvectorBasis rfl i
  rw [← hs (b i) v, hb, inner_smul_left, real_inner_comm v (b i)]
  have : hs.eigenvalues rfl i ≤ K := by
    refine h (e (b i)) (b i).2 (fun h0 => ?_) _ (congrArg (fun u : W' => e u) hb)
    have : b i = 0 := by ext1; exact e.injective (by rw [h0]; rfl)
    exact b.orthonormal.ne_zero i this
  simp only [conj_trivial]
  nlinarith [mul_le_mul_of_nonneg_right this (mul_self_nonneg (inner ℝ v (b i)))]

/-- `RR` as a linear map. -/
def RL (Ω : Finset ι) (b : ℕ) : (Finset ι → ℝ) →ₗ[ℝ] (Finset ι → ℝ) where
  toFun := RR Ω b
  map_add' f g := by
    ext T; simp only [RR, Pi.add_apply]; split_ifs
    · rw [← sum_add_distrib]; exact sum_congr rfl fun S _ => by split_ifs <;> simp
    · simp
  map_smul' c f := by
    ext T; simp only [RR, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs
    · rw [mul_sum]; exact sum_congr rfl fun S _ => by split_ifs <;> simp
    · simp

/-- One step: a bound for the difference functions is a bound for the functions. -/
lemma step_bound {Ω : Finset ι} {a b : ℕ} {K : ℝ} (hK : 0 ≤ K) (W : Submodule ℝ (Finset ι → ℝ)) (hs : ∀ f ∈ W, Sup Ω a f)
    (h0 : ∀ f ∈ W, ∑ S, f S = 0) (inv : ∀ f ∈ W, RR Ω a (RR Ω b f) ∈ W)
    (H : ∀ j ∈ Ω, ∀ l ∈ Ω, j ≠ l → ∀ f ∈ W, ∀ g, Sup Ω b g →
      DD (dd j l f) (dd j l g) ^ 2 ≤ K * (ip (dd j l f) (dd j l f) * ip (dd j l g) (dd j l g)))
    {f g : Finset ι → ℝ} (hf : f ∈ W) (hg : Sup Ω b g) : DD f g ^ 2 ≤ K * (ip f f * ip g g) := by
  -- the inequality with the second operator
  have hA : ∀ f ∈ W, ∀ g, Sup Ω b g → DD (AA Ω f) g ^ 2 ≤ K * (ip (AA Ω f) f * ip (AA Ω g) g) := fun f hf g hg => by
    have cs := sum_sq_le_sum_mul_sum_of_sq_le_mul (Ω ×ˢ Ω) (r := fun x => DD (hh x.1 x.2 f) (hh x.1 x.2 g))
      (f := fun x => K * ip (hh x.1 x.2 f) (hh x.1 x.2 f)) (g := fun x => ip (hh x.1 x.2 g) (hh x.1 x.2 g))
      (fun x _ => mul_nonneg hK (ip_self_nonneg _)) (fun x _ => ip_self_nonneg _) (fun x hx => by
        obtain ⟨j, l⟩ := x
        obtain ⟨hj, hl⟩ := mem_product.1 hx
        rcases eq_or_ne j l with rfl | hjl
        · have : ∀ f : Finset ι → ℝ, hh j j f = fun _ => 0 := fun f => funext fun S => hh_zero f Iff.rfl
          simp [this, DD, ip]
        · have := H j hj l hl hjl f hf g hg
          simp only [DD_dd hjl, ip_dd hjl]; nlinarith)
    rw [← mul_sum, sum_product, sum_product, sum_product] at cs
    rw [DD_AA, ip_AA, ip_AA]; nlinarith
  have eig : ∀ f ∈ W, f ≠ 0 → ∀ μ : ℝ, (RL Ω a ∘ₗ RL Ω b) f = μ • f → μ ≤ K := fun f hf hne μ hμ => by
    have hμ' : RR Ω a (RR Ω b f) = μ • f := hμ
    have sf := hs f hf
    have sg := sup_RR Ω b f
    have ismul : ∀ u, ip u (μ • f) = μ * ip u f := fun u => by
      simp only [ip, Pi.smul_apply, smul_eq_mul, mul_sum]; exact sum_congr rfl fun _ _ => by ring
    have m0 : 0 ≤ μ * ip f f := by rw [← ismul, ← hμ', ← DD_eq_right _ sf, DD_eq_left _ sg]; exact ip_self_nonneg _
    have hE : 0 ≤ ip (AA Ω f) f := by
      rw [ip_AA]; exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => ip_self_nonneg _)
    have hE' : ip (AA Ω f) f ≠ 0 := fun h => hne (by
      rw [ip_AA] at h
      have z : ∀ j ∈ Ω, ∀ l ∈ Ω, ∀ S, hh j l f S = 0 := fun j hj l hl S => by
        have h1 := (sum_eq_zero_iff_of_nonneg fun j _ => sum_nonneg fun l _ => ip_self_nonneg (hh j l f)).1
          ((mul_eq_zero.1 h).resolve_left (by norm_num)) j hj
        have h2 := (sum_eq_zero_iff_of_nonneg fun l _ => ip_self_nonneg (hh j l f)).1 h1 l hl
        exact mul_self_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun S _ => mul_self_nonneg (hh j l f S)).1 h2 S (mem_univ _))
      ext S
      by_cases hS : S ∈ powersetCard a Ω
      · have t := h0 f hf
        rw [← sum_subset (subset_univ (powersetCard a Ω)) fun S _ h => sf S h,
          sum_congr rfl fun S' h => const_of_swaps z hS _ S' h rfl, sum_const, nsmul_eq_mul] at t
        exact (mul_eq_zero.1 t).resolve_left (by exact_mod_cast (card_pos.2 ⟨S, hS⟩).ne')
      · exact sf S hS)
    have hE0 := lt_of_le_of_ne hE hE'.symm
    have e1 : DD (AA Ω f) (RR Ω b f) = μ * ip (AA Ω f) f := by rw [DD_eq_right _ sf.AA, hμ', ismul]
    have e2 : ip (AA Ω (RR Ω b f)) (RR Ω b f) = μ * ip (AA Ω f) f := by
      rw [ip_comm, ← DD_eq_left f sg.AA, ← DD_AA_comm, e1]
    have := hA f hf _ sg
    rw [e1, e2] at this
    have hf0 : 0 < ip f f := lt_of_le_of_ne (ip_self_nonneg f) fun h => hne (by
      ext S; exact mul_self_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun S _ => mul_self_nonneg (f S)).1 h.symm S (mem_univ _)))
    have hm : 0 ≤ μ := nonneg_of_mul_nonneg_left m0 hf0
    rcases hm.eq_or_lt with h | h
    · rw [← h]; exact hK
    · have : μ * (μ * ip (AA Ω f) f ^ 2) ≤ K * (μ * ip (AA Ω f) f ^ 2) := by linarith
      exact le_of_mul_le_mul_right this (by positivity)
  have q := le_of_eigen W (RL Ω a ∘ₗ RL Ω b) ?_ inv eig f hf
  · have e : ∑ S, f S * (RL Ω a ∘ₗ RL Ω b) f S = ip (RR Ω b f) (RR Ω b f) := by
      rw [← DD_eq_left f (sup_RR Ω b f), DD_eq_right _ (hs f hf)]; rfl
    rw [e] at q
    rw [DD_eq_left f hg]
    refine (ip_cs _ _).trans ?_
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right q (ip_self_nonneg g)
  · intro u hu v hv
    have h1 := DD_eq_left (RR Ω b u) (hs v hv)
    have h2 := DD_eq_left (RR Ω b v) (hs u hu)
    rw [DD_symm, DD_eq_left v (sup_RR Ω b u)] at h1
    rw [DD_symm, DD_eq_left u (sup_RR Ω b v), ip_comm, h1, ip_comm _ u] at h2
    exact h2

/-! ### Two steps -/

/-- Functions on the `a`-sets of `Ω` of total 0. -/
def W1 (Ω : Finset ι) (a : ℕ) : Submodule ℝ (Finset ι → ℝ) where
  carrier := {f | Sup Ω a f ∧ ∑ S, f S = 0}
  zero_mem' := ⟨fun _ _ => rfl, by simp⟩
  add_mem' := fun {f g} hf hg => ⟨fun S h => by simp [hf.1 S h, hg.1 S h], by simp [sum_add_distrib, hf.2, hg.2]⟩
  smul_mem' c f hf := ⟨fun S h => by simp [hf.1 S h], by simp [← mul_sum, hf.2]⟩

/-- Functions on the `a`-sets of `Ω` of total 0, also over the sets through any point. -/
def W2 (Ω : Finset ι) (a : ℕ) : Submodule ℝ (Finset ι → ℝ) where
  carrier := {f | Sup Ω a f ∧ ∑ S, f S = 0 ∧ ∀ i ∈ Ω, ∑ S, (if i ∈ S then f S else 0) = 0}
  zero_mem' := ⟨fun _ _ => rfl, by simp, by simp⟩
  add_mem' := fun {f g} hf hg => ⟨fun S h => by simp [hf.1 S h, hg.1 S h], by simp [sum_add_distrib, hf.2.1, hg.2.1], fun i hi => by
    have h : ∑ S, (if i ∈ S then f S else 0) + ∑ S, (if i ∈ S then g S else 0) = 0 := by rw [hf.2.2 i hi, hg.2.2 i hi, add_zero]
    rw [← sum_add_distrib] at h
    exact (sum_congr rfl fun S _ => by split_ifs <;> simp).trans h⟩
  smul_mem' c f hf := ⟨fun S h => by simp [hf.1 S h], by simp [← mul_sum, hf.2.1], fun i hi => by
    have h : c * ∑ S, (if i ∈ S then f S else 0) = 0 := by rw [hf.2.2 i hi, mul_zero]
    rw [mul_sum] at h
    exact (sum_congr rfl fun S _ => by split_ifs <;> simp).trans h⟩

lemma RR_W1 {Ω : Finset ι} {a b : ℕ} {f : Finset ι → ℝ} (h : f ∈ W1 Ω a) : RR Ω b f ∈ W1 Ω b :=
  ⟨sup_RR Ω b f, by rw [sum_RR h.1, h.2, mul_zero]⟩

lemma RR_W2 {Ω : Finset ι} {a b : ℕ} {f : Finset ι → ℝ} (h : f ∈ W2 Ω a) : RR Ω b f ∈ W2 Ω b :=
  ⟨sup_RR Ω b f, by rw [sum_RR h.1, h.2.1, mul_zero], fun i hi => by rw [sum_RR_mem h.1 hi, h.2.1, h.2.2 i hi, sub_zero, mul_zero]⟩

lemma card_two {Ω : Finset ι} {j l : ι} (hj : j ∈ Ω) (hl : l ∈ Ω) (h : j ≠ l) : #(Ω \ {j, l}) = #Ω - 2 := by
  rw [card_sdiff_of_subset (by simp [insert_subset_iff, hj, hl]), card_pair h]

lemma bound_one {Ω : Finset ι} {a b : ℕ} {f g : Finset ι → ℝ} (hf : f ∈ W1 Ω (a + 1)) (hg : Sup Ω (b + 1) g) :
    DD f g ^ 2 ≤ (((#Ω - 2 - a).choose b * (#Ω - 2 - b).choose a : ℕ) : ℝ) * (ip f f * ip g g) :=
  step_bound (Nat.cast_nonneg _) (W1 Ω (a + 1)) (fun _ h => h.1) (fun _ h => h.2) (fun _ h => RR_W1 (RR_W1 h))
    (fun j hj l hl hjl f hf g hg => by
      rw [← card_two hj hl hjl]; exact bound_zero (sup_dd j l hf.1) (sup_dd j l hg)) hf hg

lemma sum_dd {j l : ι} (hjl : j ≠ l) (f : Finset ι → ℝ) :
    ∑ S, dd j l f S = ∑ S, (if j ∈ S then f S else 0) - ∑ S, (if l ∈ S then f S else 0) := by
  rw [← sum_sub_distrib]
  refine Eq.trans (sum_congr rfl fun S _ => ?_)
    (sum_split hjl (fun S => (if j ∈ S then f S else 0) - if l ∈ S then f S else 0) fun S h => by simp [h]).symm
  unfold dd
  by_cases h : j ∉ S ∧ l ∉ S
  · simp [h, hjl, hjl.symm]; ring
  · simp [h]

lemma bound_two {Ω : Finset ι} {a b : ℕ} {f g : Finset ι → ℝ} (hf : f ∈ W2 Ω (a + 2)) (hg : Sup Ω (b + 2) g) :
    DD f g ^ 2 ≤ (((#Ω - 2 - 2 - a).choose b * (#Ω - 2 - 2 - b).choose a : ℕ) : ℝ) * (ip f f * ip g g) :=
  step_bound (Nat.cast_nonneg _) (W2 Ω (a + 2)) (fun _ h => h.1) (fun _ h => h.2.1) (fun _ h => RR_W2 (RR_W2 h))
    (fun j hj l hl hjl f hf g hg => by
      rw [← card_two hj hl hjl]
      exact bound_one ⟨sup_dd j l hf.1, by rw [sum_dd hjl, hf.2.2 j hj, hf.2.2 l hl, sub_zero]⟩ (sup_dd j l hg)) hf hg

lemma W2_one {Ω : Finset ι} {f : Finset ι → ℝ} (hf : f ∈ W2 Ω 1) (S : Finset ι) : f S = 0 := by
  by_cases hS : S ∈ powersetCard 1 Ω
  · obtain ⟨h1, h2⟩ := mem_powersetCard.1 hS
    obtain ⟨i, rfl⟩ := card_eq_one.1 h2
    rw [← hf.2.2 i (by simpa using h1), sum_eq_single {i}]
    · simp
    · intro T _ hT
      split_ifs with h
      · refine hf.1 T fun hT' => hT ?_
        obtain ⟨x, rfl⟩ := card_eq_one.1 (mem_powersetCard.1 hT').2
        rw [mem_singleton.1 h]
      · rfl
    · simp
  · exact hf.1 S hS

lemma DD_zero {Ω : Finset ι} {a b : ℕ} {f g : Finset ι → ℝ} (hf : f ∈ W2 Ω a) (hg : Sup Ω b g) (h : a = 1 ∨ b = 1) :
    DD f g = 0 := by
  rcases h with rfl | rfl
  · simp [DD, W2_one hf]
  · rw [DD_eq_left f hg]; simp [ip, W2_one (RR_W2 (b := 1) hf)]

/-- The bound in the form of the statement. -/
lemma bound_final {Ω : Finset ι} {a b : ℕ} {f g : Finset ι → ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b ≤ #Ω) (hf : f ∈ W2 Ω a)
    (hg : Sup Ω b g) : DD f g ^ 2 * ((((#Ω : ℝ) - a) * (#Ω - a - 1)) * ((#Ω - b) * (#Ω - b - 1))) ≤
      ((a * (a - 1) * (b * (b - 1)) : ℝ) * ((#Ω - a).choose b * (#Ω - b).choose a)) * (ip f f * ip g g) := by
  have h11 : ∀ a : ℕ, 1 ≤ a → a = 1 ∨ ∃ c, a = c + 2 := fun a h => by
    rcases Nat.lt_or_ge a 2 with h | h
    · left; omega
    · right; exact ⟨a - 2, by omega⟩
  rcases h11 a ha with rfl | ⟨a, rfl⟩
  · rw [DD_zero hf hg (.inl rfl)]; simp
  rcases h11 b hb with rfl | ⟨b, rfl⟩
  · rw [DD_zero hf hg (.inr rfl)]; simp
  have key := bound_two hf hg
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hab
  rw [hm] at key ⊢
  rw [show a + 2 + (b + 2) + m - 2 - 2 - a = b + m by omega, show a + 2 + (b + 2) + m - 2 - 2 - b = a + m by omega] at key
  rw [show a + 2 + (b + 2) + m - (a + 2) = b + m + 1 + 1 by omega, show a + 2 + (b + 2) + m - (b + 2) = a + m + 1 + 1 by omega]
  have ch : ∀ n k : ℕ, ((n + 1 + 1).choose (k + 2) : ℝ) * ((k + 2) * (k + 1)) = (n + 2) * (n + 1) * n.choose k := fun n k => by
    have h1 := Nat.add_one_mul_choose_eq (n + 1) (k + 1)
    have h2 := Nat.add_one_mul_choose_eq n k
    have h1' : ((n + 1 + 1 : ℕ) : ℝ) * ((n + 1).choose (k + 1) : ℕ) = ((n + 1 + 1).choose (k + 1 + 1) : ℕ) * (k + 1 + 1 : ℕ) := by exact_mod_cast h1
    have h2' : ((n + 1 : ℕ) : ℝ) * (n.choose k : ℕ) = ((n + 1).choose (k + 1) : ℕ) * (k + 1 : ℕ) := by exact_mod_cast h2
    push_cast at h1' h2'
    calc _ = (((n + 1 + 1).choose (k + 1 + 1) : ℕ) * ((k : ℝ) + 1 + 1)) * (k + 1) := by ring
      _ = ((n : ℝ) + 2) * (((n + 1).choose (k + 1) : ℕ) * ((k : ℝ) + 1)) := by rw [← h1']; ring
      _ = _ := by rw [← h2']; ring
  have c1 := ch (b + m) b
  have c2 := ch (a + m) a
  have pos : (0 : ℝ) ≤ ((b + m + 2) * (b + m + 1)) * ((a + m + 2) * (a + m + 1)) := by positivity
  push_cast at key c1 c2 ⊢
  calc _ = DD f g ^ 2 * (((b + m + 2) * (b + m + 1)) * ((a + m + 2) * (a + m + 1)) : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right key pos
    _ = (((b + m + 2) * (b + m + 1) * (b + m).choose b) * ((a + m + 2) * (a + m + 1) * (a + m).choose a) : ℝ) * (ip f f * ip g g) := by ring
    _ = _ := by rw [← c1, ← c2]; ring

end

end KSums.Layer

namespace KSums

open Finset Real Layer

theorem part13 : Part13 := by
  classical
  intro ι _ _ a b f g ha hb hab h0 h1
  set N := Fintype.card ι with hN
  -- cut to the layers
  let F : Finset ι → ℝ := fun S => if S ∈ powersetCard a univ then f S else 0
  let G : Finset ι → ℝ := fun S => if S ∈ powersetCard b univ then g S else 0
  have ca : (0 : ℝ) < N.choose a := by exact_mod_cast Nat.choose_pos (by omega)
  have cb : (0 : ℝ) < N.choose b := by exact_mod_cast Nat.choose_pos (by omega)
  have cab : (0 : ℝ) < (N - a).choose b := by exact_mod_cast Nat.choose_pos (by omega)
  have cba : (0 : ℝ) < (N - b).choose a := by exact_mod_cast Nat.choose_pos (by omega)
  have cut : ∀ (a : ℕ) (u : Finset ι → ℝ), ∑ S, (if S ∈ powersetCard a univ then u S else 0) = ∑ S ∈ powersetCard a univ, u S :=
    fun a u => by rw [← sum_filter]; exact sum_congr (by ext; simp) fun _ _ => rfl
  have hF : F ∈ W2 univ a := by
    refine ⟨fun S h => ite_eq_right h, ?_, fun i _ => ?_⟩
    · exact (cut a f).trans ((div_eq_zero_iff.1 h0).resolve_right ca.ne')
    · refine Eq.trans ?_ ((cut a fun S => if i ∈ S then f S else 0).trans ((div_eq_zero_iff.1 (h1 i)).resolve_right ca.ne'))
      exact sum_congr rfl fun S _ => by simp only [F]; split_ifs <;> rfl
  have hG : Sup univ b G := fun S h => ite_eq_right h
  have e1 : pairMean a b f g = DD F G / (N.choose a * (N - a).choose b) := by
    unfold pairMean DD
    congr 1
    rw [← cut a]
    refine sum_congr rfl fun S _ => ?_
    split_ifs with h
    · rw [← cut b]
      refine sum_congr rfl fun T _ => ?_
      by_cases h' : T ∈ powersetCard b univ <;> simp only [F, G, h, h', ite_true, ite_false, mul_zero, ite_self]
    · symm; exact sum_eq_zero fun T _ => by simp only [F, h, ite_false, zero_mul, ite_self]
  have e2 : layerMean a (fun S => f S ^ 2) = ip F F / N.choose a := by
    unfold layerMean ip; rw [← cut a]; congr 1
    exact sum_congr rfl fun S _ => by simp only [F]; split_ifs <;> ring
  have e3 : layerMean b (fun S => g S ^ 2) = ip G G / N.choose b := by
    unfold layerMean ip; rw [← cut b]; congr 1
    exact sum_congr rfl fun S _ => by simp only [G]; split_ifs <;> ring
  have key := bound_final ha hb (by simpa using hab) hF hG
  rw [card_univ, ← hN] at key
  have sym : (N.choose a : ℝ) * (N - a).choose b = N.choose b * (N - b).choose a := by
    have h1 := Nat.choose_mul (n := N) (k := a + b) (s := a)
    have h2 := Nat.choose_mul (n := N) (k := a + b) (s := b)
    rw [Nat.add_sub_cancel_left] at h1
    rw [Nat.add_sub_cancel] at h2
    have h3 : (a + b).choose a = (a + b).choose b := Nat.choose_symm_add
    rw [h3, h2 (by omega)] at h1
    exact_mod_cast (h1 (by omega)).symm
  rw [e1, e2, e3, sing2, ← sqrt_mul' _ (mul_nonneg (div_nonneg (ip_self_nonneg F) ca.le) (div_nonneg (ip_self_nonneg G) cb.le))]
  refine abs_le_sqrt ?_
  have ab : (a : ℝ) + b ≤ N := by exact_mod_cast hab
  have a1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have b1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  by_cases h : a = 1 ∨ b = 1
  · rw [DD_zero hF hG h]
    rcases h with rfl | rfl <;> simp
  · push Not at h
    have a2 : (2 : ℝ) ≤ a := by exact_mod_cast (by omega : 2 ≤ a)
    have b2 : (2 : ℝ) ≤ b := by exact_mod_cast (by omega : 2 ≤ b)
    have hE : (0 : ℝ) < ((N : ℝ) - a) * (N - a - 1) * ((N - b) * (N - b - 1)) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))
    rw [div_pow, div_mul_div_comm, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_right key (mul_pos ca cb).le
    calc _ = DD F G ^ 2 * (((N : ℝ) - a) * (N - a - 1) * ((N - b) * (N - b - 1))) * (N.choose a * N.choose b) := by ring
      _ ≤ _ := this
      _ = (a * (a - 1) * (b * (b - 1)) : ℝ) * (ip F F * ip G G) * ((N.choose a * (N - a).choose b) * (N.choose b * (N - b).choose a)) := by ring
      _ = _ := by rw [← sym]; ring

end KSums
