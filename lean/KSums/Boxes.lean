import KSums.SineBig
import KSums.Triple
import KSums.StarAbove
import KSums.SearchSound

/-!
# From the kernel runs of one box to `Box.Ok`

`Runs` collects the checks of a table; `Runs.tab` says what they give. The search enters only through `SC.Cl` of the two first nodes.
-/

namespace KSums

open Real

lemma nth_big' {l : List ℕ} : ∀ {k : ℕ}, l.length ≤ k → nth l k = 0 := by
  induction l with
  | nil => intro k _; rfl
  | cons a l ih =>
    intro k h
    cases k with
    | zero => simp at h
    | succ k => exact ih (by simpa using h)

/-- All checks of one table: `K` rows, `N` base rows. -/
structure Runs (T : TabData) (d : BD) (br : List BRow) (N : ℕ) : Prop where
  half : Nat.ble (2 * T.p₂) SS = true
  bd : d.check T.g T.p₁ T.p₂ = true
  sine : d.table
  small : T.small = true
  rows : ∀ k < T.K, ∃ a n, a ≤ k ∧ k < a + n ∧ T.rows a n = true
  len : Nat.ble T.W.length (T.K + 1) = true
  cant : cantRow T.g T.p₂ (nth T.b 0) = true
  base : ∀ j < N, ∃ a n, a ≤ j ∧ j < a + n ∧ d.rows T.g T.p₂ br T.b a n = true
  fits : d.fits T.g br T.K N T.h T.bi = true
  pos : Nat.blt 0 (nthB (d.f * T.g.G) br 0).m = true

/-- The entries of a table are lower bounds, for every bias of the box. -/
theorem Runs.tab {T : TabData} {d : BD} {br : List BRow} {N : ℕ} (h : Runs T d br N) {p : ℝ} (h1 : (T.p₁ : ℝ) ≤ p * (SS : ℕ)) (h2 : p * (SS : ℕ) ≤ T.p₂)
    (p4 : 1 / 4 ≤ p) (p2 : p ≤ 1 / 2) (j n : ℕ) : nth T.W j = 0 ∨ TabVal p T.g n (1 + (nth T.h j / (SS : ℕ)) ^ 2) (nth T.W j) := by
  have half := Nat.le_of_ble_eq_true h.half
  have S0 : (0 : ℝ) < (SS : ℕ) := by norm_num [SS]
  have bias : Bias T.p₁ T.p₂ p (SS : ℕ) := ⟨S0, by unfold IsS; norm_num [SS], rfl, h1, h2, by omega⟩
  have hD : IsD ((DD : ℕ) : ℝ) := ⟨by norm_num [DD], rfl⟩
  have ok := BD.ok_of h.bd bias half hD (h.sine.err hD)
  have hv : 1 / 6 ≤ p * (1 - p) := by nlinarith
  have tab := TabData.sound ok (by linarith) p2 hv bias half h.small h.rows h.cant (Nat.le_of_ble_eq_true h.pos) h.base h.fits
  rcases Nat.lt_or_ge T.K j with k | k
  · exact Or.inl (nth_big' ((Nat.le_of_ble_eq_true h.len).trans k))
  · exact Or.inr (tab n j k)

/-- From the runs of one box to the statement about all lists. -/
theorem Runs.good {T : TabData} {d : BD} {br : List BRow} {N : ℕ} (h : Runs T d br N) {C : SC} {p t L : ℝ} {m j : ℕ} (hC : C = ⟨T.g, T.p₁, T.p₂, T.h, T.W, C.T, C.L₁, C.s₁⟩)
    (h1 : (T.p₁ : ℝ) ≤ p * (SS : ℕ)) (h2 : p * (SS : ℕ) ≤ T.p₂) (p4 : 1 / 4 ≤ p) (p2 : p ≤ 1 / 2)
    (ht : t * 65536 < C.T + 1) (hL : (C.L₁ : ℝ) / 65536 ≤ L) (top : C.top m j = true) (run : C.Cl (root true m) ∧ C.Cl (root false m)) {s₁ : ℝ} (hs : C.S1 p s₁) (l : List ℝ) :
    Good p t L s₁ l := by
  have half := Nat.le_of_ble_eq_true h.half
  have S0 : (0 : ℝ) < (SS : ℕ) := by norm_num [SS]
  have bias : Bias T.p₁ T.p₂ p (SS : ℕ) := ⟨S0, by unfold IsS; norm_num [SS], rfl, h1, h2, by omega⟩
  have small := h.small
  unfold TabData.small at small
  simp only [Bool.and_eq_true] at small
  obtain ⟨⟨⟨g1, g2⟩, -⟩, -⟩ := small
  have hk : C.Ok p (SS : ℕ) t L := by
    rw [hC]
    exact ⟨bias, by linarith, p2, Nat.le_of_ble_eq_true g1, Nat.le_of_ble_eq_true g2, fun j n => h.tab h1 h2 p4 p2 j n, ht, hL⟩
  exact SC.sound_of hk hs top run.1 run.2 l

/-- **A source box**: no zones, so every signed sum is nonnegative with probability at least `t`. -/
theorem Runs.source {T : TabData} {d : BD} {br : List BRow} {N : ℕ} (h : Runs T d br N) {C : SC} {p t : ℝ} {m j : ℕ} (hC : C = ⟨T.g, T.p₁, T.p₂, T.h, T.W, C.T, C.L₁, C.s₁⟩)
    (h1 : (T.p₁ : ℝ) ≤ p * (SS : ℕ)) (h2 : p * (SS : ℕ) ≤ T.p₂) (p4 : 1 / 4 ≤ p) (p2 : p ≤ 1 / 2)
    (ht : t * 65536 < C.T + 1) (tp : t ≤ p) (hL : C.L₁ = 0) (hs : C.s₁ = 0) (top : C.top m j = true) (run : C.Cl (root true m) ∧ C.Cl (root false m)) (l : List ℝ) :
    t ≤ pr p l 0 := by
  rcases h.good (L := 0) hC h1 h2 p4 p2 ht (by rw [hL]; norm_num) top run (s₁ := -1) (Or.inl hs) l with h | ⟨w, r, e, -, h⟩ | ⟨a, b, c, r, -, a0, b0, c0, h⟩
  · exact h.le
  · have := pr_one_ge (by linarith : 0 ≤ p) (by linarith) w r
    rw [pr_perm p e]
    nlinarith
  · have := sq2_nonneg r
    have : 0 < (a + b + c) ^ 2 := by have n : a + b + c < 0 := by linarith
                                     nlinarith [mul_pos_of_neg_of_neg n n]
    linarith

/-- **All of `Box.Ok`** from the runs, the source bound `half`, and inequalities between rational numbers. The two zones are hypotheses: `starOK_of` or `starOK_above`; `tripleOK_neg` or `tripleOK_of`. -/
theorem Runs.boxOkStar {T : TabData} {d : BD} {br : List BRow} {N : ℕ} (h : Runs T d br N) {C : SC} {m j : ℕ} (hC : C = ⟨T.g, T.p₁, T.p₂, T.h, T.W, C.T, C.L₁, C.s₁⟩)
    {X : Box} (κ : ℝ) (lo : 1 / 4 ≤ X.p₁) (hi : X.p₂ ≤ 1 / 3) (hh : 6 / 25 ≤ X.h) (s_le : X.s₁ ≤ 1 / 10)
    (h1 : (T.p₁ : ℝ) ≤ X.p₁ * (SS : ℕ)) (h2 : X.p₂ * (SS : ℕ) ≤ T.p₂)
    (half : ∀ b : ℝ, 0 ≤ b → X.p₁ ≤ b * (1 - X.p₁) → b * (1 - X.p₂) ≤ X.p₂ → ∀ l, X.h ≤ pr b l 0)
    (star : ∀ δ > 0, ∃ η > 0, ∀ p, X.p₁ ≤ p → p ≤ X.p₂ → StarOK p X.h X.L₁ δ η)
    (triple : ∀ δ > 0, ∃ η > 0, ∀ p, X.p₁ ≤ p → p ≤ X.p₂ → TripleOK p X.s₁ δ η)
    (κ0 : 0 < κ) (target : ∀ p, X.p₁ ≤ p → p ≤ X.p₂ → tgt p + κ ≤ X.t)
    (ht : X.t * 65536 < C.T + 1) (hL : (C.L₁ : ℝ) / 65536 ≤ X.L₁) (hs : C.s₁ = 0 ∨ (C.s₁ : ℝ) / 65536 ≤ X.s₁) (top : C.top m j = true) (run : C.Cl (root true m) ∧ C.Cl (root false m)) : X.Ok where
  lo := lo
  hi := hi
  h_ge := hh
  s_le := s_le
  half p p1 p2 l := by
    have q : 0 < 1 - p := by linarith
    refine half _ (div_nonneg (by linarith) q.le) ?_ ?_ l
    · rw [div_mul_eq_mul_div, le_div_iff₀ q]; nlinarith
    · rw [div_mul_eq_mul_div, div_le_iff₀ q]; nlinarith
  zones δ δ0 := by
    obtain ⟨η, η0, a⟩ := star δ δ0
    obtain ⟨θ, θ0, b⟩ := triple δ δ0
    refine ⟨min η θ, lt_min η0 θ0, fun p p1 p2 => ⟨?_, ?_⟩⟩
    · intro L U u1 u2 u3 u4 u5
      exact a p p1 p2 L U u1 u2 u3 u4 (u5.trans (by linarith [min_le_left η θ]))
    · intro s u V u1 u2 u3 u4 u5 u6 u7 u8
      exact b p p1 p2 s u V u1 u2 u3 u4 u5 u6 u7 (u8.trans (by linarith [min_le_right η θ]))
  target := ⟨κ, κ0, target⟩
  closed p p1 p2 l := h.good hC (h1.trans (by gcongr)) (le_trans (by gcongr) h2) (by linarith) (by linarith) ht hL top run (hs.imp_right fun h => ⟨h, p2.trans hi⟩) l

/-- **All of `Box.Ok`** from the runs, the source bound `half`, and inequalities between rational numbers. The star zone is that below the crossing. -/
theorem Runs.boxOk {T : TabData} {d : BD} {br : List BRow} {N : ℕ} (h : Runs T d br N) {C : SC} {m j : ℕ} (hC : C = ⟨T.g, T.p₁, T.p₂, T.h, T.W, C.T, C.L₁, C.s₁⟩)
    {X : Box} (B β κ : ℝ) (lo : 1 / 4 ≤ X.p₁) (hi : X.p₂ ≤ 1 / 3) (hh : X.h = 1 / 4) (s_le : X.s₁ ≤ 1 / 10)
    (h1 : (T.p₁ : ℝ) ≤ X.p₁ * (SS : ℕ)) (h2 : X.p₂ * (SS : ℕ) ≤ T.p₂)
    (half : ∀ b : ℝ, 1 / 3 ≤ b → b * (1 - X.p₂) ≤ X.p₂ → ∀ l, 1 / 4 ≤ pr b l 0)
    (hB : X.p₂ < B * (1 - X.p₂)) (B2 : B ≤ 1 / 2) (β0 : 0 ≤ β) (hβ : B ≤ β ^ 2) (L2 : X.L₁ ≤ 1 / 2)
    (e0 : B * (1 + B) / 2 * β < 1 / 4) (e1 : (1 + B * (1 - B) / 2) * (B * X.L₁) + B * (1 + B) / 2 * β * (1 - (1 + B) * X.L₁ / 2) < 1 / 4)
    (triple : ∀ δ > 0, ∃ η > 0, ∀ p, X.p₁ ≤ p → p ≤ X.p₂ → TripleOK p X.s₁ δ η)
    (κ0 : 0 < κ) (target : ∀ p, X.p₁ ≤ p → p ≤ X.p₂ → tgt p + κ ≤ X.t)
    (ht : X.t * 65536 < C.T + 1) (hL : (C.L₁ : ℝ) / 65536 ≤ X.L₁) (hs : C.s₁ = 0 ∨ (C.s₁ : ℝ) / 65536 ≤ X.s₁) (top : C.top m j = true) (run : C.Cl (root true m) ∧ C.Cl (root false m)) : X.Ok :=
  h.boxOkStar hC κ lo hi (by rw [hh]; norm_num) s_le h1 h2
    (fun b b0 b1 b2 l => by rw [hh]; exact half b (by nlinarith [mul_nonneg b0 (sub_nonneg.2 lo)]) b2 l) (fun δ δ0 => by
    rw [hh]
    obtain ⟨η, η0, a⟩ := starOK_of (h := 1 / 4) hi hB B2 β0 hβ L2 e0 e1 δ δ0
    exact ⟨η, η0, fun p p1 p2 => a p (lo.trans p1) p2⟩) triple κ0 target ht hL hs top run

/-- The target of a box below the crossing. -/
lemma target_lt {p₂ t κ : ℝ} (h : p₂ + κ ≤ t) (p : ℝ) (hp : p ≤ p₂) : tgt p + κ ≤ t := by
  have : tgt p ≤ p := min_le_left _ _
  linarith

/-- The target of a box around the crossing: at most `c` when `p ≤ c`, and at most `(1 - c) ^ 3` from there on. -/
lemma target_cross {c t κ : ℝ} (h1 : c + κ ≤ t) (h2 : (1 - c) ^ 3 + κ ≤ t) (p : ℝ) (hp : p ≤ 1) : tgt p + κ ≤ t := by
  rcases le_total p c with h | h
  · exact target_lt h1 p h
  · have a : tgt p ≤ (1 - p) ^ 3 := min_le_right _ _
    have : (1 - p) ^ 3 ≤ (1 - c) ^ 3 := by gcongr
    linarith

/-- The target of a box above the crossing. -/
lemma target_above {p₁ t κ : ℝ} (h1 : (1 - p₁) ^ 3 + κ ≤ t) (p : ℝ) (hp : p₁ ≤ p) (hp1 : p ≤ 1) : tgt p + κ ≤ t := by
  have a : tgt p ≤ (1 - p) ^ 3 := min_le_right _ _
  have : (1 - p) ^ 3 ≤ (1 - p₁) ^ 3 := by gcongr
  linarith

/-- The cover from a chain of boxes. -/
lemma cover_nil (a : ℝ) : ∃ bs : List Box, (∀ B ∈ bs, B.Ok) ∧ ∀ p : ℝ, a ≤ p → p < a → ∃ B ∈ bs, B.p₁ ≤ p ∧ p ≤ B.p₂ :=
  ⟨[], by simp, fun p h h' => absurd h' (not_lt.2 h)⟩

lemma cover_cons {b P : ℝ} (B : Box) (h : B.Ok) (hb : B.p₂ = b) (H : ∃ bs : List Box, (∀ B ∈ bs, B.Ok) ∧ ∀ p : ℝ, b ≤ p → p < P → ∃ B ∈ bs, B.p₁ ≤ p ∧ p ≤ B.p₂) :
    ∃ bs : List Box, (∀ B ∈ bs, B.Ok) ∧ ∀ p : ℝ, B.p₁ ≤ p → p < P → ∃ B ∈ bs, B.p₁ ≤ p ∧ p ≤ B.p₂ := by
  obtain ⟨bs, h1, h2⟩ := H
  refine ⟨B :: bs, by simpa using ⟨h, h1⟩, fun p a c => ?_⟩
  rcases le_total p b with d | d
  · exact ⟨B, by simp, a, by rw [hb]; exact d⟩
  · obtain ⟨B', m, e⟩ := h2 p d c
    exact ⟨B', by simp [m], e⟩

end KSums
