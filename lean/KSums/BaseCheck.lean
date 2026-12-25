import KSums.Cantelli
import KSums.Interval
import KSums.Sine

/-!
# The checker for base rows: `base_le_pr` in integers

A base row belongs to a first norm `r = f G / m` and a number `n` of terms, `4 n ∣ M`, where `M = f L G` is the length of the sine table and
`L` the period of the minorant. Then every angle is a multiple of `2 π / M`.
-/

namespace KSums

open Real Finset

noncomputable section

open Iv

/-- Common data of the base rows of one box. `T` is the sine table, `et` its error, `V` and `P` contain the variance and the bias. -/
structure BD where
  L : ℕ
  f : ℕ
  M : ℕ
  q : ℕ
  T : ℕ
  et : ℕ
  V : Iv
  P : Iv

/-- `sin (2 π j / M)`. -/
def sinI (d : BD) (j : ℕ) : Iv := frc (fld64 d.T (Nat.mod j d.M)) fun s => Iv.mk' ((s : ℤ) - DD - d.et) ((s : ℤ) - DD + d.et)
def cosI (d : BD) (j : ℕ) : Iv := sinI d (j + d.q)
def oneI : Iv := ⟨DD, DD⟩
def piI : Iv := ⟨3622009729038561421, 3622009729038561422⟩

/-- Coefficient `k` of the minorant, `g = M / (4 n)`. -/
def coefI (d : BD) (n g k : ℕ) : Iv :=
  bif Nat.beq (Nat.mod k 2) 0 then Iv.frac (2 * n - k) (2 * n * n)
  else ((Iv.frac (2 * n - k) (2 * n * n)).mul ((cosI d (k * g)).mul (sinI d (k * g)).inv)).add ((Iv.frac 2 (2 * n * (2 * n))).mul (sinI d g).inv)

/-- The positivity needed for the two reciprocals. -/
def coefPos (d : BD) (g k : ℕ) : Bool := decide (0 < (sinI d (k * g)).lo) && decide (0 < (sinI d g).lo)

/-- `exp (- v t ^ 2 / 2)` for `t = 2 π k / L`. -/
def tI (d : BD) (k : ℕ) : Iv := (Iv.frac (2 * k) d.L).mul piI
def gauI (d : BD) (k : ℕ) : Iv := (tI d k).bind fun t => ((d.V.mul (t.mul t)).mul (Iv.frac 1 2)).expN

/-- The variance times `(1 - cos s) r ^ 2`, `s = t / r`. -/
def decI (d : BD) (F m k : ℕ) : Iv := (d.V.mul (oneI.sub (cosI d (k * m)))).mul (Iv.frac (F * F) (m * m))

def ddI (d : BD) (s : Iv) : Iv := s.bind fun s => (oneI.sub d.P).bind fun Q => (d.P.mul d.P).bind fun P2 => (Q.mul Q).bind fun Q2 =>
  (s.mul s).bind fun s2 =>
  (((d.V.mul d.V).mul (s2.mul (Iv.frac 1 8))).add ((d.V.mul (Q.sub d.P)).mul (s.mul (Iv.frac 1 6)))).add
    ((d.V.mul ((P2.mul P2).add (Q2.mul Q2))).mul ((s2.mul s).mul (Iv.frac 1 120)))

/-- An upper bound for `errk`, over `2 ^ 60`. -/
def errU (d : BD) (F m k : ℕ) : ℤ := (tI d k).bind fun t => (decI d F m k).bind fun a =>
  min (((ddI d (t.mul (Iv.frac m F))).mul (t.mul t)).mul (a.mul (oneI.sub (Iv.frac (m * m) (F * F)))).expN).hi (a.expN.add (gauI d k)).hi

/-- What term `k` with integer coefficient `A` can lose, over `2 ^ 60`. -/
def termU (d : BD) (F m n g k A : ℕ) : ℤ := (coefI d n g k).bind fun C => (C.mul (gauI d k)).bind fun X => frcZ (errU d F m k) fun E =>
  max (X.hi - A) (A - X.lo) + (-(-(max (-C.lo) C.hi * E) / (DD : ℤ)))

/-- The sum of the losses, with the positivity checks. -/
def rowU (d : BD) (F m n g : ℕ) (As : List ℕ) : ℕ → ℤ → Option ℤ :=
  List.rec (motive := fun _ => ℕ → ℤ → Option ℤ) (fun _ acc => some acc)
    (fun A _ ih k acc => bif coefPos d g k then frcZ (acc + termU d F m n g k A) fun acc => ih (k + 1) acc else none) As

/-- `∑ A_k T(k u + shift)`, the main sum in column `u`. -/
def colU (d : BD) (As : List ℕ) (u : ℕ) : ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ acc => acc)
    (fun A _ ih k acc => frc (acc + Nat.mul A (fld64 d.T (Nat.mod (Nat.mul k u + bif Nat.beq (Nat.mod k 2) 0 then 3 * d.q else 0) d.M))) fun acc =>
      frc (k + 1) fun k => ih k acc) As

/-- Hoeffding's term in column `i`. -/
def tailU (g : Grid) (d : BD) (i : ℕ) : ℕ := frc (d.L * g.G + 2 * i - 2 * g.I₀) fun U => expUp (Nat.div (U * U * DD) (2 * (g.G * g.G)))

/-- One entry by the trigonometric bound; `K` is the constant part and `SA` the sum of the coefficients. -/
def trigOK (g : Grid) (d : BD) (As : List ℕ) (SA K i v : ℕ) : Bool :=
  Nat.ble (2 * g.I₀) (d.L * g.G + 2 * i) && Nat.ble ((v * 17592186044416 + tailU g d i + SA) * DD) (K * DD + colU d As (d.f * (i + d.M - g.I₀)) 1 0)

/-- The constant part of a row. -/
def constOK (d : BD) (F m n g : ℕ) (As : List ℕ) (SA K : ℕ) : Bool :=
  Nat.beq As.length (2 * n - 1) && Nat.beq As.sum SA && Nat.beq (4 * n * g) d.M && Nat.blt 0 n && Nat.ble (2 * n * m) d.M && Nat.blt 0 m && Nat.ble m F &&
  Option.rec false (fun E => decide ((K : ℤ) + E + (DD / (2 * n) + 1 : ℕ) + (SA * d.et / DD + 1 : ℕ) ≤ (DD / 2 : ℕ))) (rowU d F m n g As 1 0)

/-- A whole base row: each entry is at most that of an earlier base row `b'`, or at most the one before, or below one of the two bounds. -/
def baseOK (g : Grid) (d : BD) (p₂ : ℕ) (As : List ℕ) (SA K b b' : ℕ) : Bool :=
  allBelow (g.I₁ + 1) fun i => frc (fld b i) fun v =>
    Nat.ble v (fld b' i) || (Nat.blt 0 i && Nat.ble v (fld b (Nat.pred i))) || cantOK g p₂ i v || trigOK g d As SA K i v

/-! ### Meaning -/

/-- What is known about the common data. -/
structure BD.Ok (d : BD) (g : Grid) (D p : ℝ) : Prop where
  hD : IsD D
  G0 : 0 < g.G
  L0 : 0 < d.L
  f0 : 0 < d.f
  hM : d.M = d.f * d.L * g.G
  hq : 4 * d.q = d.M
  hI : g.I₀ ≤ d.M
  T : ∀ m, |sv d.T DD (m % d.M) - sin (2 * π * m / d.M)| * D ≤ d.et
  V : d.V.Mem D (p * (1 - p))
  P : d.P.Mem D p

variable {d : BD} {g : Grid} {D p : ℝ}

lemma Iv.Mem.congr {I : Iv} {x y : ℝ} (h : I.Mem D x) (e : x = y) : I.Mem D y := e ▸ h

lemma mem_one (hD : IsD D) : oneI.Mem D 1 := by
  have : ((oneI.lo : ℤ) : ℝ) = D := by rw [hD.eq]; rfl
  exact ⟨by rw [this, one_mul], by rw [show oneI.hi = oneI.lo from rfl, this, one_mul]⟩

lemma mem_pi (hD : IsD D) : piI.Mem D π := by
  have a := pi_gt_d20
  have b := pi_lt_d20
  constructor
  · rw [hD.eq]; norm_num [piI, DD]; linarith
  · rw [hD.eq]; norm_num [piI, DD]; linarith

lemma BD.Ok.sinI (h : d.Ok g D p) (j : ℕ) : (sinI d j).Mem D (sin (2 * π * j / d.M)) := by
  have t := h.T j
  have D0 := h.hD.pos
  have e := h.hD.eq
  have a := abs_le.1 (show |(sv d.T DD (j % d.M) - sin (2 * π * j / d.M)) * D| ≤ d.et by rwa [abs_mul, abs_of_pos D0])
  have s : sv d.T DD (j % d.M) * D = fld64 d.T (j % d.M) - D := by unfold sv; rw [← e]; field_simp
  rw [sub_mul, s] at a
  unfold KSums.sinI; simp only [frc_eq, mk'_eq]
  have e' : (((DD : ℕ) : ℤ) : ℝ) = D := by rw [Int.cast_natCast, e]
  constructor
  · simp only [Int.cast_sub, e', Int.cast_natCast]; change ((fld64 d.T (j % d.M) : ℕ) : ℝ) - D - d.et ≤ _; linarith [a.2]
  · simp only [Int.cast_sub, Int.cast_add, e', Int.cast_natCast]; change _ ≤ ((fld64 d.T (j % d.M) : ℕ) : ℝ) - D + d.et; linarith [a.1]

lemma BD.Ok.M0 (h : d.Ok g D p) : (0 : ℝ) < d.M := by
  have := h.G0; have := h.L0; have := h.f0
  rw [h.hM]; positivity

lemma BD.Ok.cosI (h : d.Ok g D p) (j : ℕ) : (cosI d j).Mem D (cos (2 * π * j / d.M)) := by
  have k := h.sinI (j + d.q)
  have M0 := h.M0
  have e : 2 * π * ((j + d.q : ℕ) : ℝ) / d.M = 2 * π * j / d.M + π / 2 := by
    have : (d.M : ℝ) = 4 * d.q := by exact_mod_cast h.hq.symm
    rw [this] at M0 ⊢
    have q0 : (d.q : ℝ) ≠ 0 := by rintro e; rw [e] at M0; simp at M0
    push_cast; field_simp; ring
  rwa [e, sin_add_pi_div_two] at k

lemma BD.Ok.coefI (h : d.Ok g D p) {n c k : ℕ} (n0 : 0 < n) (hc : 4 * n * c = d.M) (hk : k < 2 * n) (hp : coefPos d c k = true) :
    (coefI d n c k).Mem D (coef n k) := by
  have hD := h.hD
  have n1 : (0 : ℝ) < n := by exact_mod_cast n0
  have M0 := h.M0
  have eM : (d.M : ℝ) = 4 * n * c := by exact_mod_cast hc.symm
  have c0 : (0 : ℝ) < c := by rw [eM] at M0; exact (pos_iff_pos_of_mul_pos M0).1 (by positivity)
  have w := mem_frac hD (2 * n - k) (b := 2 * n * n) (by positivity)
  have ew : (((2 * n - k : ℕ) : ℝ) / ((2 * n * n : ℕ) : ℝ)) = 2 / (2 * n) * (1 - k / (2 * n)) := by
    rw [Nat.cast_sub hk.le]; push_cast; field_simp
  rw [ew] at w
  unfold KSums.coefI coef
  rw [bif_beq]
  by_cases e : Even k
  · have e0 : Nat.mod k 2 = 0 := Nat.even_iff.1 e
    rw [ite_eq_left e0, ite_eq_left e]; exact w
  · have e0 : ¬ Nat.mod k 2 = 0 := fun h => e (Nat.even_iff.2 h)
    rw [ite_eq_right e0, ite_eq_right e]
    unfold coefPos at hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    have s1 := (h.sinI (k * c)).inv hD hp.1
    have s2 := (h.sinI c).inv hD hp.2
    have c1 := h.cosI (k * c)
    have a1 : 2 * π * ((k * c : ℕ) : ℝ) / d.M = π * k / (2 * n) := by rw [eM]; push_cast; field_simp; ring
    have a2 : 2 * π * (c : ℝ) / d.M = π / (2 * n) := by rw [eM]; field_simp; ring
    rw [a1] at s1 c1; rw [a2] at s2
    have := (w.mul hD (c1.mul hD s1)).add ((mem_frac hD 2 (b := 2 * n * (2 * n)) (by positivity)).mul hD s2)
    refine this.congr ?_
    push_cast; rw [mul_one_div, mul_one_div, div_div]; ring_nf

lemma BD.Ok.tI (h : d.Ok g D p) (k : ℕ) : (tI d k).Mem D (freq d.L k) := by
  have := (mem_frac h.hD (2 * k) h.L0).mul h.hD (mem_pi h.hD)
  exact this.congr (by unfold freq; push_cast; ring)

lemma BD.Ok.gauI (h : d.Ok g D p) (h0 : 0 ≤ p) (h1 : p ≤ 1) (k : ℕ) : (gauI d k).Mem D (exp (-(p * (1 - p) * freq d.L k ^ 2 / 2))) := by
  have t := h.tI k
  have v0 : 0 ≤ p * (1 - p) := mul_nonneg h0 (by linarith)
  have a := ((h.V.mul h.hD (t.mul h.hD t)).mul h.hD (mem_frac h.hD 1 (b := 2) (by norm_num))).congr
    (y := p * (1 - p) * freq d.L k ^ 2 / 2) (by push_cast; ring)
  unfold KSums.gauI; rw [bind_eq]
  exact a.expN h.hD (by positivity)

/-- The first norm of a row. -/
def rr (F m : ℕ) : ℝ := F / m

lemma BD.Ok.decI (h : d.Ok g D p) {m k : ℕ} (m0 : 0 < m) (k0 : 0 < k) :
    (decI d (d.f * g.G) m k).Mem D (p * (1 - p) * kap (freq d.L k / rr (d.f * g.G) m) * freq d.L k ^ 2) := by
  have hD := h.hD
  have M0 := h.M0
  have m1 : (0 : ℝ) < m := by exact_mod_cast m0
  have k1 : (0 : ℝ) < k := by exact_mod_cast k0
  have f1 : (0 : ℝ) < d.f := by exact_mod_cast h.f0
  have g1 : (0 : ℝ) < g.G := by exact_mod_cast h.G0
  have L1 : (0 : ℝ) < d.L := by exact_mod_cast h.L0
  have c := h.cosI (k * m)
  have a : 2 * π * ((k * m : ℕ) : ℝ) / d.M = freq d.L k / rr (d.f * g.G) m := by
    rw [h.hM, freq, rr]; push_cast; field_simp
  rw [a] at c
  have := (h.V.mul hD ((mem_one hD).sub c)).mul hD (mem_frac hD (d.f * g.G * (d.f * g.G)) (b := m * m) (by positivity))
  refine this.congr ?_
  have t0 : 0 < freq d.L k := by unfold freq; positivity
  have r0 : 0 < rr (d.f * g.G) m := by unfold rr; push_cast; positivity
  have er : ((d.f * g.G * (d.f * g.G) : ℕ) : ℝ) / ((m * m : ℕ) : ℝ) = rr (d.f * g.G) m ^ 2 := by unfold rr; push_cast; field_simp
  rw [er, kap]; field_simp

lemma BD.Ok.ddI (h : d.Ok g D p) {s : Iv} {x : ℝ} (hs : s.Mem D x) : (ddI d s).Mem D (dd p x) := by
  have hD := h.hD
  have Q := (mem_one hD).sub h.P
  have P2 := h.P.mul hD h.P
  have Q2 := Q.mul hD Q
  have s2 := hs.mul hD hs
  have := (((h.V.mul hD h.V).mul hD (s2.mul hD (mem_frac hD 1 (b := 8) (by norm_num)))).add
    ((h.V.mul hD (Q.sub h.P)).mul hD (hs.mul hD (mem_frac hD 1 (b := 6) (by norm_num))))).add
    ((h.V.mul hD ((P2.mul hD P2).add (Q2.mul hD Q2))).mul hD ((s2.mul hD hs).mul hD (mem_frac hD 1 (b := 120) (by norm_num))))
  exact this.congr (by unfold dd; push_cast; ring)

end

end KSums
