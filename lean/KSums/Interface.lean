import KSums.Base
import KSums.Statement

/-!
# The parts of the proof as statements

Each `PartN` is a statement about explicit objects. `KSums/Assembly.lean` derives the theorems from the parts; the certificate
enters through `Cover`. `pr p l z` is the probability of `z + ∑ w (B_w - p) ≥ 0` for the list `l` (file `Tail`), `sq2` the sum of squares.
Everything is stated for biases in `[1/4, P)`: `P = 8/25` gives the threshold, `P = 1/3` the minimum on the full range.
-/

namespace KSums

open Finset Real

/-! ### Constants of the spectral inequality -/

/-- The transformed bias `p / (1 - p)`. -/
noncomputable def bb (p : ℝ) : ℝ := p / (1 - p)
/-- `C = 1 + b (1 - b) / 2`. -/
noncomputable def cC (p : ℝ) : ℝ := 1 + bb p * (1 - bb p) / 2
/-- `D = b (1 + b) / 2`. -/
noncomputable def cD (p : ℝ) : ℝ := bb p * (1 + bb p) / 2
/-- The target `min p (1 - p) ^ 3`. -/
noncomputable def tgt (p : ℝ) : ℝ := min p ((1 - p) ^ 3)

/-! ### Part 1: two disjoint copies -/

/-- The mean of `f (x + ∑ w (B_w - p)) (y + ∑ w (B'_w - p))`, where the pairs `(B_w, B'_w)` are independent and equal to `(1,0)`,
`(0,1)`, `(0,0)` with probabilities `p`, `p`, `1 - 2 p`. -/
noncomputable def ex2 (p : ℝ) (f : ℝ → ℝ → ℝ) : List ℝ → ℝ → ℝ → ℝ
  | [], x, y => f x y
  | w :: l, x, y => p * ex2 p f l (x + (1 - p) * w) (y - p * w) + p * ex2 p f l (x - p * w) (y + (1 - p) * w)
      + (1 - 2 * p) * ex2 p f l (x - p * w) (y - p * w)

open Classical in
/-- The indicator of a set of reals. -/
noncomputable def ind (A : Set ℝ) (x : ℝ) : ℝ := if x ∈ A then 1 else 0

/-- Part 1: the spectral inequality, for disjoint sets of values of the sum. -/
def Part1 : Prop :=
  ∀ (p : ℝ) (l : List ℝ) (A A' : Set ℝ), 0 < p → p ≤ 1 / 2 → Disjoint A A' →
    ex2 p (fun x y => ind A x * ind A' y) l 0 0 ≤ cC p * (ex p (ind A) l 0 * ex p (ind A') l 0) +
      cD p * √(ex p (ind A) l 0 * (1 - ex p (ind A) l 0) * (ex p (ind A') l 0 * (1 - ex p (ind A') l 0)))

/-! ### Parts 2 to 4: the two zones -/

/-- (2) fails for `L` in `[δ, L₁]`, with room `η`. -/
def StarOK (p h L₁ δ η : ℝ) : Prop :=
  ∀ L U : ℝ, δ ≤ L → L ≤ L₁ → 0 ≤ U → U ≤ 1 → (1 - p) * U ≤ tgt p - p + p * L + η →
    cC p * U + cD p * √((1 - L) * U * (1 - U) / L) < h

/-- (3) fails for `u ≥ δ`, with room `η`. -/
def TripleOK (p s₁ δ η : ℝ) : Prop :=
  ∀ s u V : ℝ, 0 < s → s ≤ s₁ → δ ≤ u → u ≤ 1 → u * ((1 - p) * s + p) ≤ (1 - p) * s → 0 ≤ V → V ≤ 1 →
    p * (1 - p) ^ 2 * V ≤ tgt p - (1 - p) ^ 3 + (1 - p) ^ 3 * u + η →
    cC p * V + cD p * √((1 - u) * V * (1 - V) / u) <
      (bb p * p + p - 1 / 3) ^ 2 / ((bb p * p + p - 1 / 3) ^ 2 + s * (bb p * (1 - bb p)))

/-- Part 2, the star zone: if some positive weight wins with conditional probability at least `1 - L₁`, then the total probability
is at least `tgt p + η`, or that conditional probability is above `1 - δ`. -/
def Part2 : Prop :=
  Part1 → ∀ p h L₁ δ η : ℝ, 1 / 4 ≤ p → p ≤ 1 / 3 → 0 < δ → 0 < η → (∀ l, h ≤ pr (bb p) l 0) → StarOK p h L₁ δ η →
    ∀ (w : ℝ) (r : List ℝ), 0 < w → 1 - L₁ ≤ pr p r ((1 - p) * w) → pr p (w :: r) 0 < tgt p + η →
      1 - δ < pr p r ((1 - p) * w)

/-- Part 3, the triple zone. -/
def Part3 : Prop :=
  Part1 → ∀ p s₁ δ η : ℝ, 1 / 4 ≤ p → p ≤ 1 / 3 → 0 < δ → 0 < η → TripleOK p s₁ δ η →
    ∀ (a b c : ℝ) (r : List ℝ), a < 0 → b < 0 → c < 0 → sq2 r ≤ s₁ * (a + b + c) ^ 2 →
      pr p (a :: b :: c :: r) 0 < tgt p + η → 1 - δ < pr p r (-(p * (a + b + c)))

/-- A closed form for `L₁`, linear in `L₁`, with room `κ`. -/
def StarLin (p h L₁ κ : ℝ) : Prop :=
  L₁ ≤ 1 / 2 ∧ cD p * √(bb p) + L₁ * (cC p * bb p - cD p * √(bb p) * (1 + bb p) / 2) + κ ≤ h ∧ cD p * √(bb p) + κ ≤ h

/-- A closed form for `s₁`, with room `κ`: far from the threshold the first line, near it the second. -/
def TripleLin (p s₁ κ : ℝ) : Prop :=
  (1 - p) * s₁ + p + κ ≤ (1 - p) ^ 3 ∨
  ∃ u₁, u₁ = (1 - p) * s₁ / ((1 - p) * s₁ + p) ∧ u₁ ≤ bb p / 2 ∧ 1 / 3 < bb p * p + p ∧
    cD p / √(bb p) + κ + max 0 (u₁ * (cC p / bb p - cD p * (1 + 1 / bb p) / (2 * √(bb p)))) ≤
      (bb p * p + p - 1 / 3) ^ 2 / ((bb p * p + p - 1 / 3) ^ 2 + s₁ * (bb p * (1 - bb p)))

/-- Part 4: the closed forms give the conditions of the zones, with a room that is uniform on an interval of biases. -/
def Part4 : Prop :=
  ∀ p₁ p₂ κ δ : ℝ, 1 / 4 ≤ p₁ → p₂ ≤ 1 / 3 → 0 < κ → 0 < δ → ∃ η > 0, ∀ p, p₁ ≤ p → p ≤ p₂ →
    (∀ h L₁, StarLin p h L₁ κ → StarOK p h L₁ δ η) ∧ ∀ s₁, 0 ≤ s₁ → TripleLin p s₁ κ → TripleOK p s₁ δ η

/-! ### Parts 5 and 6: lower bounds for a tail in terms of offset and largest weight -/

/-- `W z r` is a lower bound for the probability of `z + ∑ w (B_w - p) ≥ 0`, for all lists with sum of squares 1 and all sizes at
most `1 / r` (no condition for `r = 0`). -/
def IsLower (p : ℝ) (W : ℝ → ℝ → ℝ) : Prop :=
  ∀ z r l, 0 ≤ r → sq2 l = 1 → (∀ w ∈ l, |w| * r ≤ 1) → W z r ≤ pr p l z

/-- The right side of the recursion (4): a weight of size `1 / ρ` and sign `s` is revealed. -/
noncomputable def step (p : ℝ) (W : ℝ → ℝ → ℝ) (z ρ s : ℝ) : ℝ :=
  if ρ = 1 then (1 - p) * ind (Set.Ici 0) (z - p * s) + p * ind (Set.Ici 0) (z + (1 - p) * s)
  else (1 - p) * W ((z * ρ - p * s) / √(ρ ^ 2 - 1)) √(ρ ^ 2 - 1)
    + p * W ((z * ρ + (1 - p) * s) / √(ρ ^ 2 - 1)) √(ρ ^ 2 - 1)

/-- Part 5, the one-pass table lemma: numbers that are nowhere above both a valid bound and the recursion applied to themselves are
valid. -/
def Part5 : Prop :=
  ∀ (p : ℝ) (B W : ℝ → ℝ → ℝ), 0 ≤ p → p ≤ 1 → IsLower p B →
    (∀ z r, 0 ≤ r → W z r ≤ B z r ∨ ∀ ρ s : ℝ, 1 ≤ ρ → r ≤ ρ → s = 1 ∨ s = -1 → W z r ≤ step p W z ρ s) → IsLower p W

/-- The main sum of `base` at variance `v`. -/
noncomputable def mainSum (v Λ : ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  ∑ k ∈ Ico 1 (2 * n), coef n k * (wave k (freq Λ k * z) * exp (-(v * freq Λ k ^ 2 / 2)))

/-- `errk` with every quantity at its worse end of `[p₁, p₂]`. -/
noncomputable def errI (p₁ p₂ r t : ℝ) : ℝ :=
  let v₁ := p₁ * (1 - p₁); let v₂ := p₂ * (1 - p₂); let s := t / r
  min ((v₂ ^ 2 * s ^ 2 / 8 + v₂ * (1 - 2 * p₁) * s / 6 + v₂ * (p₁ ^ 4 + (1 - p₁) ^ 4) * s ^ 3 / 120) * t ^ 2 *
      exp (-(v₁ * kap s * t ^ 2 * (1 - 1 / r ^ 2))))
    (exp (-(v₁ * kap s * t ^ 2)) + exp (-(v₁ * t ^ 2 / 2)))

/-- Part 6: the base bound for an interval of biases, and the two elementary bounds used for positive offsets. -/
structure Part6 : Prop where
  /-- `base` for all biases in `[p₁, p₂]` at once. -/
  interval : ∀ (p₁ p₂ p r Λ z : ℝ) (n : ℕ) (l : List ℝ), 0 < p₁ → p₁ ≤ p → p ≤ p₂ → p₂ ≤ 1 / 2 → 1 / 6 ≤ p₁ * (1 - p₁) →
    1 ≤ r → 0 < n → 0 < Λ → 2 * n ≤ Λ * r → -(Λ / 2) ≤ z → sq2 l = 1 → (∀ w ∈ l, |w| * r ≤ 1) →
    1 / 2 - 1 / (2 * n) + min (mainSum (p₁ * (1 - p₁)) Λ n z) (mainSum (p₂ * (1 - p₂)) Λ n z)
      - ∑ k ∈ Ico 1 (2 * n), |coef n k| * ((p₂ * (1 - p₂) - p₁ * (1 - p₁)) ^ 2 * freq Λ k ^ 4 / 32 *
          exp (-(p₁ * (1 - p₁) * freq Λ k ^ 2 / 2)) + errI p₁ p₂ r (freq Λ k))
      - exp (-(2 * (Λ / 2 + z) ^ 2)) ≤ pr p l z
  /-- Cantelli. -/
  cantelli : ∀ (p z : ℝ) (l : List ℝ), 0 ≤ p → p ≤ 1 → 0 < z → z ^ 2 / (z ^ 2 + p * (1 - p) * sq2 l) ≤ pr p l z
  /-- Bennett, for every exponent `θ`. -/
  bennett : ∀ (p z r θ : ℝ) (l : List ℝ), 0 < p → p ≤ 1 / 2 → 0 < r → 0 ≤ θ → sq2 l = 1 → (∀ w ∈ l, |w| * r ≤ 1) →
    1 - exp (-(θ * z) + p * (1 - p) * (exp (θ * ((1 - p) / r)) - 1 - θ * ((1 - p) / r)) / ((1 - p) / r) ^ 2) ≤ pr p l z

/-! ### Parts 7 and 8: the rules of the search -/

/-- What the search proves about one list: the probability is above `t`, or the list is in a zone. -/
def Good (p t L₁ s₁ : ℝ) (l : List ℝ) : Prop :=
  t < pr p l 0 ∨ (∃ w r, l.Perm (w :: r) ∧ 0 < w ∧ 1 - L₁ ≤ pr p r ((1 - p) * w)) ∨
  ∃ a b c r, l.Perm (a :: b :: c :: r) ∧ a < 0 ∧ b < 0 ∧ c < 0 ∧ sq2 r ≤ s₁ * (a + b + c) ^ 2

/-- The parameters of one box of biases. -/
structure Box where
  p₁ : ℝ
  p₂ : ℝ
  t : ℝ
  h : ℝ
  L₁ : ℝ
  s₁ : ℝ

/-- A node of the search: the `k` largest weights lie in intervals, the remaining list has sum of squares in `[T₁, T₂]` and sizes at
most `c`. -/
structure Node (k : ℕ) where
  lo : Fin k → ℝ
  hi : Fin k → ℝ
  T₁ : ℝ
  T₂ : ℝ
  c : ℝ

/-- The lists of a node. Sizes decrease, and no remaining weight is larger than a revealed one. -/
structure Node.Mem {k : ℕ} (N : Node k) (a : Fin k → ℝ) (r : List ℝ) : Prop where
  lo : ∀ i, N.lo i ≤ a i
  hi : ∀ i, a i ≤ N.hi i
  T₁ : N.T₁ ≤ sq2 r
  T₂ : sq2 r ≤ N.T₂
  cap : ∀ w ∈ r, |w| ≤ N.c
  anti : ∀ i j, i ≤ j → |a j| ≤ |a i|
  rest : ∀ i, ∀ w ∈ r, |w| ≤ |a i|

/-- Every list of the node is good, for every bias of the box. -/
def Node.Holds {k : ℕ} (B : Box) (N : Node k) : Prop :=
  ∀ p, B.p₁ ≤ p → p ≤ B.p₂ → ∀ a r, N.Mem a r → Good p B.t B.L₁ B.s₁ (List.ofFn a ++ r)

/-- The mean of `v` over the outcomes `m` of `k` bits. -/
noncomputable def avg (p : ℝ) {k : ℕ} (v : Finset (Fin k) → ℝ) : ℝ := ∑ m, p ^ #m * (1 - p) ^ (k - #m) * v m

/-- The mean over the outcomes with bit `i` equal to 1. -/
noncomputable def avgOn (p : ℝ) {k : ℕ} (i : Fin k) (v : Finset (Fin k) → ℝ) : ℝ :=
  ∑ m with i ∈ m, p ^ (#m - 1) * (1 - p) ^ (k - #m) * v m

/-- The offset left by the outcome `m` of the head `a`. -/
noncomputable def off (p : ℝ) {k : ℕ} (a : Fin k → ℝ) (m : Finset (Fin k)) : ℝ := ∑ i ∈ m, a i - p * ∑ i, a i

/-- Part 7: the rules of the search. Halving a box and dropping empty boxes need no rule: they are the definition of `Holds`. -/
structure Part7 : Prop where
  /-- The root: the largest weight is `±1`; lists with sum of squares above `Tm` for the rest are closed by one entry of the table. -/
  root : ∀ (B : Box) (W : ℝ → ℝ → ℝ) (Tm : ℝ), 0 ≤ B.p₁ → B.p₂ ≤ 1 → B.t < 1 → 0 ≤ Tm →
    (∀ p, B.p₁ ≤ p → p ≤ B.p₂ → IsLower p W) → B.t < W 0 √(1 + Tm) →
    (∀ s : ℝ, s = 1 ∨ s = -1 → Node.Holds B ⟨fun _ : Fin 1 => s, fun _ => s, 0, Tm, 1⟩) →
    ∀ p, B.p₁ ≤ p → p ≤ B.p₂ → ∀ l, Good p B.t B.L₁ B.s₁ l
  /-- The next weight has size in `[c', c]`, with either sign, or all remaining weights are at most `c'`. -/
  reveal : ∀ (B : Box) (k : ℕ) (N : Node k) (c' : ℝ), 0 ≤ c' →
    Node.Holds B ⟨Fin.snoc N.lo c', Fin.snoc N.hi N.c, N.T₁ - N.c ^ 2, N.T₂ - c' ^ 2, N.c⟩ →
    Node.Holds B ⟨Fin.snoc N.lo (-N.c), Fin.snoc N.hi (-c'), N.T₁ - N.c ^ 2, N.T₂ - c' ^ 2, N.c⟩ →
    Node.Holds B { N with c := c' } → N.Holds B
  /-- A table entry bounds one outcome. -/
  lookup : ∀ (p : ℝ) (W : ℝ → ℝ → ℝ) (T₁ T₂ c z ρ x : ℝ) (r : List ℝ), 0 ≤ p → p ≤ 1 → IsLower p W → W z ρ ≤ 1 → 0 ≤ T₁ →
    0 ≤ ρ → T₁ ≤ sq2 r → sq2 r ≤ T₂ → (∀ w ∈ r, |w| ≤ c) → c * ρ ≤ √T₁ → (0 ≤ x → z * √T₂ ≤ x) →
    (x < 0 → z * √T₁ ≤ x) → W z ρ ≤ pr p r x
  /-- A leaf closed by its mean, by the star zone of a revealed weight, or by the triple zone. -/
  leaf : ∀ (B : Box) (k : ℕ) (N : Node k), 0 ≤ B.p₁ → B.p₂ ≤ 1 →
    (∀ p, B.p₁ ≤ p → p ≤ B.p₂ → ∀ a r, N.Mem a r →
      (∃ v, (∀ m, v m ≤ pr p r (off p a m)) ∧ (B.t < avg p v ∨ ∃ i, 0 < a i ∧ 1 - B.L₁ ≤ avgOn p i v)) ∨
      ∃ J : Finset (Fin k), #J = 3 ∧ (∀ i ∈ J, a i < 0) ∧ ∑ i ∈ Jᶜ, a i ^ 2 + sq2 r ≤ B.s₁ * (∑ i ∈ J, a i) ^ 2) →
    N.Holds B

/-- A homogeneous problem: `k` bits are revealed. The outcomes in `act` have offset `g m · y - p (σ · y)` with `d` free real
variables `y`; the others succeed with probability at least `v₀ m`. The star zone may be used for the bits in `E`. -/
structure Tie (k d : ℕ) where
  act : Finset (Finset (Fin k))
  g : Finset (Fin k) → Fin d → ℝ
  σ : Fin d → ℝ
  v₀ : Finset (Fin k) → ℝ
  E : Finset (Fin k)

/-- The value of an outcome. -/
noncomputable def Tie.val {k d : ℕ} (K : Tie k d) (p : ℝ) (y : Fin d → ℝ) (r : List ℝ) (m : Finset (Fin k)) : ℝ :=
  if m ∈ K.act then pr p r (∑ j, K.g m j * y j - p * ∑ j, K.σ j * y j) else K.v₀ m

/-- The claim of a homogeneous problem at one point. -/
def Tie.Goal {k d : ℕ} (K : Tie k d) (B : Box) (p : ℝ) (y : Fin d → ℝ) (r : List ℝ) : Prop :=
  B.t < avg p (K.val p y r) ∨ ∃ i ∈ K.E, 1 - B.L₁ ≤ avgOn p i (K.val p y r)

/-- The claim on a box of `y`, of the sum of squares and of the sizes. -/
def Tie.HoldsOn {k d : ℕ} (K : Tie k d) (B : Box) (N : Node d) : Prop :=
  ∀ p, B.p₁ ≤ p → p ≤ B.p₂ → ∀ y r, (∀ j, N.lo j ≤ y j ∧ y j ≤ N.hi j) → N.T₁ ≤ sq2 r → sq2 r ≤ N.T₂ →
    (∀ w ∈ r, |w| ≤ N.c) → K.Goal B p y r

/-- The problem after one more weight, of sign `s` and size `y (last)`. -/
noncomputable def Tie.reveal {k d : ℕ} (K : Tie k d) (s : ℝ) : Tie (k + 1) (d + 1) where
  act := univ.filter fun m => (univ.filter fun i : Fin k => i.castSucc ∈ m) ∈ K.act
  g m := Fin.snoc (α := fun _ => ℝ) (K.g (univ.filter fun i : Fin k => i.castSucc ∈ m)) (if Fin.last k ∈ m then s else 0)
  σ := Fin.snoc (α := fun _ => ℝ) K.σ s
  v₀ m := K.v₀ (univ.filter fun i : Fin k => i.castSucc ∈ m)
  E := K.E.map Fin.castSuccEmb

/-- Part 8: the tie procedure. -/
structure Part8 : Prop where
  /-- From a node to a homogeneous problem that keeps only linear relations between the offsets. -/
  enter : ∀ (B : Box) (k d : ℕ) (N : Node k) (K : Tie k d), 0 ≤ B.p₁ → B.p₂ ≤ 1 → (∀ i ∈ K.E, 0 < N.lo i) →
    (∀ p, B.p₁ ≤ p → p ≤ B.p₂ → ∀ y r, K.Goal B p y r) →
    (∀ p, B.p₁ ≤ p → p ≤ B.p₂ → ∀ a r, N.Mem a r →
      ∃ y : Fin d → ℝ, (∀ m ∈ K.act, ∑ j, K.g m j * y j - p * ∑ j, K.σ j * y j ≤ off p a m) ∧ ∀ m ∉ K.act, K.v₀ m ≤ pr p r (off p a m)) →
    N.Holds B
  /-- By scaling, two compact families of boxes and the origin suffice. -/
  scale : ∀ (B : Box) (k d : ℕ) (K : Tie k d) (Y : ℝ), 0 < Y → (∀ p, B.p₁ ≤ p → p ≤ B.p₂ → K.Goal B p 0 []) →
    K.HoldsOn B ⟨fun _ => -Y, fun _ => Y, 1, 1, 1⟩ →
    (∀ (j : Fin d) (s : ℝ), s = 1 ∨ s = -1 → K.HoldsOn B ⟨Function.update (fun _ => -1) j s, Function.update (fun _ => 1) j s,
      0, 1 / Y ^ 2, 1 / Y⟩) →
    ∀ p, B.p₁ ≤ p → p ≤ B.p₂ → ∀ y r, K.Goal B p y r
  /-- A further weight. -/
  reveal : ∀ (B : Box) (k d : ℕ) (K : Tie k d) (N : Node d) (c' : ℝ), 0 ≤ c' →
    (∀ s : ℝ, s = 1 ∨ s = -1 →
      (K.reveal s).HoldsOn B ⟨Fin.snoc N.lo c', Fin.snoc N.hi N.c, N.T₁ - N.c ^ 2, N.T₂ - c' ^ 2, N.c⟩) →
    K.HoldsOn B { N with c := c' } → K.HoldsOn B N
  /-- A tie inside a tie: some active outcomes are replaced by bounds, the others keep linear relations. -/
  nest : ∀ (B : Box) (k d d' : ℕ) (K : Tie k d) (K' : Tie k d') (N : Node d), 0 ≤ B.p₁ → B.p₂ ≤ 1 → K'.E ⊆ K.E →
    (∀ p, B.p₁ ≤ p → p ≤ B.p₂ → ∀ y r, K'.Goal B p y r) →
    (∀ p, B.p₁ ≤ p → p ≤ B.p₂ → ∀ y r, (∀ j, N.lo j ≤ y j ∧ y j ≤ N.hi j) → N.T₁ ≤ sq2 r → sq2 r ≤ N.T₂ →
      (∀ w ∈ r, |w| ≤ N.c) → ∃ y', ∀ m, K'.val p y' r m ≤ K.val p y r m) →
    K.HoldsOn B N

/-! ### Part 9: the certificate -/

/-- What the computation must give for one box. -/
structure Box.Ok (B : Box) : Prop where
  lo : 1 / 4 ≤ B.p₁
  hi : B.p₂ ≤ 1 / 3
  h_ge : 6 / 25 ≤ B.h
  s_le : B.s₁ ≤ 1 / 10
  /-- The bound for signed sums at the transformed biases. -/
  half : ∀ p, B.p₁ ≤ p → p ≤ B.p₂ → ∀ l, B.h ≤ pr (bb p) l 0
  zones : ∀ δ > 0, ∃ η > 0, ∀ p, B.p₁ ≤ p → p ≤ B.p₂ → StarOK p B.h B.L₁ δ η ∧ TripleOK p B.s₁ δ η
  target : ∃ κ > 0, ∀ p, B.p₁ ≤ p → p ≤ B.p₂ → tgt p + κ ≤ B.t
  closed : ∀ p, B.p₁ ≤ p → p ≤ B.p₂ → ∀ l, Good p B.t B.L₁ B.s₁ l

/-- Finitely many boxes cover `[1/4, P)`. -/
def Cover (P : ℝ) : Prop :=
  ∃ bs : List Box, (∀ B ∈ bs, B.Ok) ∧ ∀ p : ℝ, 1 / 4 ≤ p → p < P → ∃ B ∈ bs, B.p₁ ≤ p ∧ p ≤ B.p₂

/-- Part 9: the certificate, with its executable checker inside. All theory it may use is in Parts 4 to 8. -/
def Part9 (P : ℝ) : Prop := Part4 → Part5 → Part6 → Part7 → Part8 → Cover P

/-! ### Part 10: lists and indices -/

/-- Part 10: the probabilities of lists as probabilities of sets of indices. -/
structure Part10 : Prop where
  total : ∀ (p : ℝ) (n : ℕ) (y : Fin n → ℝ), prodP p (Half p y) = pr p (List.ofFn y) 0
  one : ∀ (p : ℝ) (n : ℕ) (y : Fin n → ℝ) (w : ℝ) (r : List ℝ), (List.ofFn y).Perm (w :: r) →
    ∃ i, y i = w ∧ prodP p (fun B => ¬Half p y B ∧ i ∈ B) = p * (1 - pr p r ((1 - p) * w))
  three : ∀ (p : ℝ) (n : ℕ) (y : Fin n → ℝ) (a b c : ℝ) (r : List ℝ), (List.ofFn y).Perm (a :: b :: c :: r) →
    ∃ J : Finset (Fin n), #J = 3 ∧ ∑ i ∈ J, y i = a + b + c ∧ ∑ i ∈ Jᶜ, y i ^ 2 = sq2 r ∧
      prodP p (fun B => ¬Half p y B ∧ Disjoint J B) = (1 - p) ^ 3 * (1 - pr p r (-(p * (a + b + c))))
  star : ∀ (p : ℝ) (n : ℕ) (i : Fin n), prodP p (fun B => i ∈ B) = p
  avoid : ∀ (p : ℝ) (n : ℕ) (J : Finset (Fin n)), #J = 3 → prodP p (fun B => Disjoint J B) = (1 - p) ^ 3
  /-- The mean of any function of an offset sum, over sets and over lists. -/
  mean : ∀ (p : ℝ) (n : ℕ) (y : Fin n → ℝ) (f : ℝ → ℝ) (z : ℝ),
    ∑ B : Finset (Fin n), p ^ #B * (1 - p) ^ (n - #B) * f (z + (∑ i ∈ B, y i - p * ∑ i, y i)) = ex p f (List.ofFn y) z

/-! ### Parts 11 and 12: from uniform `k`-sets to independent trials -/

/-- Part 11, small balls: if the squares cut at `λ` add up to many times `λ ^ 2`, every ball of radius `λ` has small probability. -/
def Part11 : Prop :=
  ∀ ε > 0, ∃ M > 0, ∀ (p lam z : ℝ) (l : List ℝ), 1 / 4 ≤ p → p ≤ 1 / 2 → 0 < lam →
    M * lam ^ 2 ≤ (l.map fun w => min (w ^ 2) (lam ^ 2)).sum → ex p (ind (Set.Icc (-lam) lam)) l z ≤ ε

open Classical in
/-- The fraction of the `k`-sets with property `A`. -/
noncomputable def dens {n : ℕ} (k : ℕ) (A : Finset (Fin n) → Prop) : ℝ := #((powersetCard k univ).filter A) / (n.choose k : ℝ)

/-- Uniform comparison of `k`-sets with independent trials of probability `k / n`, for one shift `b` of the numbers, also jointly
with the pattern on at most three given indices. -/
def Transfer : Prop :=
  ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ n : ℕ, 2 * k ≤ n → n ≤ 4 * k → ∀ x : Fin n → ℝ, ∑ i, x i = 0 → ∃ b : ℝ,
    ∀ D e : Finset (Fin n), #D ≤ 3 → e ⊆ D →
      |dens k (fun S => 0 ≤ ∑ i ∈ S, x i ∧ S ∩ D = e) - prodP (k / n : ℝ) (fun B => Half (k / n) (fun i => x i - b) B ∧ B ∩ D = e)| ≤ ε ∧
      |dens k (fun S => ¬0 ≤ ∑ i ∈ S, x i ∧ S ∩ D = e) - prodP (k / n : ℝ) (fun B => ¬Half (k / n) (fun i => x i - b) B ∧ B ∩ D = e)| ≤ ε

/-- Part 12: the comparison, by coupling. -/
def Part12 : Prop := Part10 → Part11 → Transfer

/-! ### Parts 13 to 15: disjoint pairs of sets -/

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The mean of `f S * g T` over disjoint pairs of sizes `a`, `b`. -/
noncomputable def pairMean (a b : ℕ) (f g : Finset ι → ℝ) : ℝ :=
  (∑ S ∈ powersetCard a univ, ∑ T ∈ powersetCard b univ, if Disjoint S T then f S * g T else 0) /
    ((Fintype.card ι).choose a * (Fintype.card ι - a).choose b)

/-- The mean of `f` over the sets of size `a`. -/
noncomputable def layerMean (a : ℕ) (f : Finset ι → ℝ) : ℝ := (∑ S ∈ powersetCard a univ, f S) / (Fintype.card ι).choose a
end

/-- The second singular value of the disjointness operator. -/
noncomputable def sing2 (N a b : ℕ) : ℝ :=
  √((a * (a - 1) * (b * (b - 1)) : ℝ) / (((N : ℝ) - a) * (N - a - 1) * ((N - b) * (N - b - 1))))

/-- Part 13: disjoint pairs, for functions without parts of degree 0 and 1. -/
def Part13 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (a b : ℕ) (f g : Finset ι → ℝ), 1 ≤ a → 1 ≤ b → a + b ≤ Fintype.card ι →
    layerMean a f = 0 → (∀ i, layerMean a (fun S => if i ∈ S then f S else 0) = 0) →
    |pairMean a b f g| ≤ sing2 (Fintype.card ι) a b * √(layerMean a (fun S => f S ^ 2) * layerMean b (fun T => g T ^ 2))

/-- Part 14: fourth moments of linear functions on a layer. -/
def Part14 : Prop :=
  ∃ C > 0, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (a : ℕ) (y : ι → ℝ), Fintype.card ι ≤ 5 * a → 5 * a ≤ 4 * Fintype.card ι →
    ∑ i, y i = 0 → layerMean a (fun S => (∑ i ∈ S, y i) ^ 4) ≤ C * layerMean a (fun S => (∑ i ∈ S, y i) ^ 2) ^ 2

/-- Disjoint pairs from two families of small density. -/
def SmallSets : Prop :=
  ∃ C > 0, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (a b : ℕ) (U V : Finset (Finset ι)) (u v : ℝ), 1 ≤ a → 1 ≤ b →
    a + b ≤ Fintype.card ι → Fintype.card ι ≤ 5 * a → Fintype.card ι ≤ 5 * b →
    u = layerMean a (fun S => if S ∈ U then 1 else 0) → v = layerMean b (fun T => if T ∈ V then 1 else 0) →
    pairMean a b (fun S => if S ∈ U then 1 else 0) (fun T => if T ∈ V then 1 else 0) ≤
      u * v + C * (u * v) ^ (3 / 4 : ℝ) + sing2 (Fintype.card ι) a b * √(u * v)

/-- Part 15: a set has a small linear part. -/
def Part15 : Prop := Part13 → Part14 → SmallSets

/-! ### Parts 16 and 17: exactness near a star and near a triple -/

/-- A uniform sample from a population of nonnegative total has nonnegative sum with probability at least `1/5`. -/
def HalfSlice (P : ℝ) : Prop :=
  ∃ K : ℕ, ∀ k ≥ K, ∀ m : ℕ, 1 / 4 ≤ (k / (m + k : ℕ) : ℝ) → (k / (m + k : ℕ) : ℝ) < P → ∀ x : Fin m → ℝ, 0 ≤ ∑ i, x i →
    1 / 5 ≤ dens k (fun S => 0 ≤ ∑ i ∈ S, x i)

/-- Near a star the family is a full star. -/
def StarStable (P : ℝ) : Prop :=
  ∃ η > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ n : ℕ, n < 4 * k → (k : ℝ) < P * n → ∀ (x : Fin n → ℝ) (i : Fin n), 0 ≤ ∑ j, x j →
    #(wins k x) ≤ (n - 1).choose (k - 1) → dens k (fun S => ¬0 ≤ ∑ j ∈ S, x j ∧ i ∈ S) ≤ η → star k i ⊆ wins k x

/-- Part 16. -/
def Part16 : Prop := SmallSets → ∀ P : ℝ, P ≤ 1 / 3 → HalfSlice P → StarStable P

/-- Part 17: near a triple the family is that of all sets avoiding it. -/
def Part17 : Prop :=
  SmallSets → ∃ η > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ n : ℕ, 3 * k < n → 31 * n ≤ 100 * k → ∀ (x : Fin n → ℝ) (b : ℝ) (J : Finset (Fin n)),
    ∑ i, x i = 0 → #J = 3 → ∑ i ∈ J, (x i - b) < 0 → 10 * ∑ i ∈ Jᶜ, (x i - b) ^ 2 ≤ (∑ i ∈ J, (x i - b)) ^ 2 →
    #(wins k x) ≤ (n - 3).choose k → dens k (fun S => ¬0 ≤ ∑ i ∈ S, x i ∧ Disjoint J S) ≤ η → avoid k J ⊆ wins k x

/-! ### Part 18: counting -/

/-- Part 18: the two examples, binomial identities, and the cubic. -/
structure Part18 : Prop where
  exStar : ∀ k n : ℕ, 1 ≤ k → k < n → ∃ x : Fin n → ℝ, 0 ≤ ∑ i, x i ∧ #(wins k x) = (n - 1).choose (k - 1)
  exTriple : ∀ k n : ℕ, 1 ≤ k → 3 * k < n → ∃ x : Fin n → ℝ, 0 ≤ ∑ i, x i ∧ #(wins k x) = (n - 3).choose k
  cardStar : ∀ (k n : ℕ) (i : Fin n), 1 ≤ k → #(star k i) = (n - 1).choose (k - 1)
  cardAvoid : ∀ (k n : ℕ) (J : Finset (Fin n)), #J = 3 → #(avoid k J) = (n - 3).choose k
  starFrac : ∀ k n : ℕ, 1 ≤ k → k ≤ n → ((n - 1).choose (k - 1) : ℝ) = k / n * n.choose k
  tripleFrac : ∀ k n : ℕ, 3 * k < n → 1 ≤ k → ((n - 3).choose k : ℝ) ≤ (1 - k / n) ^ 3 * n.choose k
  crossed_iff : ∀ k n : ℕ, 1 ≤ k → 3 * k < n → (Crossed n k ↔ (n - 1).choose (k - 1) ≤ (n - 3).choose k)
  crossed_cubic : ∀ k n : ℕ, 1 ≤ k → 3 * k < n → Crossed n k → (k / n : ℝ) ≤ (1 - k / n) ^ 3
  tail : (∀ k n : ℕ, 3 * k < n → Crossed n k → Crossed (n + 1) k) ∧
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧ (∀ x : ℝ, 0 < x → x < 1 → (x = (1 - x) ^ 3 ↔ x = p)) ∧
      Filter.Tendsto (fun k : ℕ => ((sInf {n : ℕ | 3 * k < n ∧ Crossed n k} : ℕ) : ℝ) / k) Filter.atTop (nhds (1 / p))

end KSums
