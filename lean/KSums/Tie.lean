import KSums.Search

/-!
# Ties: homogeneous problems, their checker, and the main search with ties

At an exact tie, as for the weights `1, -1` with a small rest, the offsets of some outcomes are small against everything else, and only their ratio to the
rest matters. Such an outcome gets its offset as a linear form `∑ (g - p σ) y` in a few real variables `y`; the others keep a number. The problem asks for the
bound for **all** `y` and **all** rests. It does not change when `y` and the rest are scaled together, so two compact cases remain.
-/

namespace KSums

noncomputable section

/-- The size of a coefficient: `0, p, 1 - p, 1, 1 + p`. -/
inductive Kd where
  | z | p | q | o | op

/-- A coefficient with its sign. -/
structure Co where
  s : Bool
  k : Kd

/-- The outcomes of the head as a binary tree, bit 0 to the left: a known value, or a linear form in the variables. -/
inductive Bs where
  | val (v : ℕ)
  | act (f : List Co)
  | nd (l r : Bs)

/-- A problem with `d` variables. `pos` marks the bits whose star test may be used; `u` says how the variables come from the signed weights of the head,
largest first. -/
structure Prob where
  d : ℕ
  b : Bs
  pos : List Bool
  u : List (List ℤ)

def Kd.n (p q : ℕ) (k : Kd) : ℕ := Kd.rec (motive := fun _ => ℕ) 0 p q SS (Nat.add SS p) k

/-- The value of a form at the worst corner, at both ends of the bias, handed on. The variables are moved up by 8. -/
def dotV (p₁ p₂ q₁ q₂ : ℕ) (k : ℕ → ℕ → ℕ → ℕ → ℕ) (f : List Co) : List WI → ℕ → ℕ → ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => List WI → ℕ → ℕ → ℕ → ℕ → ℕ) (fun _ P M P' M' => k P M P' M')
    (fun c _ ih ys P M P' M' => List.rec (motive := fun _ => ℕ) 0 (fun y ys _ =>
      frc (c.k.n p₁ q₁) fun a => frc (c.k.n p₂ q₂) fun a' => Bool.rec (motive := fun _ => ℕ)
        (frc (Nat.add P (Nat.mul a (8 * SS))) fun P => frc (Nat.add M (Nat.mul a y.hi)) fun M =>
          frc (Nat.add P' (Nat.mul a' (8 * SS))) fun P' => frc (Nat.add M' (Nat.mul a' y.hi)) fun M' => ih ys P M P' M')
        (frc (Nat.add P (Nat.mul a y.lo)) fun P => frc (Nat.add M (Nat.mul a (8 * SS))) fun M =>
          frc (Nat.add P' (Nat.mul a' y.lo)) fun P' => frc (Nat.add M' (Nat.mul a' (8 * SS))) fun M' => ih ys P M P' M') c.s) ys) f

/-- The mean over the outcomes (`i = 0`), or over those with bit `i - 1` equal to 1. `m` mixes two values, `X` gives the value of a form. -/
def Bs.V (m : ℕ → ℕ → ℕ) (X : List Co → ℕ) (b : Bs) : ℕ → ℕ :=
  Bs.rec (motive := fun _ => ℕ → ℕ) (fun v _ => v) (fun f _ => X f)
    (fun _ _ l r i => Nat.rec (motive := fun _ => ℕ) (m (l 0) (r 0)) (fun i _ => Nat.rec (motive := fun _ => ℕ) (r 0) (fun i _ => m (l (i + 1)) (r (i + 1))) i) i) b

/-- Entry `i` of a list of Booleans. -/
def posAt (l : List Bool) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun b _ ih i => Nat.rec (motive := fun _ => Bool) b (fun i _ => ih i) i) l

/-! ### Entering a problem -/

/-- `g u + v` for lists that may end early. -/
def axpy (g : ℤ) : List ℤ → List ℤ → List ℤ
  | [], v => v
  | a :: u, [] => g * a :: axpy g u []
  | a :: u, b :: v => (g * a + b) :: axpy g u v

def zeros : List ℤ → Bool
  | [] => true
  | b :: v => decide (b = 0) && zeros v

/-- Equal up to zeros at the end. -/
def eqP : List ℤ → List ℤ → Bool
  | [], v => zeros v
  | a :: u, [] => decide (a = 0) && eqP u []
  | a :: u, b :: v => decide (a = b) && eqP u v

def Kd.g : Kd → ℤ | .z => 0 | .p => 0 | .q => 1 | .o => 1 | .op => 1
def Kd.sg : Kd → ℤ | .z => 0 | .p => -1 | .q => 1 | .o => 0 | .op => -1
/-- A coefficient is `g - p σ`. -/
def Co.g (c : Co) : ℤ := bif c.s then c.k.g else -c.k.g
def Co.sg (c : Co) : ℤ := bif c.s then c.k.sg else -c.k.sg

/-- `∑ e(c) u` over the coefficients of a form. -/
def comb (e : Co → ℤ) : List Co → List (List ℤ) → List ℤ
  | c :: f, u :: us => axpy (e c) u (comb e f us)
  | _, _ => []

/-- The outcomes of the head against the problem: a number has to be below the value of the outcome, and a form has to be its offset, identically in the
weights. The offset so far is `x - p s` as a form in the weights passed. -/
def ent (L : ℕ → ℕ → ℕ) (p₁ p₂ q₁ q₂ : ℕ) (u : List (List ℤ)) (b : Bs) : List WI → List ℤ → List ℤ → ℕ → ℕ → ℕ → ℕ → Bool :=
  Bs.rec (motive := fun _ => List WI → List ℤ → List ℤ → ℕ → ℕ → ℕ → ℕ → Bool)
    (fun v ws _ _ P M P' M' => List.rec (motive := fun _ => Bool) (Nat.ble v (ev L p₁ p₂ q₁ q₂ [] P M P' M')) (fun _ _ _ => false) ws)
    (fun f ws x s _ _ _ _ => List.rec (motive := fun _ => Bool) (Nat.beq f.length u.length && eqP (comb Co.g f u) x && eqP (comb Co.sg f u) s) (fun _ _ _ => false) ws)
    (fun _ _ l r ws x s P M P' M' => List.rec (motive := fun _ => Bool) false (fun w ws _ => Bool.rec (motive := fun _ => Bool)
      ((frc (Nat.add P (Nat.mul p₁ w.lo)) fun P => frc (Nat.add P' (Nat.mul p₂ w.lo)) fun P' => l ws (0 :: x) (1 :: s) P M P' M') &&
        frc (Nat.add M (Nat.mul q₁ w.hi)) fun M => frc (Nat.add M' (Nat.mul q₂ w.hi)) fun M' => r ws (1 :: x) (1 :: s) P M P' M')
      ((frc (Nat.add M (Nat.mul p₁ w.hi)) fun M => frc (Nat.add M' (Nat.mul p₂ w.hi)) fun M' => l ws (0 :: x) (1 :: s) P M P' M') &&
        frc (Nat.add P (Nat.mul q₁ w.lo)) fun P => frc (Nat.add P' (Nat.mul q₂ w.lo)) fun P' => r ws (1 :: x) (1 :: s) P M P' M') w.s) ws) b

/-- Every mark of the first list is one of the second. -/
def posLe : List Bool → List Bool → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: l, b :: m => (!a || b) && posLe l m

/-- The outcomes of a problem `b` and of the weights `ws` revealed in it against an inner problem `b'`: numbers may only fall, and below a form of `b` the
inner problem goes on with `ws`. The marked bits (`pos`) lie above. `d` gives the values of a form. -/
def entK (e : Bs → List ℤ → List ℤ → ℕ → ℕ → ℕ → ℕ → Bool) (d : List Co → (ℕ → ℕ → ℕ → ℕ → Bool) → Bool) (b : Bs) : Bs → List Bool → Bool :=
  Bs.rec (motive := fun _ => Bs → List Bool → Bool)
    (fun v b' pos => pos.isEmpty && Bs.rec (motive := fun _ => Bool) (fun v' => Nat.ble v' v) (fun _ => false) (fun _ _ _ _ => false) b')
    (fun f b' pos => pos.isEmpty && d f (e b' (f.map Co.g) (f.map Co.sg)))
    (fun _ _ l r b' pos => Bs.rec (motive := fun _ => Bool) (fun _ => false) (fun _ => false) (fun l' r' _ _ => l l' pos.tail && r r' pos.tail) b') b

/-- As `dotV`, for a Boolean. -/
def dotB (p₁ p₂ q₁ q₂ : ℕ) (k : ℕ → ℕ → ℕ → ℕ → Bool) (f : List Co) : List WI → ℕ → ℕ → ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => List WI → ℕ → ℕ → ℕ → ℕ → Bool) (fun ys P M P' M' => List.rec (motive := fun _ => Bool) (k P M P' M') (fun _ _ _ => false) ys)
    (fun c _ ih ys P M P' M' => List.rec (motive := fun _ => Bool) false (fun y ys _ =>
      frc (c.k.n p₁ q₁) fun a => frc (c.k.n p₂ q₂) fun a' => Bool.rec (motive := fun _ => Bool)
        (frc (Nat.add P (Nat.mul a (8 * SS))) fun P => frc (Nat.add M (Nat.mul a y.hi)) fun M =>
          frc (Nat.add P' (Nat.mul a' (8 * SS))) fun P' => frc (Nat.add M' (Nat.mul a' y.hi)) fun M' => ih ys P M P' M')
        (frc (Nat.add P (Nat.mul a y.lo)) fun P => frc (Nat.add M (Nat.mul a (8 * SS))) fun M =>
          frc (Nat.add P' (Nat.mul a' y.lo)) fun P' => frc (Nat.add M' (Nat.mul a' (8 * SS))) fun M' => ih ys P M P' M') c.s) ys) f

/-- The two ways to win: the mean (`i = 0`) or the star test of bit `i - 1`. -/
def Prob.win (K : Prob) (T L₁ : ℕ) (m : ℕ → ℕ → ℕ) (X : List Co → ℕ) (i : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) (Nat.blt T (K.b.V m X 0)) (fun i _ => posAt K.pos i && Nat.ble 65536 (Nat.add (K.b.V m X (i + 1)) L₁)) i

/-- A leaf of a tie problem: 0 enters the inner problem `i` of the list `Ks`, `k + 1` wins in the way `k`. -/
def Prob.leaf (K : Prob) (C : SC) (Ks : List Prob) (q₁ q₂ : ℕ) : LeafF := fun k i j r₂ r₁ ys ws T₁ T₂ c =>
  parOK (nth C.h j) T₁ T₂ c r₂ r₁ && frc (nth C.W j) fun w =>
    Nat.rec (motive := fun _ => Bool)
      (pick Ks i fun K' => Nat.beq K'.u.length K'.d && posLe K'.pos K.pos &&
        entK (fun b' x s => ent (look C.g w r₂ r₁) C.p₁ C.p₂ q₁ q₂ K'.u b' ws x s) (fun f k => dotB C.p₁ C.p₂ q₁ q₂ k f ys 0 0 0 0) K.b K'.b K.pos)
      (fun k _ => K.win C.T C.L₁ (mixi C.p₁ C.p₂ q₁ q₂) (fun f => dotV C.p₁ C.p₂ q₁ q₂ (ev (look C.g w r₂ r₁) C.p₁ C.p₂ q₁ q₂ ws) f ys 0 0 0 0) k) k

/-- All variables between `-8` and `8`. -/
def cube (d : ℕ) : List WI := Nat.rec (motive := fun _ => List WI) [] (fun _ l => ⟨true, 0, 16 * SS⟩ :: l) d

/-- Variable `b` is `1` or `-1`, the others lie between. -/
def face (s : Bool) (d : ℕ) : ℕ → List WI :=
  Nat.rec (motive := fun _ => ℕ → List WI) (fun _ => [])
    (fun d ih b => Nat.rec (motive := fun _ => List WI) (cond s ⟨true, 9 * SS, 9 * SS⟩ ⟨true, 7 * SS, 7 * SS⟩ ::
      Nat.rec (motive := fun _ => List WI) [] (fun _ l => ⟨true, 7 * SS, 9 * SS⟩ :: l) d) (fun b _ => ⟨true, 7 * SS, 9 * SS⟩ :: ih b) b) d

/-- Continue with the constants of `C` evaluated. -/
def SC.eval (C : SC) (k : SC → ℕ → ℕ → Bool) : Bool :=
  frc C.g.G fun G => frc C.g.I₀ fun I₀ => frc C.g.I₁ fun I₁ => frc C.p₁ fun p₁ => frc C.p₂ fun p₂ => frc C.T fun T => frc C.L₁ fun L₁ => frc C.s₁ fun s₁ =>
    frc (Nat.sub SS p₁) fun q₁ => frc (Nat.sub SS p₂) fun q₂ => k ⟨⟨G, I₀, I₁⟩, p₁, p₂, C.h, C.W, T, L₁, s₁⟩ q₁ q₂

/-- The whole problem, given the inner problems `Ks`: the case `y = 0`, won in the way `z`; the rest of norm 1 and `y` in the cube; and `y` on a face, the rest of norm at most `1/8`. -/
def Prob.run (K : Prob) (C : SC) (Ks : List Prob) (z : ℕ) (a : Tr) (fs : List (Tr × Tr)) : Bool := C.eval fun C q₁ q₂ =>
  frc (fld (nth C.W 0) C.g.I₀) fun w => K.win C.T C.L₁ (mixi C.p₁ C.p₂ q₁ q₂) (fun _ => w) z &&
    a.ok (K.leaf C Ks q₁ q₂) (cube K.d) [] SS SS SS && allBelow K.d fun b => pick fs b fun f =>
      f.1.ok (K.leaf C Ks q₁ q₂) (face false K.d b) [] 0 (Nat.div SS 64) (Nat.div SS 8) &&
      f.2.ok (K.leaf C Ks q₁ q₂) (face true K.d b) [] 0 (Nat.div SS 64) (Nat.div SS 8)

/-- The marked weights are positive. -/
def posOK (l : List Bool) : List WI → Bool :=
  List.rec (motive := fun _ => List WI → Bool) (fun _ => true) (fun b _ ih ws => List.rec (motive := fun _ => Bool) false
    (fun w ws _ => (Bool.rec (motive := fun _ => Bool) true (w.s && Nat.blt 0 w.lo) b) && ih ws) ws) l

/-- The leaves of the main search with ties: 0 enters problem `i`, `k + 1` is leaf `k` of the search without ties. -/
def SC.leafT (C : SC) (N : List Nd) (Ks : List Prob) (q₁ q₂ : ℕ) : LeafF := fun k i j r₂ r₁ ys ws T₁ T₂ c =>
  Nat.rec (motive := fun _ => Bool) (parOK (nth C.h j) T₁ T₂ c r₂ r₁ && frc (nth C.W j) fun w => pick Ks i fun K => Nat.beq K.u.length K.d &&
    posOK K.pos ws && ent (look C.g w r₂ r₁) C.p₁ C.p₂ q₁ q₂ K.u K.b ws [] [] 0 0 0 0) (fun k _ => C.leaf N q₁ q₂ k i j r₂ r₁ ys ws T₁ T₂ c) k

/-- The tree `a` closes the node `n`, given the nodes `N` and the problems `Ks`. -/
def SC.runT (C : SC) (N : List Nd) (Ks : List Prob) (a : Tr) (n : Nd) : Bool :=
  C.eval fun C q₁ q₂ => a.ok (C.leafT N Ks q₁ q₂) [] n.ws n.T₁ n.T₂ n.c

end

end KSums
