import KSums.Checks
import KSums.Interface

/-!
# The search: a tree of cases as an inductive type and its checker

Lengths and biases are integers over `2 ^ 40`, probabilities over `2 ^ 16`. The list of revealed weights begins with the smallest.
The tree knows only how cases are split. What a leaf means is a parameter, so that the main search and the tie problems share it.
Everything is written with recursors and `frc` for the kernel.
-/

namespace KSums

open Real

/-- A weight: sign (`true` is positive) and an interval for its size. -/
structure WI where
  s : Bool
  lo : ℕ
  hi : ℕ

/-- The certificate. In a leaf, `k` is the kind, `i` an index, `j` the row of the table, and `r₂`, `r₁` bound the reciprocal of the norm of the rest. -/
inductive Tr where
  | leaf (k i j r₂ r₁ : ℕ)
  | half (i : ℕ) (a b : Tr)
  | halfY (i : ℕ) (a b : Tr)
  | halfT (a b : Tr)
  | rev (w w₂ : ℕ) (a b c : Tr)

/-! ### Lists of weights -/

/-- Upper ends decrease towards the head; also returns the smallest one. -/
def normH (l : List WI) : (List WI → ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => (List WI → ℕ → Bool) → Bool) (fun k => k [] SS)
    (fun w _ ih k => ih fun ws x => frc (bif Nat.ble x w.hi then x else w.hi) fun x => k (⟨w.s, w.lo, x⟩ :: ws) x) l

/-- Lower ends increase from the head. -/
def normL (l : List WI) : ℕ → (List WI → Bool) → Bool :=
  List.rec (motive := fun _ => ℕ → (List WI → Bool) → Bool) (fun _ k => k [])
    (fun w _ ih y k => frc (bif Nat.ble w.lo y then y else w.lo) fun y => ih y fun ws => k (⟨w.s, y, w.hi⟩ :: ws)) l

/-- Both, and the cap `c` lowered to the smallest upper end. -/
def norm (ws : List WI) (c : ℕ) (k : List WI → ℕ → Bool) : Bool :=
  normH ws fun ws x => normL ws 0 fun ws => frc (bif Nat.ble c x then c else x) fun c => k ws c

/-- Take out weight `i`. -/
def pull (l : List WI) : ℕ → (WI → List WI → Bool) → Bool :=
  List.rec (motive := fun _ => ℕ → (WI → List WI → Bool) → Bool) (fun _ _ => false)
    (fun w ws ih i k => Nat.rec (motive := fun _ => Bool) (k w ws) (fun i _ => ih i fun v ws => k v (w :: ws)) i) l

/-- Halve the interval of weight `i`. -/
def cut (l : List WI) : ℕ → (List WI → List WI → Bool) → Bool :=
  List.rec (motive := fun _ => ℕ → (List WI → List WI → Bool) → Bool) (fun _ _ => false)
    (fun w ws ih i k => Nat.rec (motive := fun _ => Bool)
      (frc (Nat.div (Nat.add w.lo w.hi) 2) fun x => k (⟨w.s, w.lo, x⟩ :: ws) (⟨w.s, x, w.hi⟩ :: ws)) (fun i _ => ih i fun a b => k (w :: a) (w :: b)) i) l

/-! ### The tree -/

/-- What a leaf checks: kind, index, row, reciprocals; the variables of a tie problem, the revealed weights, and the bounds of the rest. -/
abbrev LeafF := ℕ → ℕ → ℕ → ℕ → ℕ → List WI → List WI → ℕ → ℕ → ℕ → Bool

noncomputable def Tr.ok (F : LeafF) (T : Tr) : List WI → List WI → ℕ → ℕ → ℕ → Bool :=
  Tr.rec (motive := fun _ => List WI → List WI → ℕ → ℕ → ℕ → Bool)
    (fun k i j r₂ r₁ ys ws T₁ T₂ c => norm ws c fun ws c => F k i j r₂ r₁ ys ws T₁ T₂ c)
    (fun i _ _ a b ys ws T₁ T₂ c => norm ws c fun ws c => cut ws i fun u v => a ys u T₁ T₂ c && b ys v T₁ T₂ c)
    (fun i _ _ a b ys ws T₁ T₂ c => cut ys i fun u v => a u ws T₁ T₂ c && b v ws T₁ T₂ c)
    (fun _ _ a b ys ws T₁ T₂ c => frc (Nat.div (Nat.add T₁ T₂) 2) fun x => a ys ws T₁ x c && b ys ws x T₂ c)
    (fun w w₂ _ _ _ a b d ys ws T₁ T₂ c => norm ws c fun ws c =>
      (Nat.ble c w || Nat.ble (Nat.mul T₂ SS) (Nat.mul w w)) && d ys ws T₁ T₂ w₂ && (Nat.blt (Nat.mul T₂ SS) (Nat.mul w₂ w₂) ||
        frc (Nat.sub T₁ (Nat.div (Nat.mul w w) SS + 1)) fun T₁ => frc (Nat.sub T₂ (Nat.div (Nat.mul w₂ w₂) SS)) fun T₂ =>
          a ys (⟨true, w₂, w⟩ :: ws) T₁ T₂ w && b ys (⟨false, w₂, w⟩ :: ws) T₁ T₂ w)) T

/-! ### Values -/

/-- Field `i` of a row, read through a block of 64 fields, so that no long number is made twice. -/
def fldB (w i : ℕ) : ℕ := Nat.mod (Nat.shiftRight (Nat.mod (Nat.shiftRight w (Nat.mul 1024 (Nat.div i 64))) (Nat.pow 2 1024)) (Nat.mul 16 (Nat.mod i 64))) 65536

/-- The entry of row `w` for the offset `P - M` (scale `2 ^ 80`) of a rest whose reciprocal norm lies between `r₂` and `r₁`. -/
def look (g : Grid) (w r₂ r₁ P M : ℕ) : ℕ :=
  bif Nat.ble M P then frc (Nat.add g.I₀ (Nat.shiftRight (Nat.mul (Nat.mul (Nat.sub P M) r₂) g.G) 120)) fun i => fldB w (bif Nat.ble i g.I₁ then i else g.I₁)
  else bif Nat.beq r₁ 0 then 0 else
    frc (Nat.shiftRight (Nat.add (Nat.mul (Nat.mul (Nat.sub M P) r₁) g.G) (Nat.pred (Nat.pow 2 120))) 120) fun d => bif Nat.ble d g.I₀ then fldB w (Nat.sub g.I₀ d) else 0

/-- `(1 - p) u + p v` at the worse end of the bias. -/
def mixi (p₁ p₂ q₁ q₂ u v : ℕ) : ℕ := frc u fun u => frc v fun v =>
  bif Nat.ble u v then Nat.div (Nat.add (Nat.mul u q₁) (Nat.mul v p₁)) SS
  else Nat.div (Nat.add (Nat.mul u q₂) (Nat.mul v p₂)) SS

/-- The mean over the outcomes of the revealed weights. The offset is `P - M` at the bias `p₁` and `P' - M'` at `p₂`. -/
def ev (L : ℕ → ℕ → ℕ) (p₁ p₂ q₁ q₂ : ℕ) (l : List WI) : ℕ → ℕ → ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ)
    (fun P M P' M' => bif Nat.ble (Nat.add P M') (Nat.add P' M) then L P M else L P' M')
    (fun w _ ih P M P' M' => Bool.rec (motive := fun _ => ℕ)
      (mixi p₁ p₂ q₁ q₂ (frc (Nat.add P (Nat.mul p₁ w.lo)) fun P => frc (Nat.add P' (Nat.mul p₂ w.lo)) fun P' => ih P M P' M')
        (frc (Nat.add M (Nat.mul q₁ w.hi)) fun M => frc (Nat.add M' (Nat.mul q₂ w.hi)) fun M' => ih P M P' M'))
      (mixi p₁ p₂ q₁ q₂ (frc (Nat.add M (Nat.mul p₁ w.hi)) fun M => frc (Nat.add M' (Nat.mul p₂ w.hi)) fun M' => ih P M P' M')
        (frc (Nat.add P (Nat.mul q₁ w.lo)) fun P => frc (Nat.add P' (Nat.mul q₂ w.lo)) fun P' => ih P M P' M')) w.s) l

/-- The parameters of a leaf fit; the largest size in the rest is at most `c` and at most its norm. -/
def parOK (h T₁ T₂ c r₂ r₁ : ℕ) : Bool :=
  (Nat.beq h 0 || frc (Nat.mul c c) fun u => frc (Nat.mul T₂ SS) fun v =>
    Nat.ble (Nat.mul (bif Nat.ble u v then u else v) (Nat.add (Nat.mul SS SS) (Nat.mul h h))) (Nat.mul T₁ (Nat.mul (Nat.mul SS SS) SS))) &&
    Nat.ble (Nat.mul (Nat.mul r₂ r₂) T₂) (Nat.mul (Nat.mul SS SS) SS) &&
    (Nat.beq r₁ 0 || Nat.ble (Nat.mul (Nat.mul SS SS) SS) (Nat.mul (Nat.mul r₁ r₁) T₁))

/-! ### The main search -/

/-- The fixed data: table, biases, target `T`, star constant `L₁` and triple constant `s₁` over `2 ^ 16` (`s₁ = 0`: no triple zone). -/
structure SC where
  g : Grid
  p₁ : ℕ
  p₂ : ℕ
  h : List ℕ
  W : List ℕ
  T : ℕ
  L₁ : ℕ
  s₁ : ℕ

/-- `p q (row at q a + p b) + p W(0,0)`, for the revealed weights `a`, `-b`. -/
def pairV (C : SC) (L : ℕ → ℕ → ℕ) : List WI → Bool
  | [x, y] => bif x.s then (bif y.s then false else pairN x.lo y.lo) else bif y.s then pairN y.lo x.lo else false
  | _ => false
where
  pairN (a b : ℕ) : Bool := Nat.ble ((C.T + 1) * (SS * SS))
    (C.p₁ * (SS - C.p₂) * L ((SS - C.p₂) * a + C.p₁ * b) 0 + C.p₁ * SS * fld (nth C.W 0) C.g.I₀)

/-- A node of the main search: the revealed weights, bounds for the sum of squares of the others, and a bound for their sizes. -/
structure Nd where
  ws : List WI
  T₁ : ℕ
  T₂ : ℕ
  c : ℕ

/-- Same signs, smaller intervals. -/
def within (l : List WI) : List WI → Bool :=
  List.rec (motive := fun _ => List WI → Bool) (fun vs => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) vs)
    (fun w _ ih vs => List.rec (motive := fun _ => Bool) false (fun v vs _ =>
      (Bool.rec (motive := fun _ => Bool) (!v.s) v.s w.s) && Nat.ble v.lo w.lo && Nat.ble w.hi v.hi && ih vs) vs) l

/-- Entry `k` of a list, handed on. -/
def pick {α : Type} (l : List α) : ℕ → (α → Bool) → Bool :=
  List.rec (motive := fun _ => ℕ → (α → Bool) → Bool) (fun _ _ => false) (fun a _ ih k f => Nat.rec (motive := fun _ => Bool) (f a) (fun k _ => ih k f) k) l

/-- Upper bound for the sum of the squares, scale `2 ^ 80`. -/
def sqH (l : List WI) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.add (Nat.mul w.hi w.hi) ih) l

/-- Three negative weights that outweigh all others: `i`, then `j` and `k` in what is left. -/
def SC.trip (C : SC) (T₂ i j k : ℕ) (ws : List WI) : Bool :=
  Nat.blt 0 C.s₁ && pull ws i fun u ws => pull ws j fun v ws => pull ws k fun w ws =>
    !u.s && !v.s && !w.s && Nat.blt 0 u.lo && Nat.blt 0 v.lo && Nat.blt 0 w.lo &&
      frc (Nat.add u.lo (Nat.add v.lo w.lo)) fun H => Nat.ble (Nat.mul (Nat.add (Nat.mul T₂ SS) (sqH ws)) 65536) (Nat.mul C.s₁ (Nat.mul H H))

/-- The value for sizes of sum at least `a` that succeed and of sum at most `h` that fail, all positive. -/
def SC.val (C : SC) (L : ℕ → ℕ → ℕ) (q₁ q₂ a h : ℕ) : ℕ := ev L C.p₁ C.p₂ q₁ q₂ [] (q₁ * a) (C.p₁ * h) (q₂ * a) (C.p₂ * h)

/-- The three rule for three positive weights, for `p ≤ 1/3`: the three outcomes with one success together have at least `2 W(0,0)`. -/
def SC.three (C : SC) (L : ℕ → ℕ → ℕ) (q₁ q₂ : ℕ) : List WI → Bool
  | [x, y, z] => x.s && y.s && z.s && Nat.blt 0 C.s₁ && Nat.blt 0 C.p₁ && Nat.ble ((C.T + 1) * (SS * SS * SS))
    (C.p₁ * C.p₁ * C.p₁ * C.val L q₁ q₂ (x.lo + y.lo + z.lo) 0 +
      C.p₁ * C.p₁ * q₂ * (C.val L q₁ q₂ (x.lo + y.lo) z.hi + C.val L q₁ q₂ (x.lo + z.lo) y.hi + C.val L q₁ q₂ (y.lo + z.lo) x.hi) +
      C.p₁ * (q₂ * q₂) * (2 * fld (nth C.W 0) C.g.I₀))
  | _ => false

/-- The leaves of the main search: 0 the mean, 1 the star test of weight `i`, 2 the pair rule, 3 a node of the list `N` proved elsewhere, 4 the triple zone, 5 the three rule. -/
def SC.leaf (C : SC) (N : List Nd) (q₁ q₂ : ℕ) : LeafF := fun k i j r₂ r₁ _ ws T₁ T₂ c =>
  let L := fun (f : (ℕ → ℕ → ℕ) → Bool) => parOK (nth C.h j) T₁ T₂ c r₂ r₁ && frc (nth C.W j) fun w => f (look C.g w r₂ r₁)
  Nat.rec (motive := fun _ => Bool) (L fun L => Nat.blt C.T (ev L C.p₁ C.p₂ q₁ q₂ ws 0 0 0 0)) (fun k _ =>
  Nat.rec (motive := fun _ => Bool) (L fun L => pull ws i fun v ws => v.s && Nat.blt 0 v.lo && frc (Nat.mul q₁ v.lo) fun P => frc (Nat.mul q₂ v.lo) fun P' =>
    Nat.ble 65536 (Nat.add (ev L C.p₁ C.p₂ q₁ q₂ ws P 0 P' 0) C.L₁)) (fun k _ =>
  Nat.rec (motive := fun _ => Bool) (L fun L => pairV C L ws) (fun k _ =>
  Nat.rec (motive := fun _ => Bool) (pick N i fun n => within ws n.ws && Nat.ble n.T₁ T₁ && Nat.ble T₂ n.T₂ && Nat.ble c n.c) (fun k _ =>
  Nat.rec (motive := fun _ => Bool) (C.trip T₂ i j r₂ ws) (fun k _ =>
  Nat.rec (motive := fun _ => Bool) (L fun L => C.three L q₁ q₂ ws) (fun _ _ => false) k) k) k) k) k) k

/-- The tree `a` closes the node `n`, given the nodes `N`; the constants of `C` are evaluated first. -/
noncomputable def SC.run (C : SC) (N : List Nd) (a : Tr) (n : Nd) : Bool :=
  frc C.g.G fun G => frc C.g.I₀ fun I₀ => frc C.g.I₁ fun I₁ => frc C.p₁ fun p₁ => frc C.p₂ fun p₂ => frc C.T fun T => frc C.L₁ fun L₁ => frc C.s₁ fun s₁ =>
    frc (Nat.sub SS p₁) fun q₁ => frc (Nat.sub SS p₂) fun q₂ => a.ok (SC.leaf ⟨⟨G, I₀, I₁⟩, p₁, p₂, C.h, C.W, T, L₁, s₁⟩ N q₁ q₂) [] n.ws n.T₁ n.T₂ n.c

/-- The first node: largest weight `1` or `-1`, squares of the others at most `m`. -/
def root (s : Bool) (m : ℕ) : Nd := ⟨[⟨s, SS, SS⟩], 0, m * SS, SS⟩

/-- The root of the search by row `j`: what is not below the two first nodes. -/
def SC.top (C : SC) (m j : ℕ) : Bool :=
  Nat.blt C.T (fld (nth C.W j) C.g.I₀) && Nat.ble (nth C.h j * nth C.h j) (m * (SS * SS)) && Nat.beq (nth C.h 0) 0

/-- The whole search with nothing proved elsewhere. -/
noncomputable def SC.ok (C : SC) (m j : ℕ) (a b : Tr) : Bool := C.top m j && C.run [] a (root true m) && C.run [] b (root false m)

end KSums
