import KSums.Tie
import Lean.Elab.Term

/-!
# Trees and tie problems written as text

`tree% "..."` stands for the term of type `Tr` written in the string, in prefix order: `l k i j r₂ r₁`, `h i`, `y i`, `t`, `r w w₂`.
Only a way to write long terms: the elaborator builds the constructor term, and the kernel sees nothing else.
-/

namespace KSums

open Lean Elab Term Meta

/-- Stack machine over the tokens in reverse order. -/
def readTree (s : String) : Except String Expr := do
  let mut st : Array Expr := #[]
  let mut nums : Array Expr := #[]
  let c := fun n => Lean.mkConst (`KSums.Tr ++ n)
  for t in (s.splitOn " ").reverse do
    match t with
    | "l" => st := st.push (mkAppN (c `leaf) nums.reverse); nums := #[]
    | "h" | "y" =>
      let some a := st.back? | throw "tree"
      let some b := st.pop.back? | throw "tree"
      st := st.pop.pop.push (mkApp3 (c (if t == "h" then `half else `halfY)) nums[0]! a b); nums := #[]
    | "t" =>
      let some a := st.back? | throw "tree"
      let some b := st.pop.back? | throw "tree"
      st := st.pop.pop.push (mkApp2 (c `halfT) a b)
    | "r" =>
      let some a := st.back? | throw "tree"
      let some b := st.pop.back? | throw "tree"
      let some d := st.pop.pop.back? | throw "tree"
      st := st.pop.pop.pop.push (mkApp5 (c `rev) nums[1]! nums[0]! a b d); nums := #[]
    | "" => pure ()
    | _ => match t.toNat? with
      | some n => nums := nums.push (mkRawNatLit n)
      | none => throw s!"token {t}"
  match st.toList with
  | [e] => return e
  | _ => throw "not one tree"

elab "tree% " s:str : term => do
  match readTree s.getString with
  | .ok e => return e
  | .error m => throwError m

/-- The outcomes of a tie problem: `n` a node, `v x` a number, `f abc` a form, one digit for each coefficient: 0 is `0`; 1 to 4 are `p, 1 - p, 1, 1 + p`,
5 to 8 the same with a minus. -/
def readBs (s : String) : Except String Expr := do
  let mut st : Array Expr := #[]
  let mut num : String := ""
  for t in (s.splitOn " ").reverse do
    match t with
    | "n" =>
      let some a := st.back? | throw "outcomes"
      let some b := st.pop.back? | throw "outcomes"
      st := st.pop.pop.push (mkApp2 (Lean.mkConst `KSums.Bs.nd) a b)
    | "v" =>
      let some n := num.toNat? | throw "outcomes"
      st := st.push (mkApp (Lean.mkConst `KSums.Bs.val) (mkRawNatLit n))
    | "f" =>
      let co := Lean.mkConst `KSums.Co
      let mut l := mkApp (Lean.mkConst ``List.nil [Level.zero]) co
      for c in num.toList.reverse do
        let n := c.toNat - 48
        let kd := #[`KSums.Kd.z, `KSums.Kd.p, `KSums.Kd.q, `KSums.Kd.o, `KSums.Kd.op][if n > 4 then n - 4 else n]!
        l := mkApp3 (Lean.mkConst ``List.cons [Level.zero]) co (mkApp2 (Lean.mkConst `KSums.Co.mk) (Lean.mkConst (if n > 4 then ``Bool.false else ``Bool.true)) (Lean.mkConst kd)) l
      st := st.push (mkApp (Lean.mkConst `KSums.Bs.act) l)
    | _ => num := t
  match st.toList with
  | [e] => return e
  | _ => throw "not one problem"

elab "bs% " s:str : term => do
  match readBs s.getString with
  | .ok e => return e
  | .error m => throwError m

end KSums
