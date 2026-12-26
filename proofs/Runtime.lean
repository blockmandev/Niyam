-- Append after Core.lean: structured stack IR semantics, not x86 semantics.
namespace NiyamRuntime
open Niyam

inductive Code where
  | num (n : Nat)
  | boolean (b : Bool)
  | load (depth : Nat)
  | binary (op : Op)
  | not
  | dropBelow (count : Nat)
  | seq (a b : Code)
  | branch (yes no : Code)

def run : Code → List Value → Except Fault (List Value)
  | .num n, s => do return (← checkedNat n) :: s
  | .boolean b, s => .ok (.boolean b :: s)
  | .load d, s => match s[d]? with
    | some v => .ok (v :: s)
    | none => .error .type
  | .binary op, b :: a :: s => do return (← binary op a b) :: s
  | .binary _, _ => .error .type
  | .not, .boolean b :: s => .ok (.boolean (!b) :: s)
  | .not, _ => .error .type
  | .dropBelow n, v :: s =>
    if n ≤ s.length then .ok (v :: s.drop n) else .error .type
  | .dropBelow _, [] => .error .type
  | .seq a b, s => do run b (← run a s)
  | .branch yes no, .boolean b :: s => if b then run yes s else run no s
  | .branch _ _, _ => .error .type

theorem deterministic (c : Code) (s x y : List Value)
    (hx : run c s = .ok x) (hy : run c s = .ok y) : x = y := by
  rw [hx] at hy
  cases hy
  rfl

#print axioms deterministic
end NiyamRuntime
