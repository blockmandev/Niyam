-- Append after Core.lean and Runtime.lean. Arithmetic expression lowering with
-- a persistent input at the bottom of the abstract operand stack.
namespace NiyamInput
open Niyam NiyamRuntime

inductive ArithOp where
  | add | sub | mul

def op : ArithOp → Op
  | .add => .add
  | .sub => .sub
  | .mul => .mul

inductive Tree where
  | input
  | num (n : Nat)
  | binary (o : ArithOp) (a b : Tree)

def source : Tree → Expr
  | .input => .var 0
  | .num n => .number n
  | .binary o a b => .binary (op o) (source a) (source b)

def compile : Tree → Nat → Code
  | .input, d => .load d
  | .num n, _ => .num n
  | .binary o a b, d => .seq (.seq (compile a d) (compile b (d + 1))) (.binary (op o))

theorem input_slot (p : List Value) (x : Value) :
    (p ++ [x])[p.length]? = some x := by
  induction p with
  | nil => rfl
  | cons a p ih => exact ih

theorem binary_eval (o : ArithOp) (a b : Tree) (x v : Value)
    (h : evalIn [x] (source (.binary o a b)) = .ok v) :
    ∃ va vb : Value, evalIn [x] (source a) = .ok va ∧
      evalIn [x] (source b) = .ok vb ∧ binary (op o) va vb = .ok v := by
  cases ha : evalIn [x] (source a) with
  | error f =>
    cases o <;> simp only [source, op, evalIn, ha] at h <;> contradiction
  | ok va =>
    cases hb : evalIn [x] (source b) with
    | error f =>
      cases o <;> simp only [source, op, evalIn, ha, hb] at h <;> contradiction
    | ok vb =>
      refine ⟨va, vb, rfl, rfl, ?_⟩
      cases o <;> simpa only [source, op, evalIn, ha, hb] using h

theorem compile_correct (t : Tree) (p : List Value) (x v : Value)
    (h : evalIn [x] (source t) = .ok v) :
    run (compile t p.length) (p ++ [x]) = .ok (v :: p ++ [x]) := by
  induction t generalizing p v with
  | input =>
    change (Except.ok x : Except Fault Value) = Except.ok v at h
    cases h
    change (match (p ++ [x])[p.length]? with
      | some q => (Except.ok (q :: p ++ [x]) : Except Fault (List Value))
      | none => Except.error Fault.type) = Except.ok (x :: p ++ [x])
    rw [input_slot]
  | num n =>
    change checkedNat n = .ok v at h
    change (do return (← checkedNat n) :: (p ++ [x])) = .ok (v :: p ++ [x])
    rw [h]
    rfl
  | binary o a b iha ihb =>
    obtain ⟨va, vb, ha, hb, hv⟩ := binary_eval o a b x v h
    have h1 := iha p va ha
    have h2 := ihb (va :: p) vb hb
    change (do
      let s ← (do
        let r ← run (compile a p.length) (p ++ [x])
        run (compile b (p.length + 1)) r)
      run (.binary (op o)) s) = .ok (v :: p ++ [x])
    rw [h1]
    change (do
      let s ← run (compile b (va :: p).length) ((va :: p) ++ [x])
      run (.binary (op o)) s) = .ok (v :: p ++ [x])
    rw [h2]
    change (do return (← binary (op o) va vb) :: (p ++ [x])) = .ok (v :: p ++ [x])
    rw [hv]
    rfl

#print axioms input_slot
#print axioms binary_eval
#print axioms compile_correct
end NiyamInput
