/- Initial closed-expression mathematical reference model.
   This model is NOT yet linked to the Rust AST, parser or interpreter.
   It specifies checked arithmetic and evaluation for a small subset only. -/
namespace Niyam

def limit : Nat := 2 ^ 64

inductive Value where
  | num (n : Fin limit)
  | boolean (b : Bool)
  deriving DecidableEq

inductive Fault where
  | range
  | divZero
  | type
  deriving DecidableEq

inductive Op where
  | add | sub | mul | div | rem | eq | ne | lt | le | gt | ge | and | or

inductive Expr where
  | number (n : Nat)
  | boolean (b : Bool)
  | not (e : Expr)
  | binary (op : Op) (left right : Expr)
  | choose (cond yes no : Expr)

def checkedNat (n : Nat) : Except Fault Value :=
  if h : n < limit then .ok (.num ⟨n, h⟩) else .error .range

def binary (op : Op) (a b : Value) : Except Fault Value :=
  match op, a, b with
  | .add, .num x, .num y => checkedNat (x.val + y.val)
  | .sub, .num x, .num y =>
      if y.val ≤ x.val then checkedNat (x.val - y.val) else .error .range
  | .mul, .num x, .num y => checkedNat (x.val * y.val)
  | .div, .num x, .num y =>
      if y.val = 0 then .error .divZero else checkedNat (x.val / y.val)
  | .rem, .num x, .num y =>
      if y.val = 0 then .error .divZero else checkedNat (x.val % y.val)
  | .eq, .num x, .num y => .ok (.boolean (decide (x.val = y.val)))
  | .ne, .num x, .num y => .ok (.boolean (decide (x.val ≠ y.val)))
  | .lt, .num x, .num y => .ok (.boolean (decide (x.val < y.val)))
  | .le, .num x, .num y => .ok (.boolean (decide (x.val ≤ y.val)))
  | .gt, .num x, .num y => .ok (.boolean (decide (y.val < x.val)))
  | .ge, .num x, .num y => .ok (.boolean (decide (y.val ≤ x.val)))
  | .eq, .boolean x, .boolean y => .ok (.boolean (decide (x = y)))
  | .ne, .boolean x, .boolean y => .ok (.boolean (decide (x ≠ y)))
  | .and, .boolean x, .boolean y => .ok (.boolean (x && y))
  | .or, .boolean x, .boolean y => .ok (.boolean (x || y))
  | _, _, _ => .error .type

def eval : Expr → Except Fault Value
  | .number n => checkedNat n
  | .boolean b => .ok (.boolean b)
  | .not e =>
      match eval e with
      | .error f => .error f
      | .ok (.boolean b) => .ok (.boolean (!b))
      | .ok (.num _) => .error .type
  | .binary op left right =>
      match eval left with
      | .error f => .error f
      | .ok a =>
          match op, a with
          | .and, .boolean false => .ok (.boolean false)
          | .or, .boolean true => .ok (.boolean true)
          | _, _ =>
              match eval right with
              | .error f => .error f
              | .ok b => binary op a b
  | .choose cond yes no =>
      match eval cond with
      | .error f => .error f
      | .ok (.boolean true) => eval yes
      | .ok (.boolean false) => eval no
      | .ok (.num _) => .error .type

/-- Relational presentation of the executable mathematical model. -/
def Evaluates (e : Expr) (outcome : Except Fault Value) : Prop :=
  eval e = outcome

theorem eval_deterministic {e a b} (ha : Evaluates e a)
    (hb : Evaluates e b) : a = b :=
  ha.symm.trans hb

theorem eval_total_outcome (e : Expr) : ∃ a, Evaluates e a :=
  ⟨eval e, rfl⟩

/-- Successful numeric values are bounded by construction (not a source-program proof). -/
theorem numeric_result_bounded {e : Expr} {n : Fin limit}
    (_h : Evaluates e (.ok (.num n))) : n.val < limit :=
  n.isLt

example : eval (.binary .add (.number 10) (.number 20)) = checkedNat 30 := by rfl
example : eval (.binary .div (.number 10) (.number 0)) = .error .divZero := by rfl
example : eval (.binary .sub (.number 0) (.number 1)) = .error .range := by rfl
example : eval (.binary .add (.number (limit - 1)) (.number 1)) = .error .range := by rfl
example : eval (.binary .and (.boolean false) (.binary .div (.number 1) (.number 0))) =
    .ok (.boolean false) := by rfl

#print axioms eval_deterministic
#print axioms eval_total_outcome
#print axioms numeric_result_bounded

end Niyam
