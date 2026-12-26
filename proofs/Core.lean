/- Initial closed-expression mathematical reference model.
   Strict mode translates a restricted Rust AST into this model. The translator remains trusted.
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
  | var (index : Nat)
  | letIn (value body : Expr)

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

def evalIn : List Value → Expr → Except Fault Value
  | _, .number n => checkedNat n
  | _, .boolean b => .ok (.boolean b)
  | env, .not e =>
      match evalIn env e with
      | .error f => .error f
      | .ok (.boolean b) => .ok (.boolean (!b))
      | .ok (.num _) => .error .type
  | env, .binary op left right =>
      match evalIn env left with
      | .error f => .error f
      | .ok a =>
          match op, a with
          | .and, .boolean false => .ok (.boolean false)
          | .or, .boolean true => .ok (.boolean true)
          | _, _ =>
              match evalIn env right with
              | .error f => .error f
              | .ok b => binary op a b
  | env, .choose cond yes no =>
      match evalIn env cond with
      | .error f => .error f
      | .ok (.boolean true) => evalIn env yes
      | .ok (.boolean false) => evalIn env no
      | .ok (.num _) => .error .type

  | env, .var i =>
      match env[i]? with
      | some v => .ok v
      | none => .error .type
  | env, .letIn value body =>
      match evalIn env value with
      | .error f => .error f
      | .ok v => evalIn (v :: env) body

def eval (e : Expr) : Except Fault Value := evalIn [] e

-- Contract arithmetic uses mathematical natural numbers, not machine arithmetic.
inductive SpecValue where
  | num (n : Nat)
  | boolean (b : Bool)
  deriving DecidableEq

def toSpec : Value → SpecValue
  | .num n => .num n.val
  | .boolean b => .boolean b

def specBinary (op : Op) (a b : SpecValue) : Except Fault SpecValue :=
  match op, a, b with
  | .add, .num x, .num y => .ok (.num (x + y))
  | .sub, .num x, .num y => if y ≤ x then .ok (.num (x - y)) else .error .range
  | .mul, .num x, .num y => .ok (.num (x * y))
  | .div, .num x, .num y => if y = 0 then .error .divZero else .ok (.num (x / y))
  | .rem, .num x, .num y => if y = 0 then .error .divZero else .ok (.num (x % y))
  | .eq, .num x, .num y => .ok (.boolean (decide (x = y)))
  | .ne, .num x, .num y => .ok (.boolean (decide (x ≠ y)))
  | .lt, .num x, .num y => .ok (.boolean (decide (x < y)))
  | .le, .num x, .num y => .ok (.boolean (decide (x ≤ y)))
  | .gt, .num x, .num y => .ok (.boolean (decide (y < x)))
  | .ge, .num x, .num y => .ok (.boolean (decide (y ≤ x)))
  | .eq, .boolean x, .boolean y => .ok (.boolean (decide (x = y)))
  | .ne, .boolean x, .boolean y => .ok (.boolean (decide (x ≠ y)))
  | .and, .boolean x, .boolean y => .ok (.boolean (x && y))
  | .or, .boolean x, .boolean y => .ok (.boolean (x || y))
  | _, _, _ => .error .type

def specEval (env : List SpecValue) : Expr → Except Fault SpecValue
  | .number n => .ok (.num n)
  | .boolean b => .ok (.boolean b)
  | .var i => match env[i]? with | some v => .ok v | none => .error .type
  | .letIn _ _ => .error .type
  | .not e =>
      match specEval env e with
      | .error f => .error f
      | .ok (.boolean b) => .ok (.boolean (!b))
      | .ok (.num _) => .error .type
  | .binary op left right =>
      match specEval env left with
      | .error f => .error f
      | .ok a =>
          match op, a with
          | .and, .boolean false => .ok (.boolean false)
          | .or, .boolean true => .ok (.boolean true)
          | _, _ =>
              match specEval env right with
              | .error f => .error f
              | .ok b => specBinary op a b
  | .choose cond yes no =>
      match specEval env cond with
      | .error f => .error f
      | .ok (.boolean true) => specEval env yes
      | .ok (.boolean false) => specEval env no
      | .ok (.num _) => .error .type

inductive Ty where
  | num | boolean
  deriving DecidableEq

def opType (op : Op) (a b : Ty) : Option Ty :=
  match op, a, b with
  | .add, .num, .num | .sub, .num, .num | .mul, .num, .num |
    .div, .num, .num | .rem, .num, .num => some .num
  | .eq, .num, .num | .ne, .num, .num | .lt, .num, .num |
    .le, .num, .num | .gt, .num, .num | .ge, .num, .num |
    .eq, .boolean, .boolean | .ne, .boolean, .boolean |
    .and, .boolean, .boolean | .or, .boolean, .boolean => some .boolean
  | _, _, _ => none

def typeOf : List Ty → Expr → Option Ty
  | _, .number n => if n < limit then some .num else none
  | _, .boolean _ => some .boolean
  | env, .var i => env[i]?
  | env, .not e => if typeOf env e = some .boolean then some .boolean else none
  | env, .binary op a b =>
      match typeOf env a, typeOf env b with
      | some x, some y => opType op x y
      | _, _ => none
  | env, .choose c a b =>
      if typeOf env c = some .boolean then
        match typeOf env a, typeOf env b with
        | some x, some y => if x = y then some x else none
        | _, _ => none
      else none
  | env, .letIn value body =>
      match typeOf env value with
      | some t => typeOf (t :: env) body
      | none => none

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
