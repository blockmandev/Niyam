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
  | contract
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
  | guard (pre body post : Expr)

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
  | .letIn _ _ | .guard _ _ _ => .error .type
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

  | env, .guard pre body post =>
      match specEval (env.map toSpec) pre with
      | .ok (.boolean true) =>
          match evalIn env body with
          | .error f => .error f
          | .ok v =>
              match specEval (toSpec v :: env.map toSpec) post with
              | .ok (.boolean true) => .ok v
              | _ => .error .contract
      | _ => .error .contract

def eval (e : Expr) : Except Fault Value := evalIn [] e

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

  | env, .guard pre body post =>
      if typeOf env pre = some .boolean then
        match typeOf env body with
        | some t => if typeOf (t :: env) post = some .boolean then some t else none
        | none => none
      else none

-- A small, axiom-free library for universal numeric-function certificates.
def NumEval (env : List Value) (e : Expr) (n : Nat) : Prop :=
  ∃ h : n < limit, evalIn env e = .ok (.num ⟨n, h⟩)

theorem num_const (env : List Value) (n : Nat) (h : n < limit) :
    NumEval env (.number n) n := by
  refine ⟨h, ?_⟩
  change checkedNat n = _
  unfold checkedNat
  rw [dif_pos h]

theorem num_var (env : List Value) (i : Nat) (n : Fin limit)
    (h : env[i]? = some (.num n)) : NumEval env (.var i) n.val := by
  refine ⟨n.isLt, ?_⟩
  change (match env[i]? with | some v => Except.ok v | none => Except.error Fault.type) = _
  rw [h]

theorem num_add {env : List Value} {a b : Expr} {x y : Nat}
    (ha : NumEval env a x) (hb : NumEval env b y) (h : x + y < limit) :
    NumEval env (.binary .add a b) (x + y) := by
  obtain ⟨_, ea⟩ := ha
  obtain ⟨_, eb⟩ := hb
  refine ⟨h, ?_⟩
  rw [evalIn, ea, eb]
  change checkedNat (x + y) = _
  unfold checkedNat
  rw [dif_pos h]

theorem num_mul {env : List Value} {a b : Expr} {x y : Nat}
    (ha : NumEval env a x) (hb : NumEval env b y) (h : x * y < limit) :
    NumEval env (.binary .mul a b) (x * y) := by
  obtain ⟨_, ea⟩ := ha
  obtain ⟨_, eb⟩ := hb
  refine ⟨h, ?_⟩
  rw [evalIn, ea, eb]
  change checkedNat (x * y) = _
  unfold checkedNat
  rw [dif_pos h]

theorem num_sub {env : List Value} {a b : Expr} {x y : Nat}
    (ha : NumEval env a x) (hb : NumEval env b y) (hsub : y ≤ x)
    (h : x - y < limit) : NumEval env (.binary .sub a b) (x - y) := by
  obtain ⟨_, ea⟩ := ha
  obtain ⟨_, eb⟩ := hb
  refine ⟨h, ?_⟩
  rw [evalIn, ea, eb]
  change (if y ≤ x then checkedNat (x-y) else .error .range) = _
  rw [if_pos hsub]
  unfold checkedNat
  rw [dif_pos h]

def SpecNum (env : List SpecValue) (e : Expr) (n : Nat) : Prop :=
  specEval env e = .ok (.num n)
def SpecBool (env : List SpecValue) (e : Expr) (b : Bool) : Prop :=
  specEval env e = .ok (.boolean b)

theorem spec_num_const (env : List SpecValue) (n : Nat) : SpecNum env (.number n) n := rfl
theorem spec_num_var (env : List SpecValue) (i n : Nat)
    (h : env[i]? = some (.num n)) : SpecNum env (.var i) n := by
  unfold SpecNum
  rw [specEval, h]

theorem spec_add {env : List SpecValue} {a b : Expr} {x y : Nat}
    (ha : SpecNum env a x) (hb : SpecNum env b y) : SpecNum env (.binary .add a b) (x + y) := by
  unfold SpecNum at *
  rw [specEval, ha, hb]
  rfl

theorem spec_mul {env : List SpecValue} {a b : Expr} {x y : Nat}
    (ha : SpecNum env a x) (hb : SpecNum env b y) : SpecNum env (.binary .mul a b) (x * y) := by
  unfold SpecNum at *
  rw [specEval, ha, hb]
  rfl

theorem spec_sub {env : List SpecValue} {a b : Expr} {x y : Nat}
    (ha : SpecNum env a x) (hb : SpecNum env b y) (hs : y ≤ x) : SpecNum env (.binary .sub a b) (x - y) := by
  unfold SpecNum at *
  rw [specEval, ha, hb]
  change (if y ≤ x then Except.ok (SpecValue.num (x-y)) else Except.error Fault.range) = _
  rw [if_pos hs]

theorem spec_lt {env : List SpecValue} {a b : Expr} {x y : Nat}
    (ha : SpecNum env a x) (hb : SpecNum env b y) :
    SpecBool env (.binary .lt a b) (decide (x < y)) := by
  unfold SpecNum at ha hb
  unfold SpecBool
  rw [specEval, ha, hb]
  rfl

theorem spec_le {env : List SpecValue} {a b : Expr} {x y : Nat}
    (ha : SpecNum env a x) (hb : SpecNum env b y) :
    SpecBool env (.binary .le a b) (decide (x ≤ y)) := by
  unfold SpecNum at ha hb
  unfold SpecBool
  rw [specEval, ha, hb]
  rfl

theorem spec_gt {env : List SpecValue} {a b : Expr} {x y : Nat}
    (ha : SpecNum env a x) (hb : SpecNum env b y) :
    SpecBool env (.binary .gt a b) (decide (y < x)) := by
  unfold SpecNum at ha hb
  unfold SpecBool
  rw [specEval, ha, hb]
  rfl

theorem spec_ge {env : List SpecValue} {a b : Expr} {x y : Nat}
    (ha : SpecNum env a x) (hb : SpecNum env b y) :
    SpecBool env (.binary .ge a b) (decide (y ≤ x)) := by
  unfold SpecNum at ha hb
  unfold SpecBool
  rw [specEval, ha, hb]
  rfl

theorem spec_eq {env : List SpecValue} {a b : Expr} {x y : Nat}
    (ha : SpecNum env a x) (hb : SpecNum env b y) :
    SpecBool env (.binary .eq a b) (decide (x = y)) := by
  unfold SpecNum at ha hb
  unfold SpecBool
  rw [specEval, ha, hb]
  rfl

theorem spec_bool_const (env : List SpecValue) (b : Bool) : SpecBool env (.boolean b) b := rfl

theorem spec_and {env : List SpecValue} {a b : Expr} {x y : Bool}
    (ha : SpecBool env a x) (hb : SpecBool env b y) :
    SpecBool env (.binary .and a b) (x && y) := by
  unfold SpecBool at *
  cases x
  · rw [specEval, ha]
    rfl
  · rw [specEval, ha, hb]
    cases y <;> rfl

theorem pre_true {env : List SpecValue} {e : Expr} {b : Bool}
    (he : SpecBool env e b) (ht : specEval env e = .ok (.boolean true)) : b = true :=
  SpecValue.boolean.inj (Except.ok.inj (he.symm.trans ht))

theorem and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a
  · exact h
  · rfl

theorem and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a
  · contradiction
  · exact h

theorem and_intro {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb]
  rfl

theorem spec_true {env : List SpecValue} {e : Expr} {b : Bool}
    (he : SpecBool env e b) (ht : b = true) : specEval env e = .ok (.boolean true) :=
  he.trans (congrArg (fun x => Except.ok (SpecValue.boolean x)) ht)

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
