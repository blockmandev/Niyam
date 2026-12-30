/- Niyam v0.1 mathematical reference model, canonical typed IR, modular contract
   composition, and formal IR-to-core lowering correspondence.
   All definitions and theorems in this module are checked by the pinned Lean 4
   kernel with zero sorry and zero axioms. -/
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

def valueTy : Value → Ty
  | .num _ => .num
  | .boolean _ => .boolean

def specValueTy : SpecValue → Ty
  | .num _ => .num
  | .boolean _ => .boolean

def opType (op : Op) (a b : Ty) : Option Ty :=
  match op, a, b with
  | .add, .num, .num | .sub, .num, .num | .mul, .num, .num |
    .div, .num, .num | .rem, .num, .num => some .num
  | .eq, .num, .num | .ne, .num, .num | .lt, .num, .num |
    .le, .num, .num | .gt, .num, .num | .ge, .num, .num |
    .eq, .boolean, .boolean | .ne, .boolean, .boolean |
    .and, .boolean, .boolean | .or, .boolean, .boolean => some .boolean
  | _, _, _ => none

/-- Contract typing permits unbounded natural literals and forbids local lets or call guards. -/
def specTypeOf : List Ty → Expr → Option Ty
  | _, .number _ => some .num
  | _, .boolean _ => some .boolean
  | env, .var i => env[i]?
  | env, .not e => if specTypeOf env e = some .boolean then some .boolean else none
  | env, .binary op a b =>
      match specTypeOf env a, specTypeOf env b with
      | some x, some y => opType op x y
      | _, _ => none
  | env, .choose c a b =>
      if specTypeOf env c = some .boolean then
        match specTypeOf env a, specTypeOf env b with
        | some x, some y => if x = y then some x else none
        | _, _ => none
      else none
  | _, .letIn _ _ => none
  | _, .guard _ _ _ => none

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
      if specTypeOf env pre = some .boolean then
        match typeOf env body with
        | some t => if specTypeOf (t :: env) post = some .boolean then some t else none
        | none => none
      else none

-- Axiom-free library for universal function and modular contract certificates.
def NumEval (env : List Value) (e : Expr) (n : Nat) : Prop :=
  ∃ h : n < limit, evalIn env e = .ok (.num ⟨n, h⟩)

def BoolEval (env : List Value) (e : Expr) (b : Bool) : Prop :=
  evalIn env e = .ok (.boolean b)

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

theorem bool_const (env : List Value) (b : Bool) :
    BoolEval env (.boolean b) b := rfl

theorem bool_var (env : List Value) (i : Nat) (b : Bool)
    (h : env[i]? = some (.boolean b)) : BoolEval env (.var i) b := by
  unfold BoolEval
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

theorem num_div {env : List Value} {a b : Expr} {x y : Nat}
    (ha : NumEval env a x) (hb : NumEval env b y) (hnz : y ≠ 0)
    (h : x / y < limit) : NumEval env (.binary .div a b) (x / y) := by
  obtain ⟨_, ea⟩ := ha
  obtain ⟨_, eb⟩ := hb
  refine ⟨h, ?_⟩
  rw [evalIn, ea, eb]
  change (if y = 0 then .error .divZero else checkedNat (x / y)) = _
  rw [if_neg hnz]
  unfold checkedNat
  rw [dif_pos h]

theorem num_rem {env : List Value} {a b : Expr} {x y : Nat}
    (ha : NumEval env a x) (hb : NumEval env b y) (hnz : y ≠ 0)
    (h : x % y < limit) : NumEval env (.binary .rem a b) (x % y) := by
  obtain ⟨_, ea⟩ := ha
  obtain ⟨_, eb⟩ := hb
  refine ⟨h, ?_⟩
  rw [evalIn, ea, eb]
  change (if y = 0 then .error .divZero else checkedNat (x % y)) = _
  rw [if_neg hnz]
  unfold checkedNat
  rw [dif_pos h]

theorem bool_not {env : List Value} {a : Expr} {x : Bool}
    (ha : BoolEval env a x) : BoolEval env (.not a) (!x) := by
  unfold BoolEval at *
  rw [evalIn, ha]

theorem bool_and {env : List Value} {a b : Expr} {x y : Bool}
    (ha : BoolEval env a x) (hb : BoolEval env b y) :
    BoolEval env (.binary .and a b) (x && y) := by
  unfold BoolEval at *
  cases x
  · rw [evalIn, ha]
    rfl
  · rw [evalIn, ha, hb]
    cases y <;> rfl

theorem bool_and_false {env : List Value} {a b : Expr}
    (ha : BoolEval env a false) : BoolEval env (.binary .and a b) false := by
  unfold BoolEval at *
  rw [evalIn, ha]

theorem bool_and_true {env : List Value} {a b : Expr} {y : Bool}
    (ha : BoolEval env a true) (hb : BoolEval env b y) :
    BoolEval env (.binary .and a b) y := by
  unfold BoolEval at *
  rw [evalIn, ha, hb]
  cases y <;> rfl

theorem bool_or {env : List Value} {a b : Expr} {x y : Bool}
    (ha : BoolEval env a x) (hb : BoolEval env b y) :
    BoolEval env (.binary .or a b) (x || y) := by
  unfold BoolEval at *
  cases x
  · rw [evalIn, ha, hb]
    cases y <;> rfl
  · rw [evalIn, ha]
    rfl

theorem bool_or_true {env : List Value} {a b : Expr}
    (ha : BoolEval env a true) : BoolEval env (.binary .or a b) true := by
  unfold BoolEval at *
  rw [evalIn, ha]

theorem bool_or_false {env : List Value} {a b : Expr} {y : Bool}
    (ha : BoolEval env a false) (hb : BoolEval env b y) :
    BoolEval env (.binary .or a b) y := by
  unfold BoolEval at *
  rw [evalIn, ha, hb]
  cases y <;> rfl

theorem bool_eq_num {env : List Value} {a b : Expr} {x y : Nat}
    (ha : NumEval env a x) (hb : NumEval env b y) :
    BoolEval env (.binary .eq a b) (decide (x = y)) := by
  obtain ⟨_, ea⟩ := ha
  obtain ⟨_, eb⟩ := hb
  unfold BoolEval
  rw [evalIn, ea, eb]
  rfl

theorem bool_ne_num {env : List Value} {a b : Expr} {x y : Nat}
    (ha : NumEval env a x) (hb : NumEval env b y) :
    BoolEval env (.binary .ne a b) (decide (x ≠ y)) := by
  obtain ⟨_, ea⟩ := ha
  obtain ⟨_, eb⟩ := hb
  unfold BoolEval
  rw [evalIn, ea, eb]
  rfl

theorem bool_lt {env : List Value} {a b : Expr} {x y : Nat}
    (ha : NumEval env a x) (hb : NumEval env b y) :
    BoolEval env (.binary .lt a b) (decide (x < y)) := by
  obtain ⟨_, ea⟩ := ha
  obtain ⟨_, eb⟩ := hb
  unfold BoolEval
  rw [evalIn, ea, eb]
  rfl

theorem bool_le {env : List Value} {a b : Expr} {x y : Nat}
    (ha : NumEval env a x) (hb : NumEval env b y) :
    BoolEval env (.binary .le a b) (decide (x ≤ y)) := by
  obtain ⟨_, ea⟩ := ha
  obtain ⟨_, eb⟩ := hb
  unfold BoolEval
  rw [evalIn, ea, eb]
  rfl

theorem bool_gt {env : List Value} {a b : Expr} {x y : Nat}
    (ha : NumEval env a x) (hb : NumEval env b y) :
    BoolEval env (.binary .gt a b) (decide (y < x)) := by
  obtain ⟨_, ea⟩ := ha
  obtain ⟨_, eb⟩ := hb
  unfold BoolEval
  rw [evalIn, ea, eb]
  rfl

theorem bool_ge {env : List Value} {a b : Expr} {x y : Nat}
    (ha : NumEval env a x) (hb : NumEval env b y) :
    BoolEval env (.binary .ge a b) (decide (y ≤ x)) := by
  obtain ⟨_, ea⟩ := ha
  obtain ⟨_, eb⟩ := hb
  unfold BoolEval
  rw [evalIn, ea, eb]
  rfl

theorem bool_eq_bool {env : List Value} {a b : Expr} {x y : Bool}
    (ha : BoolEval env a x) (hb : BoolEval env b y) :
    BoolEval env (.binary .eq a b) (decide (x = y)) := by
  unfold BoolEval at *
  rw [evalIn, ha, hb]
  rfl

theorem bool_ne_bool {env : List Value} {a b : Expr} {x y : Bool}
    (ha : BoolEval env a x) (hb : BoolEval env b y) :
    BoolEval env (.binary .ne a b) (decide (x ≠ y)) := by
  unfold BoolEval at *
  rw [evalIn, ha, hb]
  rfl

theorem num_let_num {env : List Value} {val body : Expr} {x y : Nat}
    (hv : NumEval env val x)
    (hb : ∀ h : x < limit, NumEval (.num ⟨x, h⟩ :: env) body y) :
    NumEval env (.letIn val body) y := by
  obtain ⟨hx, ev⟩ := hv
  obtain ⟨hy, eb⟩ := hb hx
  refine ⟨hy, ?_⟩
  rw [evalIn, ev]
  exact eb

theorem num_let_bool {env : List Value} {val body : Expr} {x : Bool} {y : Nat}
    (hv : BoolEval env val x) (hb : NumEval (.boolean x :: env) body y) :
    NumEval env (.letIn val body) y := by
  obtain ⟨hy, eb⟩ := hb
  refine ⟨hy, ?_⟩
  rw [evalIn, hv]
  exact eb

theorem bool_let_num {env : List Value} {val body : Expr} {x : Nat} {y : Bool}
    (hv : NumEval env val x)
    (hb : ∀ h : x < limit, BoolEval (.num ⟨x, h⟩ :: env) body y) :
    BoolEval env (.letIn val body) y := by
  obtain ⟨hx, ev⟩ := hv
  unfold BoolEval
  rw [evalIn, ev]
  exact hb hx

theorem bool_let_bool {env : List Value} {val body : Expr} {x y : Bool}
    (hv : BoolEval env val x) (hb : BoolEval (.boolean x :: env) body y) :
    BoolEval env (.letIn val body) y := by
  unfold BoolEval at *
  rw [evalIn, hv]
  exact hb

theorem num_let_from_eq {env : List Value} {val body : Expr} {v : Value} {y : Nat}
    (hv : evalIn env val = .ok v) (hb : NumEval (v :: env) body y) :
    NumEval env (.letIn val body) y := by
  obtain ⟨hy, eb⟩ := hb
  refine ⟨hy, ?_⟩
  rw [evalIn, hv]
  exact eb

theorem bool_let_from_eq {env : List Value} {val body : Expr} {v : Value} {y : Bool}
    (hv : evalIn env val = .ok v) (hb : BoolEval (v :: env) body y) :
    BoolEval env (.letIn val body) y := by
  unfold BoolEval at *
  rw [evalIn, hv]
  exact hb

theorem num_choose_true {env : List Value} {c yes no : Expr} {n : Nat}
    (hc : BoolEval env c true) (hy : NumEval env yes n) :
    NumEval env (.choose c yes no) n := by
  obtain ⟨hn, ey⟩ := hy
  refine ⟨hn, ?_⟩
  rw [evalIn, hc]
  exact ey

theorem num_choose_false {env : List Value} {c yes no : Expr} {n : Nat}
    (hc : BoolEval env c false) (hn : NumEval env no n) :
    NumEval env (.choose c yes no) n := by
  obtain ⟨hl, en⟩ := hn
  refine ⟨hl, ?_⟩
  rw [evalIn, hc]
  exact en

theorem bool_choose_true {env : List Value} {c yes no : Expr} {b : Bool}
    (hc : BoolEval env c true) (hy : BoolEval env yes b) :
    BoolEval env (.choose c yes no) b := by
  unfold BoolEval at *
  rw [evalIn, hc]
  exact hy

theorem bool_choose_false {env : List Value} {c yes no : Expr} {b : Bool}
    (hc : BoolEval env c false) (hn : BoolEval env no b) :
    BoolEval env (.choose c yes no) b := by
  unfold BoolEval at *
  rw [evalIn, hc]
  exact hn

def SpecNum (env : List SpecValue) (e : Expr) (n : Nat) : Prop :=
  specEval env e = .ok (.num n)
def SpecBool (env : List SpecValue) (e : Expr) (b : Bool) : Prop :=
  specEval env e = .ok (.boolean b)

theorem spec_num_const (env : List SpecValue) (n : Nat) : SpecNum env (.number n) n := rfl
theorem spec_num_var (env : List SpecValue) (i n : Nat)
    (h : env[i]? = some (.num n)) : SpecNum env (.var i) n := by
  unfold SpecNum
  rw [specEval, h]

theorem spec_bool_var (env : List SpecValue) (i : Nat) (b : Bool)
    (h : env[i]? = some (.boolean b)) : SpecBool env (.var i) b := by
  unfold SpecBool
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

theorem spec_div {env : List SpecValue} {a b : Expr} {x y : Nat}
    (ha : SpecNum env a x) (hb : SpecNum env b y) (hnz : y ≠ 0) :
    SpecNum env (.binary .div a b) (x / y) := by
  unfold SpecNum at *
  rw [specEval, ha, hb]
  change (if y = 0 then Except.error Fault.divZero else Except.ok (SpecValue.num (x / y))) = _
  rw [if_neg hnz]

theorem spec_rem {env : List SpecValue} {a b : Expr} {x y : Nat}
    (ha : SpecNum env a x) (hb : SpecNum env b y) (hnz : y ≠ 0) :
    SpecNum env (.binary .rem a b) (x % y) := by
  unfold SpecNum at *
  rw [specEval, ha, hb]
  change (if y = 0 then Except.error Fault.divZero else Except.ok (SpecValue.num (x % y))) = _
  rw [if_neg hnz]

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

theorem spec_ne {env : List SpecValue} {a b : Expr} {x y : Nat}
    (ha : SpecNum env a x) (hb : SpecNum env b y) :
    SpecBool env (.binary .ne a b) (decide (x ≠ y)) := by
  unfold SpecNum at ha hb
  unfold SpecBool
  rw [specEval, ha, hb]
  rfl

theorem spec_eq_bool {env : List SpecValue} {a b : Expr} {x y : Bool}
    (ha : SpecBool env a x) (hb : SpecBool env b y) :
    SpecBool env (.binary .eq a b) (decide (x = y)) := by
  unfold SpecBool at *
  rw [specEval, ha, hb]
  rfl

theorem spec_ne_bool {env : List SpecValue} {a b : Expr} {x y : Bool}
    (ha : SpecBool env a x) (hb : SpecBool env b y) :
    SpecBool env (.binary .ne a b) (decide (x ≠ y)) := by
  unfold SpecBool at *
  rw [specEval, ha, hb]
  rfl

theorem spec_bool_const (env : List SpecValue) (b : Bool) : SpecBool env (.boolean b) b := rfl

theorem spec_not {env : List SpecValue} {a : Expr} {x : Bool}
    (ha : SpecBool env a x) : SpecBool env (.not a) (!x) := by
  unfold SpecBool at *
  rw [specEval, ha]

theorem spec_and {env : List SpecValue} {a b : Expr} {x y : Bool}
    (ha : SpecBool env a x) (hb : SpecBool env b y) :
    SpecBool env (.binary .and a b) (x && y) := by
  unfold SpecBool at *
  cases x
  · rw [specEval, ha]
    rfl
  · rw [specEval, ha, hb]
    cases y <;> rfl

theorem spec_and_false {env : List SpecValue} {a b : Expr}
    (ha : SpecBool env a false) : SpecBool env (.binary .and a b) false := by
  unfold SpecBool at *
  rw [specEval, ha]

theorem spec_and_true {env : List SpecValue} {a b : Expr} {y : Bool}
    (ha : SpecBool env a true) (hb : SpecBool env b y) :
    SpecBool env (.binary .and a b) y := by
  unfold SpecBool at *
  rw [specEval, ha, hb]
  cases y <;> rfl

theorem spec_or {env : List SpecValue} {a b : Expr} {x y : Bool}
    (ha : SpecBool env a x) (hb : SpecBool env b y) :
    SpecBool env (.binary .or a b) (x || y) := by
  unfold SpecBool at *
  cases x
  · rw [specEval, ha, hb]
    cases y <;> rfl
  · rw [specEval, ha]
    rfl

theorem spec_or_true {env : List SpecValue} {a b : Expr}
    (ha : SpecBool env a true) : SpecBool env (.binary .or a b) true := by
  unfold SpecBool at *
  rw [specEval, ha]

theorem spec_or_false {env : List SpecValue} {a b : Expr} {y : Bool}
    (ha : SpecBool env a false) (hb : SpecBool env b y) :
    SpecBool env (.binary .or a b) y := by
  unfold SpecBool at *
  rw [specEval, ha, hb]
  cases y <;> rfl

theorem spec_num_choose_true {env : List SpecValue} {c yes no : Expr} {n : Nat}
    (hc : SpecBool env c true) (hy : SpecNum env yes n) :
    SpecNum env (.choose c yes no) n := by
  unfold SpecBool at hc
  unfold SpecNum at *
  rw [specEval, hc]
  exact hy

theorem spec_num_choose_false {env : List SpecValue} {c yes no : Expr} {n : Nat}
    (hc : SpecBool env c false) (hn : SpecNum env no n) :
    SpecNum env (.choose c yes no) n := by
  unfold SpecBool at hc
  unfold SpecNum at *
  rw [specEval, hc]
  exact hn

theorem spec_bool_choose_true {env : List SpecValue} {c yes no : Expr} {b : Bool}
    (hc : SpecBool env c true) (hy : SpecBool env yes b) :
    SpecBool env (.choose c yes no) b := by
  unfold SpecBool at *
  rw [specEval, hc]
  exact hy

theorem spec_bool_choose_false {env : List SpecValue} {c yes no : Expr} {b : Bool}
    (hc : SpecBool env c false) (hn : SpecBool env no b) :
    SpecBool env (.choose c yes no) b := by
  unfold SpecBool at *
  rw [specEval, hc]
  exact hn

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

theorem or_intro_left {a b : Bool} (ha : a = true) : (a || b) = true := by
  rw [ha]
  rfl

theorem or_intro_right {a b : Bool} (hb : b = true) : (a || b) = true := by
  cases a <;> rw [hb] <;> rfl

theorem or_left_false {a b : Bool} (h : (a || b) = false) : a = false := by
  cases a
  · rfl
  · contradiction

theorem or_right_false {a b : Bool} (h : (a || b) = false) : b = false := by
  cases a
  · exact h
  · contradiction

theorem bool_cases_eq (b : Bool) : b = false ∨ b = true := by
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem bool_not_true {a : Bool} (h : (!a) = true) : a = false := by
  cases a
  · rfl
  · contradiction

theorem bool_not_false {a : Bool} (h : (!a) = false) : a = true := by
  cases a
  · contradiction
  · rfl

theorem nat_pos_of_ne_zero {a : Nat} (h : a ≠ 0) : 1 ≤ a := by
  cases a with
  | zero => exact False.elim (h rfl)
  | succ k => exact Nat.succ_le_succ (Nat.zero_le k)

theorem nat_ne_zero_of_pos {a : Nat} (h : 1 ≤ a) : a ≠ 0 := by
  intro hz
  rw [hz] at h
  cases h

theorem nat_le_of_not_lt : ∀ {a b : Nat}, ¬ (a < b) → b ≤ a
  | _, 0, _ => Nat.zero_le _
  | 0, _ + 1, h => False.elim (h (Nat.zero_lt_succ _))
  | _ + 1, _ + 1, h => Nat.succ_le_succ (nat_le_of_not_lt fun hlt => h (Nat.succ_lt_succ hlt))

theorem nat_lt_of_not_le : ∀ {a b : Nat}, ¬ (b ≤ a) → a < b
  | _, 0, h => False.elim (h (Nat.zero_le _))
  | 0, _ + 1, _ => Nat.zero_lt_succ _
  | _ + 1, _ + 1, h => Nat.succ_lt_succ (nat_lt_of_not_le fun hle => h (Nat.succ_le_succ hle))

theorem nat_succ_sub_succ : ∀ (a b : Nat), (a + 1) - (b + 1) = a - b
  | _, 0 => rfl
  | a, b + 1 => congrArg Nat.pred (nat_succ_sub_succ a b)

theorem nat_sub_add_cancel : ∀ {a b : Nat}, b ≤ a → a - b + b = a
  | _, 0, _ => rfl
  | 0, _ + 1, h => False.elim (Nat.not_succ_le_zero _ h)
  | a + 1, b + 1, h => by
      rw [nat_succ_sub_succ a b]
      exact congrArg Nat.succ (nat_sub_add_cancel (Nat.le_of_succ_le_succ h))

theorem nat_add_sub_cancel : ∀ (a b : Nat), a + b - b = a
  | _, 0 => rfl
  | a, b + 1 => by
      change (a + b + 1) - (b + 1) = a
      rw [nat_succ_sub_succ (a + b) b]
      exact nat_add_sub_cancel a b

theorem nat_succ_add : ∀ (a b : Nat), (a + 1) + b = (a + b) + 1
  | _, 0 => rfl
  | a, b + 1 => congrArg Nat.succ (nat_succ_add a b)

theorem nat_div_go_le (y : Nat) (hy : 0 < y) :
    ∀ (fuel x : Nat) (hx : x < fuel), Nat.div.go y hy fuel x hx ≤ x
  | 0, _, hx => False.elim (Nat.not_lt_zero _ hx)
  | fuel + 1, x, hx => by
      unfold Nat.div.go
      split
      · rename_i hle
        have hrec := nat_div_go_le y hy fuel (x - y) (by
          have h1 : x - y < x := Nat.sub_lt (Nat.lt_of_lt_of_le hy hle) hy
          exact Nat.lt_of_lt_of_le h1 (Nat.le_of_lt_succ hx))
        have hstep : x - y + 1 ≤ x := by
          have h1 : x - y + y = x := nat_sub_add_cancel hle
          have h2 : x - y + 1 ≤ x - y + y := Nat.add_le_add_left hy (x - y)
          rw [h1] at h2
          exact h2
        exact Nat.le_trans (Nat.succ_le_succ hrec) hstep
      · exact Nat.zero_le x

theorem nat_div_go_mul_le (y : Nat) (hy : 0 < y) :
    ∀ (fuel x : Nat) (hx : x < fuel), y * Nat.div.go y hy fuel x hx ≤ x
  | 0, _, hx => False.elim (Nat.not_lt_zero _ hx)
  | fuel + 1, x, hx => by
      unfold Nat.div.go
      split
      · rename_i hle
        have hrec := nat_div_go_mul_le y hy fuel (x - y) (by
          have h1 : x - y < x := Nat.sub_lt (Nat.lt_of_lt_of_le hy hle) hy
          exact Nat.lt_of_lt_of_le h1 (Nat.le_of_lt_succ hx))
        rw [Nat.mul_succ]
        have h2 := Nat.add_le_add_right hrec y
        rw [nat_sub_add_cancel hle] at h2
        exact h2
      · rw [Nat.mul_zero]
        exact Nat.zero_le x

theorem nat_le_div_go_of_mul_le (y : Nat) (hy : 0 < y) :
    ∀ (fuel x : Nat) (hx : x < fuel) (q : Nat), y * q ≤ x → q ≤ Nat.div.go y hy fuel x hx
  | 0, _, hx, _, _ => False.elim (Nat.not_lt_zero _ hx)
  | fuel + 1, _, _, 0, _ => Nat.zero_le _
  | fuel + 1, x, hx, q + 1, hmul => by
      unfold Nat.div.go
      rw [Nat.mul_succ] at hmul
      have hle : y ≤ x := Nat.le_trans (Nat.le_add_left y (y * q)) hmul
      rw [dif_pos hle]
      have hsub : y * q ≤ x - y := by
        have h1 := Nat.sub_le_sub_right hmul y
        rw [nat_add_sub_cancel] at h1
        exact h1
      exact Nat.succ_le_succ (nat_le_div_go_of_mul_le y hy fuel (x - y) (by
        have h1 : x - y < x := Nat.sub_lt (Nat.lt_of_lt_of_le hy hle) hy
        exact Nat.lt_of_lt_of_le h1 (Nat.le_of_lt_succ hx)) q hsub)

theorem nat_div_le_self (a b : Nat) : a / b ≤ a := by
  change Nat.div a b ≤ a
  unfold Nat.div
  split
  · rename_i hy
    exact nat_div_go_le b hy (a + 1) a (Nat.lt_succ_self a)
  · exact Nat.zero_le a

theorem nat_div_le_bound {a a' b b' : Nat} (ha : a ≤ a') (hb : b' ≤ b) (hpos : 1 ≤ b') :
    a / b ≤ a' / b' := by
  have hb' : 0 < b' := Nat.lt_of_lt_of_le Nat.zero_lt_one hpos
  have hb0 : 0 < b := Nat.lt_of_lt_of_le hb' hb
  change Nat.div a b ≤ Nat.div a' b'
  unfold Nat.div
  rw [dif_pos hb0, dif_pos hb']
  have h1 : b' * Nat.div.go b hb0 (a + 1) a (Nat.lt_succ_self a) ≤
            b * Nat.div.go b hb0 (a + 1) a (Nat.lt_succ_self a) :=
    Nat.mul_le_mul_right _ hb
  have h2 : b * Nat.div.go b hb0 (a + 1) a (Nat.lt_succ_self a) ≤ a :=
    nat_div_go_mul_le b hb0 (a + 1) a (Nat.lt_succ_self a)
  exact nat_le_div_go_of_mul_le b' hb' (a' + 1) a' (Nat.lt_succ_self a') _
    (Nat.le_trans (Nat.le_trans h1 h2) ha)

theorem nat_modCore_go_lt (y : Nat) (hy : 0 < y) :
    ∀ (fuel x : Nat) (hx : x < fuel), Nat.modCore.go y hy fuel x hx < y
  | 0, _, hx => False.elim (Nat.not_lt_zero _ hx)
  | fuel + 1, x, hx => by
      unfold Nat.modCore.go
      split
      · rename_i hle
        exact nat_modCore_go_lt y hy fuel (x - y) (by
          have h1 : x - y < x := Nat.sub_lt (Nat.lt_of_lt_of_le hy hle) hy
          exact Nat.lt_of_lt_of_le h1 (Nat.le_of_lt_succ hx))
      · rename_i hnot
        exact nat_lt_of_not_le hnot

theorem nat_mod_lt (a b : Nat) (hb : 0 < b) : a % b < b := by
  change Nat.mod a b < b
  cases a with
  | zero => exact hb
  | succ k =>
      change (if b ≤ k + 1 then Nat.modCore (k + 1) b else k + 1) < b
      split
      · unfold Nat.modCore
        rw [dif_pos hb]
        exact nat_modCore_go_lt b hb (k + 2) (k + 1) (Nat.lt_succ_self (k + 1))
      · rename_i hnot
        exact nat_lt_of_not_le hnot

theorem nat_mod_le_pred {a b b' : Nat} (hpos : 1 ≤ b) (hb : b ≤ b') :
    a % b ≤ b' - 1 := by
  have hlt : a % b < b := nat_mod_lt a b (Nat.lt_of_lt_of_le Nat.zero_lt_one hpos)
  have hle : a % b ≤ b - 1 := Nat.le_pred_of_lt hlt
  exact Nat.le_trans hle (Nat.sub_le_sub_right hb 1)

theorem nat_pred_le_pred : ∀ {a b : Nat}, a ≤ b → Nat.pred a ≤ Nat.pred b
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => False.elim (Nat.not_succ_le_zero _ h)
  | _ + 1, _ + 1, h => Nat.le_of_succ_le_succ h

theorem nat_pred_le : ∀ (a : Nat), Nat.pred a ≤ a
  | 0 => Nat.le_refl 0
  | a + 1 => Nat.le_succ a

theorem nat_sub_le_sub_left : ∀ {y1 y2 : Nat} (x : Nat), y2 ≤ y1 → x - y1 ≤ x - y2
  | 0, 0, _, _ => Nat.le_refl _
  | 0, _ + 1, _, h => False.elim (Nat.not_succ_le_zero _ h)
  | y1 + 1, 0, x, _ =>
      Nat.le_trans (nat_pred_le (x - y1)) (nat_sub_le_sub_left x (Nat.zero_le y1))
  | _ + 1, _ + 1, x, h =>
      nat_pred_le_pred (nat_sub_le_sub_left x (Nat.le_of_succ_le_succ h))

theorem nat_sub_le_sub_bounds {x1 x2 y1 y2 : Nat} (hx : x1 ≤ x2) (hy : y2 ≤ y1) :
    x1 - y1 ≤ x2 - y2 :=
  Nat.le_trans (Nat.sub_le_sub_right hx y1) (nat_sub_le_sub_left x2 hy)

theorem spec_true {env : List SpecValue} {e : Expr} {b : Bool}
    (he : SpecBool env e b) (ht : b = true) : specEval env e = .ok (.boolean true) :=
  he.trans (congrArg (fun x => Except.ok (SpecValue.boolean x)) ht)

-- Structural list helpers for axiom-free type soundness, weakening, and lowering correspondence.
theorem list_append_nil {α : Type} : ∀ (xs : List α), xs ++ [] = xs
  | [] => rfl
  | x :: xs => congrArg (x :: ·) (list_append_nil xs)

theorem list_append_assoc {α : Type} :
    ∀ (xs ys zs : List α), (xs ++ ys) ++ zs = xs ++ (ys ++ zs)
  | [], _, _ => rfl
  | x :: xs, ys, zs => congrArg (x :: ·) (list_append_assoc xs ys zs)

theorem list_map_id_getElem {α : Type} :
    ∀ (xs : List α) (i : Nat) (x : α), xs[i]? = some x → (xs.map id)[i]? = some x
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => h
  | _ :: xs, i + 1, x, h => list_map_id_getElem xs i x h

theorem list_map_getElem_some {α β : Type} (f : α → β) :
    ∀ (xs : List α) (i : Nat) (x : α), xs[i]? = some x → (xs.map f)[i]? = some (f x)
  | [], _, _, h => by cases h
  | x0 :: _, 0, x, h => by
      have hx : x0 = x := Option.some.inj h
      rw [hx]
      rfl
  | _ :: xs, i + 1, x, h => list_map_getElem_some f xs i x h

theorem list_reverseAux_append {α : Type} :
    ∀ (xs acc ys : List α), List.reverseAux xs (acc ++ ys) = List.reverseAux xs acc ++ ys
  | [], _, _ => rfl
  | x :: xs, acc, ys => list_reverseAux_append xs (x :: acc) ys

theorem list_reverse_cons {α : Type} (x : α) (xs : List α) :
    (x :: xs).reverse = xs.reverse ++ [x] :=
  list_reverseAux_append xs [] [x]

theorem list_map_append {α β : Type} (f : α → β) :
    ∀ (xs ys : List α), (xs ++ ys).map f = xs.map f ++ ys.map f
  | [], _ => rfl
  | _ :: xs, ys => congrArg (_ :: ·) (list_map_append f xs ys)

theorem list_map_length {α β : Type} (f : α → β) :
    ∀ (xs : List α), (xs.map f).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (list_map_length f xs)

theorem specValueTy_toSpec (v : Value) : specValueTy (toSpec v) = valueTy v := by
  cases v <;> rfl

theorem map_specValueTy_toSpec :
    ∀ (xs : List Value), (xs.map toSpec).map specValueTy = xs.map valueTy
  | [] => rfl
  | v :: xs => by
      change specValueTy (toSpec v) :: (xs.map toSpec).map specValueTy = valueTy v :: xs.map valueTy
      rw [specValueTy_toSpec v, map_specValueTy_toSpec xs]

theorem getElem_append_of_map_some {α β : Type} (f : α → β) :
    ∀ (xs ys : List α) (i : Nat) (t : β),
      (xs.map f)[i]? = some t → (xs ++ ys)[i]? = xs[i]?
  | [], _, _, _, h => by cases h
  | _ :: _, _, 0, _, _ => rfl
  | _ :: xs, ys, i + 1, t, h => getElem_append_of_map_some f xs ys i t h

theorem getElem_map_some {α β : Type} (f : α → β) :
    ∀ (xs : List α) (i : Nat) (x : α) (t : β),
      (xs.map f)[i]? = some t → xs[i]? = some x → f x = t
  | [], _, _, _, h, _ => by cases h
  | x0 :: _, 0, x, t, h, hx => by
      have hx' : x0 = x := Option.some.inj hx
      have ht' : f x0 = t := Option.some.inj h
      rw [← hx']
      exact ht'
  | _ :: xs, i + 1, x, t, h, hx => getElem_map_some f xs i x t h hx

theorem getElem_append_mid_lt {α : Type} :
    ∀ (pre mid env : List α) (i : Nat),
      i < pre.length → (pre ++ mid ++ env)[i]? = (pre ++ env)[i]?
  | [], _, _, _, h => False.elim (Nat.not_lt_zero _ h)
  | _ :: _, _, _, 0, _ => rfl
  | _ :: pre, mid, env, i + 1, h =>
      getElem_append_mid_lt pre mid env i (Nat.lt_of_succ_lt_succ h)

theorem getElem_append_right {α : Type} :
    ∀ (mid env : List α) (i : Nat), (mid ++ env)[i + mid.length]? = env[i]?
  | [], _, _ => rfl
  | _ :: mid, env, i => getElem_append_right mid env i

theorem getElem_append_mid_ge {α : Type} :
    ∀ (pre mid env : List α) (i : Nat),
      pre.length ≤ i → (pre ++ mid ++ env)[i + mid.length]? = (pre ++ env)[i]?
  | [], mid, env, i, _ => getElem_append_right mid env i
  | _ :: _, _, _, 0, h => False.elim (Nat.not_succ_le_zero _ h)
  | _ :: pre, mid, env, i + 1, h => by
      have h' : pre.length ≤ i := Nat.le_of_succ_le_succ h
      rw [nat_succ_add]
      exact getElem_append_mid_ge pre mid env i h'

theorem checkedNat_type_sound {n : Nat} {v : Value} (he : checkedNat n = .ok v) :
    valueTy v = .num := by
  unfold checkedNat at he
  by_cases h : n < limit
  · rw [dif_pos h] at he
    cases he
    rfl
  · rw [dif_neg h] at he
    cases he

theorem binary_type_sound :
    ∀ {op : Op} {a b v : Value} {ta tb tr : Ty},
      valueTy a = ta → valueTy b = tb →
      opType op ta tb = some tr → binary op a b = .ok v →
      valueTy v = tr
  | .add, .num _, .num _, _, _, _, _, rfl, rfl, hop, he => by
      cases hop; exact checkedNat_type_sound he
  | .sub, .num x, .num y, _, _, _, _, rfl, rfl, hop, he => by
      cases hop
      change (if y.val ≤ x.val then checkedNat (x.val - y.val) else .error .range) = _ at he
      by_cases h : y.val ≤ x.val
      · rw [if_pos h] at he; exact checkedNat_type_sound he
      · rw [if_neg h] at he; cases he
  | .mul, .num _, .num _, _, _, _, _, rfl, rfl, hop, he => by
      cases hop; exact checkedNat_type_sound he
  | .div, .num x, .num y, _, _, _, _, rfl, rfl, hop, he => by
      cases hop
      change (if y.val = 0 then .error .divZero else checkedNat (x.val / y.val)) = _ at he
      by_cases h : y.val = 0
      · rw [if_pos h] at he; cases he
      · rw [if_neg h] at he; exact checkedNat_type_sound he
  | .rem, .num x, .num y, _, _, _, _, rfl, rfl, hop, he => by
      cases hop
      change (if y.val = 0 then .error .divZero else checkedNat (x.val % y.val)) = _ at he
      by_cases h : y.val = 0
      · rw [if_pos h] at he; cases he
      · rw [if_neg h] at he; exact checkedNat_type_sound he
  | .eq, .num _, .num _, _, _, _, _, rfl, rfl, hop, he => by cases hop; cases he; rfl
  | .ne, .num _, .num _, _, _, _, _, rfl, rfl, hop, he => by cases hop; cases he; rfl
  | .lt, .num _, .num _, _, _, _, _, rfl, rfl, hop, he => by cases hop; cases he; rfl
  | .le, .num _, .num _, _, _, _, _, rfl, rfl, hop, he => by cases hop; cases he; rfl
  | .gt, .num _, .num _, _, _, _, _, rfl, rfl, hop, he => by cases hop; cases he; rfl
  | .ge, .num _, .num _, _, _, _, _, rfl, rfl, hop, he => by cases hop; cases he; rfl
  | .eq, .boolean _, .boolean _, _, _, _, _, rfl, rfl, hop, he => by cases hop; cases he; rfl
  | .ne, .boolean _, .boolean _, _, _, _, _, rfl, rfl, hop, he => by cases hop; cases he; rfl
  | .and, .boolean _, .boolean _, _, _, _, _, rfl, rfl, hop, he => by cases hop; cases he; rfl
  | .or, .boolean _, .boolean _, _, _, _, _, rfl, rfl, hop, he => by cases hop; cases he; rfl
  | .and, .num _, .num _, _, _, _, _, rfl, rfl, hop, _ => by cases hop
  | .or, .num _, .num _, _, _, _, _, rfl, rfl, hop, _ => by cases hop
  | .add, .num _, .boolean _, _, _, _, _, rfl, rfl, hop, _ => by cases hop
  | .sub, .num _, .boolean _, _, _, _, _, rfl, rfl, hop, _ => by cases hop
  | .mul, .num _, .boolean _, _, _, _, _, rfl, rfl, hop, _ => by cases hop
  | .div, .num _, .boolean _, _, _, _, _, rfl, rfl, hop, _ => by cases hop
  | .rem, .num _, .boolean _, _, _, _, _, rfl, rfl, hop, _ => by cases hop
  | .eq, .num _, .boolean _, _, _, _, _, rfl, rfl, hop, _ => by cases hop
  | .ne, .num _, .boolean _, _, _, _, _, rfl, rfl, hop, _ => by cases hop
  | .lt, .num _, .boolean _, _, _, _, _, rfl, rfl, hop, _ => by cases hop
  | .le, .num _, .boolean _, _, _, _, _, rfl, rfl, hop, _ => by cases hop
  | .gt, .num _, .boolean _, _, _, _, _, rfl, rfl, hop, _ => by cases hop
  | .ge, .num _, .boolean _, _, _, _, _, rfl, rfl, hop, _ => by cases hop
  | .and, .num _, .boolean _, _, _, _, _, rfl, rfl, hop, _ => by cases hop
  | .or, .num _, .boolean _, _, _, _, _, rfl, rfl, hop, _ => by cases hop
  | .add, .boolean _, .num _, _, _, _, _, rfl, rfl, hop, _ => by cases hop
  | .sub, .boolean _, .num _, _, _, _, _, rfl, rfl, hop, _ => by cases hop
  | .mul, .boolean _, .num _, _, _, _, _, rfl, rfl, hop, _ => by cases hop
  | .div, .boolean _, .num _, _, _, _, _, rfl, rfl, hop, _ => by cases hop
  | .rem, .boolean _, .num _, _, _, _, _, rfl, rfl, hop, _ => by cases hop
  | .eq, .boolean _, .num _, _, _, _, _, rfl, rfl, hop, _ => by cases hop
  | .ne, .boolean _, .num _, _, _, _, _, rfl, rfl, hop, _ => by cases hop
  | .lt, .boolean _, .num _, _, _, _, _, rfl, rfl, hop, _ => by cases hop
  | .le, .boolean _, .num _, _, _, _, _, rfl, rfl, hop, _ => by cases hop
  | .gt, .boolean _, .num _, _, _, _, _, rfl, rfl, hop, _ => by cases hop
  | .ge, .boolean _, .num _, _, _, _, _, rfl, rfl, hop, _ => by cases hop
  | .and, .boolean _, .num _, _, _, _, _, rfl, rfl, hop, _ => by cases hop
  | .or, .boolean _, .num _, _, _, _, _, rfl, rfl, hop, _ => by cases hop
  | .add, .boolean _, .boolean _, _, _, _, _, rfl, rfl, hop, _ => by cases hop
  | .sub, .boolean _, .boolean _, _, _, _, _, rfl, rfl, hop, _ => by cases hop
  | .mul, .boolean _, .boolean _, _, _, _, _, rfl, rfl, hop, _ => by cases hop
  | .div, .boolean _, .boolean _, _, _, _, _, rfl, rfl, hop, _ => by cases hop
  | .rem, .boolean _, .boolean _, _, _, _, _, rfl, rfl, hop, _ => by cases hop
  | .lt, .boolean _, .boolean _, _, _, _, _, rfl, rfl, hop, _ => by cases hop
  | .le, .boolean _, .boolean _, _, _, _, _, rfl, rfl, hop, _ => by cases hop
  | .gt, .boolean _, .boolean _, _, _, _, _, rfl, rfl, hop, _ => by cases hop
  | .ge, .boolean _, .boolean _, _, _, _, _, rfl, rfl, hop, _ => by cases hop

/-- Every successful evaluation of a well-typed core expression produces a value of that type. -/
theorem evalIn_type_sound :
    ∀ (e : Expr) (env : List Value) (t : Ty) (v : Value),
      typeOf (env.map valueTy) e = some t →
      evalIn env e = .ok v →
      valueTy v = t
  | .number n, _, t, v, ht, he => by
      unfold typeOf at ht
      split at ht
      · rename_i hlt
        have ht' : Ty.num = t := Option.some.inj ht
        unfold evalIn checkedNat at he
        rw [dif_pos hlt] at he
        have hv := Except.ok.inj he
        rw [← hv, ← ht']
        rfl
      · cases ht
  | .boolean b, _, t, v, ht, he => by
      have ht' : Ty.boolean = t := Option.some.inj ht
      have hv := Except.ok.inj he
      rw [← hv, ← ht']
      rfl
  | .var i, env, t, v, ht, he => by
      unfold evalIn at he
      cases hx : env[i]? with
      | none => rw [hx] at he; cases he
      | some w =>
          rw [hx] at he
          have hv := Except.ok.inj he
          rw [← hv]
          exact getElem_map_some valueTy env i w t ht hx
  | .not inner, env, t, v, ht, he => by
      unfold typeOf at ht
      split at ht
      · have ht' : Ty.boolean = t := Option.some.inj ht
        unfold evalIn at he
        cases hi : evalIn env inner with
        | error f => rw [hi] at he; cases he
        | ok w =>
            rw [hi] at he
            cases w with
            | num _ => cases he
            | boolean b =>
                have hv := Except.ok.inj he
                rw [← hv, ← ht']
                rfl
      · cases ht
  | .binary op l r, env, t, v, ht, he => by
      unfold typeOf at ht
      cases hl : typeOf (env.map valueTy) l with
      | none => rw [hl] at ht; cases ht
      | some tl =>
          cases hr : typeOf (env.map valueTy) r with
          | none => rw [hl, hr] at ht; cases ht
          | some tr =>
              rw [hl, hr] at ht
              unfold evalIn at he
              cases el : evalIn env l with
              | error f => rw [el] at he; cases he
              | ok va =>
                  rw [el] at he
                  have hta : valueTy va = tl := evalIn_type_sound l env tl va hl el
                  cases op with
                  | and =>
                      cases va with
                      | num _ =>
                          rw [← hta] at ht
                          cases tr <;> cases ht
                      | boolean ba =>
                          cases ba with
                          | false =>
                              have hv := Except.ok.inj he
                              rw [← hta] at ht
                              cases tr <;> cases ht
                              rw [← hv]
                              rfl
                          | true =>
                              cases er : evalIn env r with
                              | error f => rw [er] at he; cases he
                              | ok vb =>
                                  rw [er] at he
                                  have htb := evalIn_type_sound r env tr vb hr er
                                  exact binary_type_sound hta htb ht he
                  | or =>
                      cases va with
                      | num _ =>
                          rw [← hta] at ht
                          cases tr <;> cases ht
                      | boolean ba =>
                          cases ba with
                          | true =>
                              have hv := Except.ok.inj he
                              rw [← hta] at ht
                              cases tr <;> cases ht
                              rw [← hv]
                              rfl
                          | false =>
                              cases er : evalIn env r with
                              | error f => rw [er] at he; cases he
                              | ok vb =>
                                  rw [er] at he
                                  have htb := evalIn_type_sound r env tr vb hr er
                                  exact binary_type_sound hta htb ht he
                  | add | sub | mul | div | rem | eq | ne | lt | le | gt | ge =>
                      cases er : evalIn env r with
                      | error f => rw [er] at he; cases he
                      | ok vb =>
                          rw [er] at he
                          have htb := evalIn_type_sound r env tr vb hr er
                          exact binary_type_sound hta htb ht he
  | .choose c y n, env, t, v, ht, he => by
      unfold typeOf at ht
      split at ht
      · cases hy : typeOf (env.map valueTy) y with
        | none => rw [hy] at ht; cases ht
        | some ty =>
            cases hn : typeOf (env.map valueTy) n with
            | none => rw [hy, hn] at ht; cases ht
            | some tn =>
                rw [hy, hn] at ht
                dsimp only at ht
                split at ht
                · rename_i heq
                  have ht' : ty = t := Option.some.inj ht
                  unfold evalIn at he
                  cases ec : evalIn env c with
                  | error f => rw [ec] at he; cases he
                  | ok vc =>
                      rw [ec] at he
                      cases vc with
                      | num _ => cases he
                      | boolean b =>
                          cases b with
                          | true =>
                              rw [← ht']
                              exact evalIn_type_sound y env ty v hy he
                          | false =>
                              rw [← ht', heq]
                              exact evalIn_type_sound n env tn v hn he
                · cases ht
      · cases ht
  | .letIn val body, env, t, v, ht, he => by
      unfold typeOf at ht
      cases hv : typeOf (env.map valueTy) val with
      | none => rw [hv] at ht; cases ht
      | some tv =>
          rw [hv] at ht
          unfold evalIn at he
          cases ev : evalIn env val with
          | error f => rw [ev] at he; cases he
          | ok w =>
              rw [ev] at he
              have htw : valueTy w = tv := evalIn_type_sound val env tv w hv ev
              have htb : typeOf ((w :: env).map valueTy) body = some t := by
                change typeOf (valueTy w :: env.map valueTy) body = some t
                rw [htw]
                exact ht
              exact evalIn_type_sound body (w :: env) t v htb he
  | .guard pre body post, env, t, v, ht, he => by
      unfold typeOf at ht
      split at ht
      · cases hb : typeOf (env.map valueTy) body with
        | none => rw [hb] at ht; cases ht
        | some tb =>
            rw [hb] at ht
            dsimp only at ht
            split at ht
            · have ht' : tb = t := Option.some.inj ht
              unfold evalIn at he
              cases hp : specEval (env.map toSpec) pre with
              | error _ => rw [hp] at he; cases he
              | ok pv =>
                  rw [hp] at he
                  cases pv with
                  | num _ => cases he
                  | boolean pb =>
                      cases pb with
                      | false => cases he
                      | true =>
                          cases eb : evalIn env body with
                          | error f => rw [eb] at he; cases he
                          | ok w =>
                              rw [eb] at he
                              change (match specEval (toSpec w :: env.map toSpec) post with
                                | Except.ok (SpecValue.boolean true) => Except.ok w
                                | _ => Except.error Fault.contract) = Except.ok v at he
                              cases hq : specEval (toSpec w :: env.map toSpec) post with
                              | error _ => rw [hq] at he; cases he
                              | ok qv =>
                                  rw [hq] at he
                                  cases qv with
                                  | num _ => cases he
                                  | boolean qb =>
                                      cases qb with
                                      | false => cases he
                                      | true =>
                                          have hv := Except.ok.inj he
                                          rw [← hv, ← ht']
                                          exact evalIn_type_sound body env tb w hb eb
            · cases ht
      · cases ht

/-- Environment frame weakening for contract evaluation: trailing caller bindings
    do not affect a contract well-typed in the prefix environment. -/
theorem specEval_env_prefix :
    ∀ (e : Expr) (env1 env2 : List SpecValue) (t : Ty),
      specTypeOf (env1.map specValueTy) e = some t →
      specEval (env1 ++ env2) e = specEval env1 e
  | .number _, _, _, _, _ => rfl
  | .boolean _, _, _, _, _ => rfl
  | .var i, env1, env2, t, ht => by
      unfold specEval
      rw [getElem_append_of_map_some specValueTy env1 env2 i t ht]
  | .letIn _ _, _, _, _, ht => by cases ht
  | .guard _ _ _, _, _, _, ht => by cases ht
  | .not inner, env1, env2, _, ht => by
      unfold specTypeOf at ht
      split at ht
      · rename_i hi
        unfold specEval
        rw [specEval_env_prefix inner env1 env2 .boolean hi]
      · cases ht
  | .binary op l r, env1, env2, _, ht => by
      unfold specTypeOf at ht
      cases hl : specTypeOf (env1.map specValueTy) l with
      | none => rw [hl] at ht; cases ht
      | some tl =>
          cases hr : specTypeOf (env1.map specValueTy) r with
          | none => rw [hl, hr] at ht; cases ht
          | some tr =>
              unfold specEval
              rw [specEval_env_prefix l env1 env2 tl hl,
                  specEval_env_prefix r env1 env2 tr hr]
  | .choose c y n, env1, env2, _, ht => by
      unfold specTypeOf at ht
      split at ht
      · rename_i hc
        cases hy : specTypeOf (env1.map specValueTy) y with
        | none => rw [hy] at ht; cases ht
        | some ty =>
            cases hn : specTypeOf (env1.map specValueTy) n with
            | none => rw [hy, hn] at ht; cases ht
            | some tn =>
                unfold specEval
                rw [specEval_env_prefix c env1 env2 .boolean hc]
                cases specEval env1 c with
                | error _ => rfl
                | ok vc =>
                    cases vc with
                    | num _ => rfl
                    | boolean b =>
                        cases b
                        · exact specEval_env_prefix n env1 env2 tn hn
                        · exact specEval_env_prefix y env1 env2 ty hy
      · cases ht

/-- Environment frame weakening for executable core evaluation: trailing caller
    bindings do not affect an expression well-typed in the prefix environment. -/
theorem evalIn_env_prefix :
    ∀ (e : Expr) (env1 env2 : List Value) (t : Ty),
      typeOf (env1.map valueTy) e = some t →
      evalIn (env1 ++ env2) e = evalIn env1 e
  | .number _, _, _, _, _ => rfl
  | .boolean _, _, _, _, _ => rfl
  | .var i, env1, env2, t, ht => by
      unfold evalIn
      rw [getElem_append_of_map_some valueTy env1 env2 i t ht]
  | .not inner, env1, env2, _, ht => by
      unfold typeOf at ht
      split at ht
      · rename_i hi
        unfold evalIn
        rw [evalIn_env_prefix inner env1 env2 .boolean hi]
      · cases ht
  | .binary op l r, env1, env2, _, ht => by
      unfold typeOf at ht
      cases hl : typeOf (env1.map valueTy) l with
      | none => rw [hl] at ht; cases ht
      | some tl =>
          cases hr : typeOf (env1.map valueTy) r with
          | none => rw [hl, hr] at ht; cases ht
          | some tr =>
              unfold evalIn
              rw [evalIn_env_prefix l env1 env2 tl hl,
                  evalIn_env_prefix r env1 env2 tr hr]
  | .choose c y n, env1, env2, _, ht => by
      unfold typeOf at ht
      split at ht
      · rename_i hc
        cases hy : typeOf (env1.map valueTy) y with
        | none => rw [hy] at ht; cases ht
        | some ty =>
            cases hn : typeOf (env1.map valueTy) n with
            | none => rw [hy, hn] at ht; cases ht
            | some tn =>
                unfold evalIn
                rw [evalIn_env_prefix c env1 env2 .boolean hc]
                cases evalIn env1 c with
                | error _ => rfl
                | ok vc =>
                    cases vc with
                    | num _ => rfl
                    | boolean b =>
                        cases b
                        · exact evalIn_env_prefix n env1 env2 tn hn
                        · exact evalIn_env_prefix y env1 env2 ty hy
      · cases ht
  | .letIn val body, env1, env2, t, ht => by
      unfold typeOf at ht
      cases hv : typeOf (env1.map valueTy) val with
      | none => rw [hv] at ht; cases ht
      | some tv =>
          rw [hv] at ht
          unfold evalIn
          rw [evalIn_env_prefix val env1 env2 tv hv]
          cases ev : evalIn env1 val with
          | error _ => rfl
          | ok w =>
              have htw : valueTy w = tv := evalIn_type_sound val env1 tv w hv ev
              have htb : typeOf ((w :: env1).map valueTy) body = some t := by
                change typeOf (valueTy w :: env1.map valueTy) body = some t
                rw [htw]
                exact ht
              exact evalIn_env_prefix body (w :: env1) env2 t htb
  | .guard pre body post, env1, env2, t, ht => by
      unfold typeOf at ht
      split at ht
      · rename_i hpre
        cases hb : typeOf (env1.map valueTy) body with
        | none => rw [hb] at ht; cases ht
        | some tb =>
            rw [hb] at ht
            dsimp only at ht
            split at ht
            · rename_i hpost
              unfold evalIn
              have hpre' : specTypeOf ((env1.map toSpec).map specValueTy) pre = some .boolean := by
                rw [map_specValueTy_toSpec]
                exact hpre
              rw [list_map_append toSpec env1 env2]
              rw [specEval_env_prefix pre (env1.map toSpec) (env2.map toSpec) .boolean hpre']
              cases specEval (env1.map toSpec) pre with
              | error _ => rfl
              | ok pv =>
                  cases pv with
                  | num _ => rfl
                  | boolean pb =>
                      cases pb with
                      | false => rfl
                      | true =>
                          rw [evalIn_env_prefix body env1 env2 tb hb]
                          cases eb : evalIn env1 body with
                          | error _ => rfl
                          | ok w =>
                              have htw : valueTy w = tb := evalIn_type_sound body env1 tb w hb eb
                              have hpost' :
                                  specTypeOf ((toSpec w :: env1.map toSpec).map specValueTy) post =
                                    some .boolean := by
                                change specTypeOf (specValueTy (toSpec w) :: (env1.map toSpec).map specValueTy) post = some .boolean
                                rw [specValueTy_toSpec, map_specValueTy_toSpec, htw]
                                exact hpost
                              dsimp only
                              have hpostEq := specEval_env_prefix post (toSpec w :: env1.map toSpec) (env2.map toSpec) .boolean hpost'
                              change (match specEval ((toSpec w :: env1.map toSpec) ++ env2.map toSpec) post with
                                | Except.ok (SpecValue.boolean true) => Except.ok w
                                | _ => Except.error Fault.contract) = _
                              rw [hpostEq]
            · cases ht
      · cases ht

/-- Modular contract composition theorem: a caller invokes a verified callee solely
    through its contract (`pre` and `post`) and typing, independent of caller locals. -/
theorem guard_modular
    {pre body post : Expr} {args caller : List Value} {rt : Ty}
    (htBody : typeOf (args.map valueTy) body = some rt)
    (htPre : specTypeOf (args.map valueTy) pre = some .boolean)
    (htPost : specTypeOf (rt :: args.map valueTy) post = some .boolean)
    (hPre : specEval (args.map toSpec) pre = .ok (.boolean true))
    (hSpec : specEval (args.map toSpec) pre = .ok (.boolean true) →
      ∃ v : Value, evalIn args body = .ok v ∧
        specEval (toSpec v :: args.map toSpec) post = .ok (.boolean true)) :
    ∃ v : Value, valueTy v = rt ∧
      evalIn (args ++ caller) (.guard pre body post) = .ok v ∧
      specEval (toSpec v :: args.map toSpec) post = .ok (.boolean true) := by
  obtain ⟨v, hbody, hpost⟩ := hSpec hPre
  have htv : valueTy v = rt := evalIn_type_sound body args rt v htBody hbody
  have htGuard : typeOf (args.map valueTy) (.guard pre body post) = some rt := by
    unfold typeOf
    rw [if_pos htPre, htBody]
    dsimp only
    rw [if_pos htPost]
  refine ⟨v, htv, ?_, hpost⟩
  rw [evalIn_env_prefix (.guard pre body post) args caller rt htGuard]
  unfold evalIn
  rw [hPre]
  dsimp only
  rw [hbody]
  dsimp only
  rw [hpost]

/-- Specialized modular composition for numeric-returning callees. -/
theorem guard_modular_num
    {pre body post : Expr} {args caller : List Value}
    (htBody : typeOf (args.map valueTy) body = some .num)
    (htPre : specTypeOf (args.map valueTy) pre = some .boolean)
    (htPost : specTypeOf (.num :: args.map valueTy) post = some .boolean)
    (hPre : specEval (args.map toSpec) pre = .ok (.boolean true))
    (hSpec : specEval (args.map toSpec) pre = .ok (.boolean true) →
      ∃ n : Fin limit, evalIn args body = .ok (.num n) ∧
        specEval (.num n.val :: args.map toSpec) post = .ok (.boolean true)) :
    ∃ n : Fin limit, NumEval (args ++ caller) (.guard pre body post) n.val ∧
      specEval (.num n.val :: args.map toSpec) post = .ok (.boolean true) := by
  have hWrapped : specEval (args.map toSpec) pre = .ok (.boolean true) →
      ∃ v : Value, evalIn args body = .ok v ∧
        specEval (toSpec v :: args.map toSpec) post = .ok (.boolean true) := by
    intro hp
    obtain ⟨n, h1, h2⟩ := hSpec hp
    exact ⟨.num n, h1, h2⟩
  obtain ⟨v, htv, hev, hpost⟩ := guard_modular htBody htPre htPost hPre hWrapped
  cases v with
  | num n => exact ⟨n, ⟨n.isLt, hev⟩, hpost⟩
  | boolean _ => cases htv

/-- Specialized modular composition for Boolean-returning callees. -/
theorem guard_modular_bool
    {pre body post : Expr} {args caller : List Value}
    (htBody : typeOf (args.map valueTy) body = some .boolean)
    (htPre : specTypeOf (args.map valueTy) pre = some .boolean)
    (htPost : specTypeOf (.boolean :: args.map valueTy) post = some .boolean)
    (hPre : specEval (args.map toSpec) pre = .ok (.boolean true))
    (hSpec : specEval (args.map toSpec) pre = .ok (.boolean true) →
      ∃ b : Bool, evalIn args body = .ok (.boolean b) ∧
        specEval (.boolean b :: args.map toSpec) post = .ok (.boolean true)) :
    ∃ b : Bool, BoolEval (args ++ caller) (.guard pre body post) b ∧
      specEval (.boolean b :: args.map toSpec) post = .ok (.boolean true) := by
  have hWrapped : specEval (args.map toSpec) pre = .ok (.boolean true) →
      ∃ v : Value, evalIn args body = .ok v ∧
        specEval (toSpec v :: args.map toSpec) post = .ok (.boolean true) := by
    intro hp
    obtain ⟨b, h1, h2⟩ := hSpec hp
    exact ⟨.boolean b, h1, h2⟩
  obtain ⟨v, htv, hev, hpost⟩ := guard_modular htBody htPre htPost hPre hWrapped
  cases v with
  | boolean b => exact ⟨b, hev, hpost⟩
  | num _ => cases htv

-- De Bruijn shifting for sound lowering of multi-argument calls into nested letIn chains.
def shiftExpr (delta cutoff : Nat) : Expr → Expr
  | .number n => .number n
  | .boolean b => .boolean b
  | .var i => if i < cutoff then .var i else .var (i + delta)
  | .not e => .not (shiftExpr delta cutoff e)
  | .binary op l r => .binary op (shiftExpr delta cutoff l) (shiftExpr delta cutoff r)
  | .choose c y n =>
      .choose (shiftExpr delta cutoff c) (shiftExpr delta cutoff y) (shiftExpr delta cutoff n)
  | .letIn v b =>
      .letIn (shiftExpr delta cutoff v) (shiftExpr delta (cutoff + 1) b)
  | .guard pre body post =>
      .guard (shiftExpr delta cutoff pre) (shiftExpr delta cutoff body)
        (shiftExpr delta (cutoff + 1) post)

theorem specEval_shift :
    ∀ (e : Expr) (pre mid env : List SpecValue),
      specEval (pre ++ mid ++ env) (shiftExpr mid.length pre.length e) =
      specEval (pre ++ env) e
  | .number _, _, _, _ => rfl
  | .boolean _, _, _, _ => rfl
  | .letIn _ _, _, _, _ => rfl
  | .guard _ _ _, _, _, _ => rfl
  | .var i, pre, mid, env => by
      unfold shiftExpr
      split
      · rename_i hlt
        unfold specEval
        rw [getElem_append_mid_lt pre mid env i hlt]
      · rename_i hge
        unfold specEval
        rw [getElem_append_mid_ge pre mid env i (nat_le_of_not_lt hge)]
  | .not inner, pre, mid, env => by
      unfold shiftExpr specEval
      rw [specEval_shift inner pre mid env]
  | .binary op l r, pre, mid, env => by
      unfold shiftExpr specEval
      rw [specEval_shift l pre mid env, specEval_shift r pre mid env]
  | .choose c y n, pre, mid, env => by
      unfold shiftExpr specEval
      rw [specEval_shift c pre mid env]
      cases specEval (pre ++ env) c with
      | error _ => rfl
      | ok vc =>
          cases vc with
          | num _ => rfl
          | boolean b =>
              cases b
              · exact specEval_shift n pre mid env
              · exact specEval_shift y pre mid env

theorem evalIn_shift :
    ∀ (e : Expr) (pre mid env : List Value),
      evalIn (pre ++ mid ++ env) (shiftExpr mid.length pre.length e) =
      evalIn (pre ++ env) e
  | .number _, _, _, _ => rfl
  | .boolean _, _, _, _ => rfl
  | .var i, pre, mid, env => by
      unfold shiftExpr
      split
      · rename_i hlt
        unfold evalIn
        rw [getElem_append_mid_lt pre mid env i hlt]
      · rename_i hge
        unfold evalIn
        rw [getElem_append_mid_ge pre mid env i (nat_le_of_not_lt hge)]
  | .not inner, pre, mid, env => by
      unfold shiftExpr evalIn
      rw [evalIn_shift inner pre mid env]
  | .binary op l r, pre, mid, env => by
      unfold shiftExpr evalIn
      rw [evalIn_shift l pre mid env, evalIn_shift r pre mid env]
  | .choose c y n, pre, mid, env => by
      unfold shiftExpr evalIn
      rw [evalIn_shift c pre mid env]
      cases evalIn (pre ++ env) c with
      | error _ => rfl
      | ok vc =>
          cases vc with
          | num _ => rfl
          | boolean b =>
              cases b
              · exact evalIn_shift n pre mid env
              · exact evalIn_shift y pre mid env
  | .letIn v b, pre, mid, env => by
      unfold shiftExpr evalIn
      rw [evalIn_shift v pre mid env]
      cases evalIn (pre ++ env) v with
      | error _ => rfl
      | ok w =>
          have hlen : (w :: pre).length = pre.length + 1 := rfl
          rw [← hlen]
          exact evalIn_shift b (w :: pre) mid env
  | .guard p b q, pre, mid, env => by
      unfold shiftExpr evalIn
      rw [list_map_append toSpec (pre ++ mid) env, list_map_append toSpec pre mid,
          list_map_append toSpec pre env]
      have hpreLen : (pre.map toSpec).length = pre.length := list_map_length toSpec pre
      have hmidLen : (mid.map toSpec).length = mid.length := list_map_length toSpec mid
      rw [← hpreLen, ← hmidLen]
      rw [specEval_shift p (pre.map toSpec) (mid.map toSpec) (env.map toSpec)]
      cases specEval (pre.map toSpec ++ env.map toSpec) p with
      | error _ => rfl
      | ok pv =>
          cases pv with
          | num _ => rfl
          | boolean pb =>
              cases pb with
              | false => rfl
              | true =>
                  rw [hpreLen, hmidLen, evalIn_shift b pre mid env]
                  cases evalIn (pre ++ env) b with
                  | error _ => rfl
                  | ok w =>
                      have hqPre : (toSpec w :: pre.map toSpec).length = pre.length + 1 := by
                        change (pre.map toSpec).length + 1 = pre.length + 1
                        rw [hpreLen]
                      dsimp only
                      rw [← hqPre, ← hmidLen]
                      have hqEq := specEval_shift q (toSpec w :: pre.map toSpec) (mid.map toSpec) (env.map toSpec)
                      change (match specEval ((toSpec w :: pre.map toSpec) ++ mid.map toSpec ++ env.map toSpec)
                          (shiftExpr (mid.map toSpec).length (toSpec w :: pre.map toSpec).length q) with
                        | Except.ok (SpecValue.boolean true) => Except.ok w
                        | _ => Except.error Fault.contract) = _
                      rw [hqEq]
                      rfl

theorem num_eval_shift {e : Expr} {mid env : List Value} {n : Nat}
    (h : NumEval env e n) : NumEval (mid ++ env) (shiftExpr mid.length 0 e) n := by
  obtain ⟨hlt, hev⟩ := h
  refine ⟨hlt, ?_⟩
  exact (evalIn_shift e [] mid env).trans hev

theorem bool_eval_shift {e : Expr} {mid env : List Value} {b : Bool}
    (h : BoolEval env e b) : BoolEval (mid ++ env) (shiftExpr mid.length 0 e) b :=
  (evalIn_shift e [] mid env).trans h

theorem specTypeOf_shift :
    ∀ (e : Expr) (pre mid env : List Ty),
      specTypeOf (pre ++ mid ++ env) (shiftExpr mid.length pre.length e) =
      specTypeOf (pre ++ env) e
  | .number _, _, _, _ => rfl
  | .boolean _, _, _, _ => rfl
  | .letIn _ _, _, _, _ => rfl
  | .guard _ _ _, _, _, _ => rfl
  | .var i, pre, mid, env => by
      unfold shiftExpr
      split
      · rename_i hlt
        unfold specTypeOf
        rw [getElem_append_mid_lt pre mid env i hlt]
      · rename_i hge
        unfold specTypeOf
        rw [getElem_append_mid_ge pre mid env i (nat_le_of_not_lt hge)]
  | .not inner, pre, mid, env => by
      unfold shiftExpr specTypeOf
      rw [specTypeOf_shift inner pre mid env]
  | .binary op l r, pre, mid, env => by
      unfold shiftExpr specTypeOf
      rw [specTypeOf_shift l pre mid env, specTypeOf_shift r pre mid env]
  | .choose c y n, pre, mid, env => by
      unfold shiftExpr specTypeOf
      rw [specTypeOf_shift c pre mid env, specTypeOf_shift y pre mid env,
          specTypeOf_shift n pre mid env]

theorem typeOf_shift :
    ∀ (e : Expr) (pre mid env : List Ty),
      typeOf (pre ++ mid ++ env) (shiftExpr mid.length pre.length e) =
      typeOf (pre ++ env) e
  | .number _, _, _, _ => rfl
  | .boolean _, _, _, _ => rfl
  | .var i, pre, mid, env => by
      unfold shiftExpr
      split
      · rename_i hlt
        unfold typeOf
        rw [getElem_append_mid_lt pre mid env i hlt]
      · rename_i hge
        unfold typeOf
        rw [getElem_append_mid_ge pre mid env i (nat_le_of_not_lt hge)]
  | .not inner, pre, mid, env => by
      unfold shiftExpr typeOf
      rw [typeOf_shift inner pre mid env]
  | .binary op l r, pre, mid, env => by
      unfold shiftExpr typeOf
      rw [typeOf_shift l pre mid env, typeOf_shift r pre mid env]
  | .choose c y n, pre, mid, env => by
      unfold shiftExpr typeOf
      rw [typeOf_shift c pre mid env, typeOf_shift y pre mid env, typeOf_shift n pre mid env]
  | .letIn v b, pre, mid, env => by
      unfold shiftExpr typeOf
      rw [typeOf_shift v pre mid env]
      cases typeOf (pre ++ env) v with
      | none => rfl
      | some tv =>
          have hlen : (tv :: pre).length = pre.length + 1 := rfl
          rw [← hlen]
          exact typeOf_shift b (tv :: pre) mid env
  | .guard p b q, pre, mid, env => by
      unfold shiftExpr typeOf
      rw [specTypeOf_shift p pre mid env, typeOf_shift b pre mid env]
      split
      · cases typeOf (pre ++ env) b with
        | none => rfl
        | some tb =>
            dsimp only
            have hlen : (tb :: pre).length = pre.length + 1 := rfl
            rw [← hlen]
            have hqEq := specTypeOf_shift q (tb :: pre) mid env
            change (if specTypeOf ((tb :: pre) ++ mid ++ env) (shiftExpr mid.length (tb :: pre).length q) = some Ty.boolean then some tb else none) = _
            rw [hqEq]
            rfl
      · rfl

theorem specTypeOf_append_prefix :
    ∀ (e : Expr) (env1 env2 : List Ty) (t : Ty),
      specTypeOf env1 e = some t → specTypeOf (env1 ++ env2) e = some t
  | .number _, _, _, _, ht => ht
  | .boolean _, _, _, _, ht => ht
  | .letIn _ _, _, _, _, ht => by cases ht
  | .guard _ _ _, _, _, _, ht => by cases ht
  | .var i, env1, env2, t, ht => by
      unfold specTypeOf at *
      rw [getElem_append_of_map_some id env1 env2 i t (list_map_id_getElem env1 i t ht)]
      exact ht
  | .not inner, env1, env2, _, ht => by
      unfold specTypeOf at *
      split at ht
      · rename_i hi
        rw [if_pos (specTypeOf_append_prefix inner env1 env2 .boolean hi)]
        exact ht
      · cases ht
  | .binary op l r, env1, env2, _, ht => by
      unfold specTypeOf at *
      cases hl : specTypeOf env1 l with
      | none => rw [hl] at ht; cases ht
      | some tl =>
          cases hr : specTypeOf env1 r with
          | none => rw [hl, hr] at ht; cases ht
          | some tr =>
              rw [hl, hr] at ht
              rw [specTypeOf_append_prefix l env1 env2 tl hl,
                  specTypeOf_append_prefix r env1 env2 tr hr]
              exact ht
  | .choose c y n, env1, env2, _, ht => by
      unfold specTypeOf at *
      split at ht
      · rename_i hc
        cases hy : specTypeOf env1 y with
        | none => rw [hy] at ht; cases ht
        | some ty =>
            cases hn : specTypeOf env1 n with
            | none => rw [hy, hn] at ht; cases ht
            | some tn =>
                rw [hy, hn] at ht
                rw [if_pos (specTypeOf_append_prefix c env1 env2 .boolean hc),
                    specTypeOf_append_prefix y env1 env2 ty hy,
                    specTypeOf_append_prefix n env1 env2 tn hn]
                exact ht
      · cases ht

theorem typeOf_append_prefix :
    ∀ (e : Expr) (env1 env2 : List Ty) (t : Ty),
      typeOf env1 e = some t → typeOf (env1 ++ env2) e = some t
  | .number _, _, _, _, ht => ht
  | .boolean _, _, _, _, ht => ht
  | .var i, env1, env2, t, ht => by
      unfold typeOf at *
      rw [getElem_append_of_map_some id env1 env2 i t (list_map_id_getElem env1 i t ht)]
      exact ht
  | .not inner, env1, env2, _, ht => by
      unfold typeOf at *
      split at ht
      · rename_i hi
        rw [if_pos (typeOf_append_prefix inner env1 env2 .boolean hi)]
        exact ht
      · cases ht
  | .binary op l r, env1, env2, _, ht => by
      unfold typeOf at *
      cases hl : typeOf env1 l with
      | none => rw [hl] at ht; cases ht
      | some tl =>
          cases hr : typeOf env1 r with
          | none => rw [hl, hr] at ht; cases ht
          | some tr =>
              rw [hl, hr] at ht
              rw [typeOf_append_prefix l env1 env2 tl hl,
                  typeOf_append_prefix r env1 env2 tr hr]
              exact ht
  | .choose c y n, env1, env2, _, ht => by
      unfold typeOf at *
      split at ht
      · rename_i hc
        cases hy : typeOf env1 y with
        | none => rw [hy] at ht; cases ht
        | some ty =>
            cases hn : typeOf env1 n with
            | none => rw [hy, hn] at ht; cases ht
            | some tn =>
                rw [hy, hn] at ht
                rw [if_pos (typeOf_append_prefix c env1 env2 .boolean hc),
                    typeOf_append_prefix y env1 env2 ty hy,
                    typeOf_append_prefix n env1 env2 tn hn]
                exact ht
      · cases ht
  | .letIn v b, env1, env2, t, ht => by
      unfold typeOf at *
      cases hv : typeOf env1 v with
      | none => rw [hv] at ht; cases ht
      | some tv =>
          rw [hv] at ht
          rw [typeOf_append_prefix v env1 env2 tv hv]
          exact typeOf_append_prefix b (tv :: env1) env2 t ht
  | .guard p b q, env1, env2, t, ht => by
      unfold typeOf at *
      split at ht
      · rename_i hp
        cases hb : typeOf env1 b with
        | none => rw [hb] at ht; cases ht
        | some tb =>
            rw [hb] at ht
            dsimp only at ht
            split at ht
            · rename_i hq
              have hq' : specTypeOf (tb :: (env1 ++ env2)) q = some .boolean :=
                specTypeOf_append_prefix q (tb :: env1) env2 .boolean hq
              rw [if_pos (specTypeOf_append_prefix p env1 env2 .boolean hp),
                  typeOf_append_prefix b env1 env2 tb hb]
              dsimp only
              rw [if_pos hq']
              exact ht
            · cases ht
      · cases ht

-- ============================================================================
-- Canonical Typed IR (acyclic topological function tables) and formal lowering
-- correspondence to Core.Expr.
-- ============================================================================

inductive IrExpr where
  | number (n : Nat)
  | boolean (b : Bool)
  | var (index : Nat)
  | not (e : IrExpr)
  | binary (op : Op) (left right : IrExpr)
  | choose (cond yes no : IrExpr)
  | letIn (value body : IrExpr)
  | call (callee : Nat) (args : List IrExpr)

structure IrFunc where
  params : List Ty
  result : Ty
  pre : Expr
  post : Expr
  body : IrExpr

abbrev IrProgram := List IrFunc

mutual
  def irTypeOf (sigs : List (List Ty × Ty)) (env : List Ty) : IrExpr → Option Ty
    | .number n => if n < limit then some .num else none
    | .boolean _ => some .boolean
    | .var i => env[i]?
    | .not e => if irTypeOf sigs env e = some .boolean then some .boolean else none
    | .binary op l r =>
        match irTypeOf sigs env l, irTypeOf sigs env r with
        | some x, some y => opType op x y
        | _, _ => none
    | .choose c y n =>
        if irTypeOf sigs env c = some .boolean then
          match irTypeOf sigs env y, irTypeOf sigs env n with
          | some ty, some tn => if ty = tn then some ty else none
          | _, _ => none
        else none
    | .letIn v b =>
        match irTypeOf sigs env v with
        | some tv => irTypeOf sigs (tv :: env) b
        | none => none
    | .call callee args =>
        match sigs[callee]? with
        | none => none
        | some (pts, rt) =>
            if irArgsTyped sigs env args pts then some rt else none

  def irArgsTyped (sigs : List (List Ty × Ty)) (env : List Ty) :
      List IrExpr → List Ty → Bool
    | [], [] => true
    | a :: as, t :: ts =>
        decide (irTypeOf sigs env a = some t) && irArgsTyped sigs env as ts
    | _, _ => false
end

def irCheckFunc (sigs : List (List Ty × Ty)) (f : IrFunc) : Bool :=
  decide (specTypeOf f.params.reverse f.pre = some .boolean) &&
  decide (specTypeOf (f.result :: f.params.reverse) f.post = some .boolean) &&
  decide (irTypeOf sigs f.params.reverse f.body = some f.result)

def irCheckProgramAux (sigs : List (List Ty × Ty)) : List IrFunc → Bool
  | [] => true
  | f :: rest =>
      irCheckFunc sigs f && irCheckProgramAux (sigs ++ [(f.params, f.result)]) rest

/-- Independent Lean validator for canonical topologically ordered typed IR. -/
def irCheckProgram (prog : IrProgram) : Bool :=
  irCheckProgramAux [] prog

-- Direct reference evaluation on canonical typed IR (structurally terminating by
-- topological callee table construction; no fuel needed).
mutual
  def irEvalExpr (calleeEvals : List (List Value → Except Fault Value))
      (env : List Value) : IrExpr → Except Fault Value
    | .number n => checkedNat n
    | .boolean b => .ok (.boolean b)
    | .var i => match env[i]? with | some v => .ok v | none => .error .type
    | .not e =>
        match irEvalExpr calleeEvals env e with
        | .error f => .error f
        | .ok (.boolean b) => .ok (.boolean (!b))
        | .ok (.num _) => .error .type
    | .binary op l r =>
        match irEvalExpr calleeEvals env l with
        | .error f => .error f
        | .ok a =>
            match op, a with
            | .and, .boolean false => .ok (.boolean false)
            | .or, .boolean true => .ok (.boolean true)
            | _, _ =>
                match irEvalExpr calleeEvals env r with
                | .error f => .error f
                | .ok b => binary op a b
    | .choose c y n =>
        match irEvalExpr calleeEvals env c with
        | .error f => .error f
        | .ok (.boolean true) => irEvalExpr calleeEvals env y
        | .ok (.boolean false) => irEvalExpr calleeEvals env n
        | .ok (.num _) => .error .type
    | .letIn v b =>
        match irEvalExpr calleeEvals env v with
        | .error f => .error f
        | .ok w => irEvalExpr calleeEvals (w :: env) b
    | .call callee args =>
        match calleeEvals[callee]? with
        | none => .error .type
        | some fnEval =>
            match irEvalArgs calleeEvals env args [] with
            | .error f => .error f
            | .ok revArgs => fnEval revArgs

  def irEvalArgs (calleeEvals : List (List Value → Except Fault Value))
      (env : List Value) : List IrExpr → List Value → Except Fault (List Value)
    | [], acc => .ok acc
    | a :: rest, acc =>
        match irEvalExpr calleeEvals env a with
        | .error f => .error f
        | .ok v => irEvalArgs calleeEvals env rest (v :: acc)
end

def irEvalFunc (calleeEvals : List (List Value → Except Fault Value))
    (f : IrFunc) (revArgs : List Value) : Except Fault Value :=
  match specEval (revArgs.map toSpec) f.pre with
  | .ok (.boolean true) =>
      match irEvalExpr calleeEvals revArgs f.body with
      | .error flt => .error flt
      | .ok v =>
          match specEval (toSpec v :: revArgs.map toSpec) f.post with
          | .ok (.boolean true) => .ok v
          | _ => .error .contract
  | _ => .error .contract

def irBuildEvalsAux (acc : List (List Value → Except Fault Value)) :
    List IrFunc → List (List Value → Except Fault Value)
  | [] => acc
  | f :: rest => irBuildEvalsAux (acc ++ [irEvalFunc acc f]) rest

def irEvalProgram (prog : IrProgram) (funcIdx : Nat) (revArgs : List Value) :
    Except Fault Value :=
  match (irBuildEvalsAux [] prog)[funcIdx]? with
  | some fnEval => fnEval revArgs
  | none => .error .type

-- Formal lowering from canonical typed IR to Core.Expr using shifted letIn chains
-- and explicit call guards.
def wrapCallArgs (offset : Nat) : List Expr → Expr → Expr
  | [], target => target
  | a :: rest, target =>
      .letIn (shiftExpr offset 0 a) (wrapCallArgs (offset + 1) rest target)

mutual
  def irLowerExpr (lowered : List (Expr × Expr × Expr)) : IrExpr → Option Expr
    | .number n => some (.number n)
    | .boolean b => some (.boolean b)
    | .var i => some (.var i)
    | .not e => do return .not (← irLowerExpr lowered e)
    | .binary op l r => do
        return .binary op (← irLowerExpr lowered l) (← irLowerExpr lowered r)
    | .choose c y n => do
        return .choose (← irLowerExpr lowered c) (← irLowerExpr lowered y)
          (← irLowerExpr lowered n)
    | .letIn v b => do
        return .letIn (← irLowerExpr lowered v) (← irLowerExpr lowered b)
    | .call callee args =>
        match lowered[callee]? with
        | none => none
        | some (pre, body, post) => do
            let loweredArgs ← irLowerArgs lowered args
            return wrapCallArgs 0 loweredArgs (.guard pre body post)

  def irLowerArgs (lowered : List (Expr × Expr × Expr)) :
      List IrExpr → Option (List Expr)
    | [] => some []
    | a :: rest => do
        let ca ← irLowerExpr lowered a
        let crest ← irLowerArgs lowered rest
        return ca :: crest
end

def irLowerProgramAux (acc : List (Expr × Expr × Expr)) :
    List IrFunc → Option (List (Expr × Expr × Expr))
  | [] => some acc
  | f :: rest => do
      let body ← irLowerExpr acc f.body
      irLowerProgramAux (acc ++ [(f.pre, body, f.post)]) rest

/-- Canonical IR-to-core lowering producing `(pre, body, post)` for every function. -/
def irLowerProgram (prog : IrProgram) : Option (List (Expr × Expr × Expr)) :=
  irLowerProgramAux [] prog

-- Lowering soundness invariants relating earlier signatures, direct IR evaluators,
-- and lowered Core.Expr guards.
def LoweredEntryValid (sig : List Ty × Ty) (fnEval : List Value → Except Fault Value)
    (entry : Expr × Expr × Expr) : Prop :=
  let (pts, rt) := sig
  let (pre, body, post) := entry
  specTypeOf pts.reverse pre = some .boolean ∧
  typeOf pts.reverse body = some rt ∧
  specTypeOf (rt :: pts.reverse) post = some .boolean ∧
  ∀ revArgs : List Value, revArgs.map valueTy = pts.reverse →
    evalIn revArgs (.guard pre body post) = fnEval revArgs

def LoweredTableValid (sigs : List (List Ty × Ty))
    (evals : List (List Value → Except Fault Value))
    (lowered : List (Expr × Expr × Expr)) : Prop :=
  sigs.length = evals.length ∧
  sigs.length = lowered.length ∧
  ∀ (i : Nat) sig fnEval entry,
    sigs[i]? = some sig →
    evals[i]? = some fnEval →
    lowered[i]? = some entry →
    LoweredEntryValid sig fnEval entry

theorem getElem_none_of_ge {α : Type} :
    ∀ (xs : List α) (i : Nat), xs.length ≤ i → xs[i]? = none
  | [], _, _ => rfl
  | _ :: _, 0, h => False.elim (Nat.not_succ_le_zero _ h)
  | _ :: xs, i + 1, h => getElem_none_of_ge xs i (Nat.le_of_succ_le_succ h)

theorem getElem_some_of_lt {α : Type} :
    ∀ (xs : List α) (i : Nat), i < xs.length → ∃ x, xs[i]? = some x
  | [], _, h => False.elim (Nat.not_lt_zero _ h)
  | x :: _, 0, _ => ⟨x, rfl⟩
  | _ :: xs, i + 1, h => getElem_some_of_lt xs i (Nat.lt_of_succ_lt_succ h)

theorem lt_length_of_getElem_some {α : Type} :
    ∀ (xs : List α) (i : Nat) (x : α), xs[i]? = some x → i < xs.length
  | [], _, _, h => by cases h
  | _ :: _, 0, _, _ => Nat.zero_lt_succ _
  | _ :: xs, i + 1, x, h => Nat.succ_lt_succ (lt_length_of_getElem_some xs i x h)

theorem getElem_append_single_lt {α : Type} :
    ∀ (xs : List α) (y : α) (i : Nat), i < xs.length → (xs ++ [y])[i]? = xs[i]?
  | [], _, _, h => False.elim (Nat.not_lt_zero _ h)
  | _ :: _, _, 0, _ => rfl
  | _ :: xs, y, i + 1, h => getElem_append_single_lt xs y i (Nat.lt_of_succ_lt_succ h)

theorem getElem_append_single_eq {α : Type} :
    ∀ (xs : List α) (y : α), (xs ++ [y])[xs.length]? = some y
  | [], _ => rfl
  | _ :: xs, y => getElem_append_single_eq xs y

theorem length_append_single {α : Type} :
    ∀ (xs : List α) (y : α), (xs ++ [y]).length = xs.length + 1
  | [], _ => rfl
  | _ :: xs, y => congrArg Nat.succ (length_append_single xs y)

theorem wrapCallArgs_typeOf :
    ∀ (args : List Expr) (argTys accTys env : List Ty) (target : Expr) (rt : Ty),
      (∀ (a : Expr) (t : Ty), (a, t) ∈ args.zip argTys → typeOf env a = some t) →
      args.length = argTys.length →
      typeOf (argTys.reverse ++ accTys ++ env) target = some rt →
      typeOf (accTys ++ env) (wrapCallArgs accTys.length args target) = some rt
  | [], [], accTys, env, target, rt, _, _, ht => ht
  | [], _ :: _, _, _, _, _, _, hlen, _ => by cases hlen
  | _ :: _, [], _, _, _, _, _, hlen, _ => by cases hlen
  | a :: rest, t :: ts, accTys, env, target, rt, hargs, hlen, ht => by
      unfold wrapCallArgs typeOf
      have ha : typeOf env a = some t := hargs a t (List.Mem.head _)
      have haShift : typeOf (accTys ++ env) (shiftExpr accTys.length 0 a) = some t := by
        have h := typeOf_shift a [] accTys env
        change typeOf (accTys ++ env) (shiftExpr accTys.length 0 a) = typeOf env a at h
        rw [h]
        exact ha
      rw [haShift]
      have hlen' : rest.length = ts.length := Nat.succ.inj hlen
      have hargs' : ∀ (a' : Expr) (t' : Ty), (a', t') ∈ rest.zip ts → typeOf env a' = some t' :=
        fun a' t' hmem => hargs a' t' (List.Mem.tail _ hmem)
      rw [list_reverse_cons t ts, list_append_assoc ts.reverse [t] accTys] at ht
      change typeOf (ts.reverse ++ (t :: accTys) ++ env) target = some rt at ht
      have haccLen : (t :: accTys).length = accTys.length + 1 := rfl
      rw [← haccLen]
      exact wrapCallArgs_typeOf rest ts (t :: accTys) env target rt hargs' hlen' ht

mutual
  theorem ir_lower_type_sound
      (sigs : List (List Ty × Ty))
      (evals : List (List Value → Except Fault Value))
      (lowered : List (Expr × Expr × Expr))
      (htab : LoweredTableValid sigs evals lowered) :
      ∀ (e : IrExpr) (env : List Ty) (t : Ty) (ce : Expr),
        irTypeOf sigs env e = some t →
        irLowerExpr lowered e = some ce →
        typeOf env ce = some t
    | .number n, _, _, ce, ht, hl => by
        have hce : Expr.number n = ce := Option.some.inj hl
        rw [← hce]
        exact ht
    | .boolean b, _, _, ce, ht, hl => by
        have hce : Expr.boolean b = ce := Option.some.inj hl
        rw [← hce]
        exact ht
    | .var i, _, _, ce, ht, hl => by
        have hce : Expr.var i = ce := Option.some.inj hl
        rw [← hce]
        exact ht
    | .not inner, env, _, ce, ht, hl => by
        unfold irTypeOf at ht
        split at ht
        · rename_i hi
          unfold irLowerExpr at hl
          cases hli : irLowerExpr lowered inner with
          | none => rw [hli] at hl; cases hl
          | some ci =>
              rw [hli] at hl
              have hce : Expr.not ci = ce := Option.some.inj hl
              rw [← hce]
              unfold typeOf
              rw [if_pos (ir_lower_type_sound sigs evals lowered htab inner env .boolean ci hi hli)]
              exact ht
        · cases ht
    | .binary op l r, env, _, ce, ht, hl => by
        unfold irTypeOf at ht
        cases htl : irTypeOf sigs env l with
        | none => rw [htl] at ht; cases ht
        | some tl =>
            cases htr : irTypeOf sigs env r with
            | none => rw [htl, htr] at ht; cases ht
            | some tr =>
                rw [htl, htr] at ht
                unfold irLowerExpr at hl
                cases hll : irLowerExpr lowered l with
                | none => rw [hll] at hl; cases hl
                | some cl =>
                    cases hlr : irLowerExpr lowered r with
                    | none => rw [hll, hlr] at hl; cases hl
                    | some cr =>
                        rw [hll, hlr] at hl
                        have hce : Expr.binary op cl cr = ce := Option.some.inj hl
                        rw [← hce]
                        unfold typeOf
                        rw [ir_lower_type_sound sigs evals lowered htab l env tl cl htl hll,
                            ir_lower_type_sound sigs evals lowered htab r env tr cr htr hlr]
                        exact ht
    | .choose c y n, env, _, ce, ht, hl => by
        unfold irTypeOf at ht
        split at ht
        · rename_i htc
          cases hty : irTypeOf sigs env y with
          | none => rw [hty] at ht; cases ht
          | some ty =>
              cases htn : irTypeOf sigs env n with
              | none => rw [hty, htn] at ht; cases ht
              | some tn =>
                  rw [hty, htn] at ht
                  unfold irLowerExpr at hl
                  cases hlc : irLowerExpr lowered c with
                  | none => rw [hlc] at hl; cases hl
                  | some cc =>
                      cases hly : irLowerExpr lowered y with
                      | none => rw [hlc, hly] at hl; cases hl
                      | some cy =>
                          cases hln : irLowerExpr lowered n with
                          | none => rw [hlc, hly, hln] at hl; cases hl
                          | some cn =>
                              rw [hlc, hly, hln] at hl
                              have hce : Expr.choose cc cy cn = ce := Option.some.inj hl
                              rw [← hce]
                              unfold typeOf
                              rw [if_pos (ir_lower_type_sound sigs evals lowered htab c env .boolean cc htc hlc),
                                  ir_lower_type_sound sigs evals lowered htab y env ty cy hty hly,
                                  ir_lower_type_sound sigs evals lowered htab n env tn cn htn hln]
                              exact ht
        · cases ht
    | .letIn v b, env, t, ce, ht, hl => by
        unfold irTypeOf at ht
        cases htv : irTypeOf sigs env v with
        | none => rw [htv] at ht; cases ht
        | some tv =>
            rw [htv] at ht
            unfold irLowerExpr at hl
            cases hlv : irLowerExpr lowered v with
            | none => rw [hlv] at hl; cases hl
            | some cv =>
                cases hlb : irLowerExpr lowered b with
                | none => rw [hlv, hlb] at hl; cases hl
                | some cb =>
                    rw [hlv, hlb] at hl
                    have hce : Expr.letIn cv cb = ce := Option.some.inj hl
                    rw [← hce]
                    unfold typeOf
                    rw [ir_lower_type_sound sigs evals lowered htab v env tv cv htv hlv]
                    exact ir_lower_type_sound sigs evals lowered htab b (tv :: env) t cb ht hlb
    | .call callee args, env, t, ce, ht, hl => by
        unfold irTypeOf at ht
        cases hsig : sigs[callee]? with
        | none => rw [hsig] at ht; cases ht
        | some sig =>
            rcases sig with ⟨pts, rt⟩
            rw [hsig] at ht
            dsimp only at ht
            split at ht
            · rename_i hargs
              have hrt : rt = t := Option.some.inj ht
              unfold irLowerExpr at hl
              cases hlow : lowered[callee]? with
              | none => rw [hlow] at hl; cases hl
              | some entry =>
                  rcases entry with ⟨pre, body, post⟩
                  rw [hlow] at hl
                  dsimp only at hl
                  cases hlarg : irLowerArgs lowered args with
                  | none => rw [hlarg] at hl; cases hl
                  | some cargs =>
                      rw [hlarg] at hl
                      have hce : wrapCallArgs 0 cargs (.guard pre body post) = ce :=
                        Option.some.inj hl
                      rw [← hce, ← hrt]
                      have hlt : callee < sigs.length := lt_length_of_getElem_some sigs callee _ hsig
                      rw [htab.1] at hlt
                      obtain ⟨fnEval, hev⟩ := getElem_some_of_lt evals callee hlt
                      have hval := htab.2.2 callee (pts, rt) fnEval (pre, body, post) hsig hev hlow
                      have htGuard : typeOf pts.reverse (.guard pre body post) = some rt := by
                        unfold typeOf
                        rw [if_pos hval.1, hval.2.1]
                        dsimp only
                        rw [if_pos hval.2.2.1]
                      have htGuardWeak : typeOf (pts.reverse ++ [] ++ env) (.guard pre body post) = some rt := by
                        rw [list_append_nil pts.reverse]
                        exact typeOf_append_prefix (.guard pre body post) pts.reverse env rt htGuard
                      have hArgsRes :=
                        ir_lower_args_type_sound sigs evals lowered htab args env pts cargs hargs hlarg
                      exact wrapCallArgs_typeOf cargs pts [] env (.guard pre body post) rt hArgsRes.2 hArgsRes.1 htGuardWeak
            · cases ht

  theorem ir_lower_args_type_sound
      (sigs : List (List Ty × Ty))
      (evals : List (List Value → Except Fault Value))
      (lowered : List (Expr × Expr × Expr))
      (htab : LoweredTableValid sigs evals lowered) :
      ∀ (args : List IrExpr) (env : List Ty) (pts : List Ty) (cargs : List Expr),
        irArgsTyped sigs env args pts = true →
        irLowerArgs lowered args = some cargs →
        cargs.length = pts.length ∧
        ∀ (a : Expr) (t : Ty), (a, t) ∈ cargs.zip pts → typeOf env a = some t
    | [], _, [], cargs, _, hl => by
        have hc : [] = cargs := Option.some.inj hl
        rw [← hc]
        exact ⟨rfl, fun _ _ h => by cases h⟩
    | [], _, _ :: _, _, ht, _ => by cases ht
    | _ :: _, _, [], _, ht, _ => by cases ht
    | a :: rest, env, ty :: tys, cargs, ht, hl => by
        unfold irArgsTyped at ht
        have hta : irTypeOf sigs env a = some ty := of_decide_eq_true (and_left ht)
        have htr : irArgsTyped sigs env rest tys = true := and_right ht
        unfold irLowerArgs at hl
        cases hca : irLowerExpr lowered a with
        | none => rw [hca] at hl; cases hl
        | some ca =>
            cases hcr : irLowerArgs lowered rest with
            | none => rw [hca, hcr] at hl; cases hl
            | some crest =>
                rw [hca, hcr] at hl
                have hc : ca :: crest = cargs := Option.some.inj hl
                rw [← hc]
                have h1 := ir_lower_type_sound sigs evals lowered htab a env ty ca hta hca
                have h2 := ir_lower_args_type_sound sigs evals lowered htab rest env tys crest htr hcr
                refine ⟨congrArg Nat.succ h2.1, ?_⟩
                intro x tx hmem
                cases hmem with
                | head => exact h1
                | tail _ htail => exact h2.2 x tx htail
end

theorem wrapCallArgs_eval
    (calleeEvals : List (List Value → Except Fault Value))
    (env : List Value) (target : Expr)
    (fnEval : List Value → Except Fault Value) :
    ∀ (args : List IrExpr) (cargs : List Expr) (acc : List Value) (pts : List Ty),
      (∀ (a : IrExpr) (ca : Expr) (t : Ty),
        (a, ca, t) ∈ args.zip (cargs.zip pts) →
        evalIn env ca = irEvalExpr calleeEvals env a ∧
        ∀ v, evalIn env ca = .ok v → valueTy v = t) →
      args.length = cargs.length →
      cargs.length = pts.length →
      (∀ revArgs : List Value, revArgs.map valueTy = pts.reverse ++ acc.map valueTy →
        evalIn (revArgs ++ env) target = fnEval revArgs) →
      evalIn (acc ++ env) (wrapCallArgs acc.length cargs target) =
        match irEvalArgs calleeEvals env args acc with
        | .error f => .error f
        | .ok revArgs => fnEval revArgs
  | [], [], acc, [], _, _, _, htarget => by
      unfold wrapCallArgs irEvalArgs
      exact htarget acc rfl
  | [], [], _, _ :: _, _, _, h2, _ => by cases h2
  | [], _ :: _, _, _, _, h1, _, _ => by cases h1
  | _ :: _, [], _, _, _, h1, _, _ => by cases h1
  | _ :: _, _ :: _, _, [], _, _, h2, _ => by cases h2
  | a :: rest, ca :: crest, acc, ty :: tys, hmatch, h1, h2, htarget => by
      unfold wrapCallArgs evalIn irEvalArgs
      have hhead := hmatch a ca ty (List.Mem.head _)
      have hshift : evalIn (acc ++ env) (shiftExpr acc.length 0 ca) = evalIn env ca := by
        have h := evalIn_shift ca [] acc env
        exact h
      rw [hshift, hhead.1]
      cases hev : irEvalExpr calleeEvals env a with
      | error f => rfl
      | ok v =>
          have htv : valueTy v = ty := hhead.2 v (hhead.1.trans hev)
          have haccLen : (v :: acc).length = acc.length + 1 := rfl
          rw [← haccLen]
          have hmatch' : ∀ (a' : IrExpr) (ca' : Expr) (t' : Ty),
              (a', ca', t') ∈ rest.zip (crest.zip tys) →
              evalIn env ca' = irEvalExpr calleeEvals env a' ∧
              ∀ w, evalIn env ca' = .ok w → valueTy w = t' :=
            fun a' ca' t' hm => hmatch a' ca' t' (List.Mem.tail _ hm)
          have htarget' : ∀ revArgs : List Value,
              revArgs.map valueTy = tys.reverse ++ (v :: acc).map valueTy →
              evalIn (revArgs ++ env) target = fnEval revArgs := by
            intro revArgs hty
            apply htarget revArgs
            rw [list_reverse_cons ty tys, ← htv, list_append_assoc tys.reverse [valueTy v] (acc.map valueTy)]
            exact hty
          exact wrapCallArgs_eval calleeEvals env target fnEval rest crest (v :: acc) tys
            hmatch' (Nat.succ.inj h1) (Nat.succ.inj h2) htarget'

mutual
  theorem ir_lower_eval_correct
      (sigs : List (List Ty × Ty))
      (evals : List (List Value → Except Fault Value))
      (lowered : List (Expr × Expr × Expr))
      (htab : LoweredTableValid sigs evals lowered) :
      ∀ (e : IrExpr) (env : List Value) (t : Ty) (ce : Expr),
        irTypeOf sigs (env.map valueTy) e = some t →
        irLowerExpr lowered e = some ce →
        evalIn env ce = irEvalExpr evals env e
    | .number n, _, _, ce, _, hl => by
        have hce : Expr.number n = ce := Option.some.inj hl
        rw [← hce]
        rfl
    | .boolean b, _, _, ce, _, hl => by
        have hce : Expr.boolean b = ce := Option.some.inj hl
        rw [← hce]
        rfl
    | .var i, _, _, ce, _, hl => by
        have hce : Expr.var i = ce := Option.some.inj hl
        rw [← hce]
        rfl
    | .not inner, env, _, ce, ht, hl => by
        unfold irTypeOf at ht
        split at ht
        · rename_i hi
          unfold irLowerExpr at hl
          cases hli : irLowerExpr lowered inner with
          | none => rw [hli] at hl; cases hl
          | some ci =>
              rw [hli] at hl
              have hce : Expr.not ci = ce := Option.some.inj hl
              rw [← hce]
              unfold evalIn irEvalExpr
              rw [ir_lower_eval_correct sigs evals lowered htab inner env .boolean ci hi hli]
        · cases ht
    | .binary op l r, env, _, ce, ht, hl => by
        unfold irTypeOf at ht
        cases htl : irTypeOf sigs (env.map valueTy) l with
        | none => rw [htl] at ht; cases ht
        | some tl =>
            cases htr : irTypeOf sigs (env.map valueTy) r with
            | none => rw [htl, htr] at ht; cases ht
            | some tr =>
                unfold irLowerExpr at hl
                cases hll : irLowerExpr lowered l with
                | none => rw [hll] at hl; cases hl
                | some cl =>
                    cases hlr : irLowerExpr lowered r with
                    | none => rw [hll, hlr] at hl; cases hl
                    | some cr =>
                        rw [hll, hlr] at hl
                        have hce : Expr.binary op cl cr = ce := Option.some.inj hl
                        rw [← hce]
                        unfold evalIn irEvalExpr
                        rw [ir_lower_eval_correct sigs evals lowered htab l env tl cl htl hll,
                            ir_lower_eval_correct sigs evals lowered htab r env tr cr htr hlr]
    | .choose c y n, env, _, ce, ht, hl => by
        unfold irTypeOf at ht
        split at ht
        · rename_i htc
          cases hty : irTypeOf sigs (env.map valueTy) y with
          | none => rw [hty] at ht; cases ht
          | some ty =>
              cases htn : irTypeOf sigs (env.map valueTy) n with
              | none => rw [hty, htn] at ht; cases ht
              | some tn =>
                  unfold irLowerExpr at hl
                  cases hlc : irLowerExpr lowered c with
                  | none => rw [hlc] at hl; cases hl
                  | some cc =>
                      cases hly : irLowerExpr lowered y with
                      | none => rw [hlc, hly] at hl; cases hl
                      | some cy =>
                          cases hln : irLowerExpr lowered n with
                          | none => rw [hlc, hly, hln] at hl; cases hl
                          | some cn =>
                              rw [hlc, hly, hln] at hl
                              have hce : Expr.choose cc cy cn = ce := Option.some.inj hl
                              rw [← hce]
                              unfold evalIn irEvalExpr
                              rw [ir_lower_eval_correct sigs evals lowered htab c env .boolean cc htc hlc]
                              cases irEvalExpr evals env c with
                              | error _ => rfl
                              | ok vc =>
                                  cases vc with
                                  | num _ => rfl
                                  | boolean b =>
                                      cases b
                                      · exact ir_lower_eval_correct sigs evals lowered htab n env tn cn htn hln
                                      · exact ir_lower_eval_correct sigs evals lowered htab y env ty cy hty hly
        · cases ht
    | .letIn v b, env, t, ce, ht, hl => by
        unfold irTypeOf at ht
        cases htv : irTypeOf sigs (env.map valueTy) v with
        | none => rw [htv] at ht; cases ht
        | some tv =>
            rw [htv] at ht
            unfold irLowerExpr at hl
            cases hlv : irLowerExpr lowered v with
            | none => rw [hlv] at hl; cases hl
            | some cv =>
                cases hlb : irLowerExpr lowered b with
                | none => rw [hlv, hlb] at hl; cases hl
                | some cb =>
                    rw [hlv, hlb] at hl
                    have hce : Expr.letIn cv cb = ce := Option.some.inj hl
                    rw [← hce]
                    unfold evalIn irEvalExpr
                    have hvEq := ir_lower_eval_correct sigs evals lowered htab v env tv cv htv hlv
                    have hcvTy := ir_lower_type_sound sigs evals lowered htab v (env.map valueTy) tv cv htv hlv
                    rw [hvEq]
                    cases hev : irEvalExpr evals env v with
                    | error _ => rfl
                    | ok w =>
                        have htw : valueTy w = tv := evalIn_type_sound cv env tv w hcvTy (hvEq.trans hev)
                        have htb : irTypeOf sigs ((w :: env).map valueTy) b = some t := by
                          change irTypeOf sigs (valueTy w :: env.map valueTy) b = some t
                          rw [htw]
                          exact ht
                        exact ir_lower_eval_correct sigs evals lowered htab b (w :: env) t cb htb hlb
    | .call callee args, env, _, ce, ht, hl => by
        unfold irTypeOf at ht
        cases hsig : sigs[callee]? with
        | none => rw [hsig] at ht; cases ht
        | some sig =>
            rcases sig with ⟨pts, rt⟩
            rw [hsig] at ht
            dsimp only at ht
            split at ht
            · rename_i hargs
              unfold irLowerExpr at hl
              cases hlow : lowered[callee]? with
              | none => rw [hlow] at hl; cases hl
              | some entry =>
                  rcases entry with ⟨pre, body, post⟩
                  rw [hlow] at hl
                  dsimp only at hl
                  cases hlarg : irLowerArgs lowered args with
                  | none => rw [hlarg] at hl; cases hl
                  | some cargs =>
                      rw [hlarg] at hl
                      have hce : wrapCallArgs 0 cargs (.guard pre body post) = ce :=
                        Option.some.inj hl
                      rw [← hce]
                      have hlt : callee < sigs.length := lt_length_of_getElem_some sigs callee _ hsig
                      rw [htab.1] at hlt
                      obtain ⟨fnEval, hev⟩ := getElem_some_of_lt evals callee hlt
                      have hval := htab.2.2 callee (pts, rt) fnEval (pre, body, post) hsig hev hlow
                      unfold irEvalExpr
                      rw [hev]
                      dsimp only
                      have hArgsMatch :=
                        ir_lower_args_eval_correct sigs evals lowered htab args env pts cargs hargs hlarg
                      have htarget : ∀ revArgs : List Value,
                          revArgs.map valueTy = pts.reverse ++ ([] : List Value).map valueTy →
                          evalIn (revArgs ++ env) (.guard pre body post) = fnEval revArgs := by
                        intro revArgs hrevTy
                        have hrevTy' : revArgs.map valueTy = pts.reverse := by
                          change revArgs.map valueTy = pts.reverse ++ [] at hrevTy
                          rw [list_append_nil pts.reverse] at hrevTy
                          exact hrevTy
                        have htGuard : typeOf (revArgs.map valueTy) (.guard pre body post) = some rt := by
                          rw [hrevTy']
                          unfold typeOf
                          rw [if_pos hval.1, hval.2.1]
                          dsimp only
                          rw [if_pos hval.2.2.1]
                        rw [evalIn_env_prefix (.guard pre body post) revArgs env rt htGuard]
                        exact hval.2.2.2 revArgs hrevTy'
                      exact wrapCallArgs_eval evals env (.guard pre body post) fnEval
                        args cargs [] pts hArgsMatch.2.2 hArgsMatch.1 hArgsMatch.2.1 htarget
            · cases ht

  theorem ir_lower_args_eval_correct
      (sigs : List (List Ty × Ty))
      (evals : List (List Value → Except Fault Value))
      (lowered : List (Expr × Expr × Expr))
      (htab : LoweredTableValid sigs evals lowered) :
      ∀ (args : List IrExpr) (env : List Value) (pts : List Ty) (cargs : List Expr),
        irArgsTyped sigs (env.map valueTy) args pts = true →
        irLowerArgs lowered args = some cargs →
        args.length = cargs.length ∧
        cargs.length = pts.length ∧
        ∀ (a : IrExpr) (ca : Expr) (t : Ty),
          (a, ca, t) ∈ args.zip (cargs.zip pts) →
          evalIn env ca = irEvalExpr evals env a ∧
          ∀ v, evalIn env ca = .ok v → valueTy v = t
    | [], _, [], cargs, _, hl => by
        have hc : [] = cargs := Option.some.inj hl
        rw [← hc]
        exact ⟨rfl, rfl, fun _ _ _ h => by cases h⟩
    | [], _, _ :: _, _, ht, _ => by cases ht
    | _ :: _, _, [], _, ht, _ => by cases ht
    | a :: rest, env, ty :: tys, cargs, ht, hl => by
        unfold irArgsTyped at ht
        have hta : irTypeOf sigs (env.map valueTy) a = some ty := of_decide_eq_true (and_left ht)
        have htr : irArgsTyped sigs (env.map valueTy) rest tys = true := and_right ht
        unfold irLowerArgs at hl
        cases hca : irLowerExpr lowered a with
        | none => rw [hca] at hl; cases hl
        | some ca =>
            cases hcr : irLowerArgs lowered rest with
            | none => rw [hca, hcr] at hl; cases hl
            | some crest =>
                rw [hca, hcr] at hl
                have hc : ca :: crest = cargs := Option.some.inj hl
                rw [← hc]
                have hEval := ir_lower_eval_correct sigs evals lowered htab a env ty ca hta hca
                have hTy := ir_lower_type_sound sigs evals lowered htab a (env.map valueTy) ty ca hta hca
                have hRest := ir_lower_args_eval_correct sigs evals lowered htab rest env tys crest htr hcr
                refine ⟨congrArg Nat.succ hRest.1, congrArg Nat.succ hRest.2.1, ?_⟩
                intro x cx tx hmem
                cases hmem with
                | head =>
                    exact ⟨hEval, fun v hv => evalIn_type_sound ca env ty v hTy hv⟩
                | tail _ htail =>
                    exact hRest.2.2 x cx tx htail
end

theorem ir_lower_program_aux_correct :
    ∀ (rest : List IrFunc)
      (sigs : List (List Ty × Ty))
      (evals : List (List Value → Except Fault Value))
      (lowered : List (Expr × Expr × Expr))
      (finalLowered : List (Expr × Expr × Expr)),
      LoweredTableValid sigs evals lowered →
      irCheckProgramAux sigs rest = true →
      irLowerProgramAux lowered rest = some finalLowered →
      LoweredTableValid
        (sigs ++ rest.map (fun f => (f.params, f.result)))
        (irBuildEvalsAux evals rest)
        finalLowered
  | [], sigs, evals, lowered, finalLowered, htab, _, hlow => by
      have hfin : lowered = finalLowered := Option.some.inj hlow
      rw [← hfin]
      unfold irBuildEvalsAux
      dsimp only [List.map]
      rw [list_append_nil sigs]
      exact htab
  | f :: rest, sigs, evals, lowered, finalLowered, htab, hchk, hlow => by
      unfold irCheckProgramAux at hchk
      have hfChk : irCheckFunc sigs f = true := and_left hchk
      have hrestChk : irCheckProgramAux (sigs ++ [(f.params, f.result)]) rest = true :=
        and_right hchk
      unfold irCheckFunc at hfChk
      have hfPrePost := and_left hfChk
      have hfBodyTy : irTypeOf sigs f.params.reverse f.body = some f.result :=
        of_decide_eq_true (and_right hfChk)
      have hfPreTy : specTypeOf f.params.reverse f.pre = some .boolean :=
        of_decide_eq_true (and_left hfPrePost)
      have hfPostTy : specTypeOf (f.result :: f.params.reverse) f.post = some .boolean :=
        of_decide_eq_true (and_right hfPrePost)
      unfold irLowerProgramAux at hlow
      cases hlb : irLowerExpr lowered f.body with
      | none => rw [hlb] at hlow; cases hlow
      | some cbody =>
          rw [hlb] at hlow
          have hcbodyTy : typeOf f.params.reverse cbody = some f.result :=
            ir_lower_type_sound sigs evals lowered htab f.body f.params.reverse f.result cbody hfBodyTy hlb
          have hNewEntry : LoweredEntryValid (f.params, f.result) (irEvalFunc evals f) (f.pre, cbody, f.post) := by
            refine ⟨hfPreTy, hcbodyTy, hfPostTy, ?_⟩
            intro revArgs hrevTy
            unfold evalIn irEvalFunc
            cases specEval (revArgs.map toSpec) f.pre with
            | error _ => rfl
            | ok pv =>
                cases pv with
                | num _ => rfl
                | boolean pb =>
                    cases pb with
                    | false => rfl
                    | true =>
                        have hfBodyTy' : irTypeOf sigs (revArgs.map valueTy) f.body = some f.result := by
                          rw [hrevTy]
                          exact hfBodyTy
                        rw [ir_lower_eval_correct sigs evals lowered htab f.body revArgs f.result cbody hfBodyTy' hlb]
          have hNextTab : LoweredTableValid
              (sigs ++ [(f.params, f.result)])
              (evals ++ [irEvalFunc evals f])
              (lowered ++ [(f.pre, cbody, f.post)]) := by
            refine ⟨?_, ?_, ?_⟩
            · rw [length_append_single, length_append_single, htab.1]
            · rw [length_append_single, length_append_single, htab.2.1]
            · intro i sig fnEval entry hs he hl
              have hiLt : i < sigs.length + 1 := by
                have h := lt_length_of_getElem_some _ i _ hs
                rw [length_append_single] at h
                exact h
              cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hiLt) with
              | inl hlt =>
                  have hltE : i < evals.length := by rw [← htab.1]; exact hlt
                  have hltL : i < lowered.length := by rw [← htab.2.1]; exact hlt
                  rw [getElem_append_single_lt sigs _ i hlt] at hs
                  rw [getElem_append_single_lt evals _ i hltE] at he
                  rw [getElem_append_single_lt lowered _ i hltL] at hl
                  exact htab.2.2 i sig fnEval entry hs he hl
              | inr heq =>
                  rw [heq] at hs he hl
                  rw [getElem_append_single_eq sigs _] at hs
                  rw [htab.1, getElem_append_single_eq evals _] at he
                  rw [htab.2.1, getElem_append_single_eq lowered _] at hl
                  cases hs
                  cases he
                  cases hl
                  exact hNewEntry
          have hRes :=
            ir_lower_program_aux_correct rest
              (sigs ++ [(f.params, f.result)])
              (evals ++ [irEvalFunc evals f])
              (lowered ++ [(f.pre, cbody, f.post)])
              finalLowered hNextTab hrestChk hlow
          rw [list_append_assoc sigs [(f.params, f.result)] (rest.map (fun g => (g.params, g.result)))] at hRes
          exact hRes

/-- Formal IR-to-core lowering correspondence theorem: for any valid canonical
    typed IR program `prog`, lowering every function into Core `Expr.guard` produces
    well-typed expressions whose `Core.evalIn` outcome equals `irEvalProgram` on
    every well-typed argument tuple (both values and faults). -/
theorem ir_lower_program_correct (prog : IrProgram)
    (lowered : List (Expr × Expr × Expr))
    (hchk : irCheckProgram prog = true)
    (hlow : irLowerProgram prog = some lowered) :
    ∀ (i : Nat) (f : IrFunc) (pre body post : Expr),
      prog[i]? = some f →
      lowered[i]? = some (pre, body, post) →
      specTypeOf f.params.reverse pre = some .boolean ∧
      typeOf f.params.reverse body = some f.result ∧
      specTypeOf (f.result :: f.params.reverse) post = some .boolean ∧
      ∀ (revArgs : List Value), revArgs.map valueTy = f.params.reverse →
        evalIn revArgs (.guard pre body post) = irEvalProgram prog i revArgs := by
  have hEmpty : LoweredTableValid [] [] [] := ⟨rfl, rfl, fun _ _ _ _ h => by cases h⟩
  have hAll := ir_lower_program_aux_correct prog [] [] [] lowered hEmpty hchk hlow
  dsimp only [List.nil_append] at hAll
  intro i f pre body post hf hl
  have hsig : (prog.map (fun g => (g.params, g.result)))[i]? = some (f.params, f.result) :=
    list_map_getElem_some (fun g => (g.params, g.result)) prog i f hf
  have hlt : i < (prog.map (fun g => (g.params, g.result))).length :=
    lt_length_of_getElem_some _ i _ hsig
  rw [hAll.1] at hlt
  obtain ⟨fnEval, hev⟩ := getElem_some_of_lt (irBuildEvalsAux [] prog) i hlt
  have hEntry := hAll.2.2 i (f.params, f.result) fnEval (pre, body, post) hsig hev hl
  refine ⟨hEntry.1, hEntry.2.1, hEntry.2.2.1, ?_⟩
  intro revArgs hrevTy
  unfold irEvalProgram
  rw [hev]
  exact hEntry.2.2.2 revArgs hrevTy

/-- Direct canonical typed IR evaluation is deterministic. -/
theorem ir_eval_deterministic {prog : IrProgram} {i : Nat} {args : List Value}
    {a b : Except Fault Value}
    (ha : irEvalProgram prog i args = a) (hb : irEvalProgram prog i args = b) :
    a = b :=
  ha.symm.trans hb

/-- Direct canonical typed IR evaluation is structurally total (terminating with
    a value or explicit fault on every acyclic IR module). -/
theorem ir_eval_total_outcome (prog : IrProgram) (i : Nat) (args : List Value) :
    ∃ a : Except Fault Value, irEvalProgram prog i args = a :=
  ⟨irEvalProgram prog i args, rfl⟩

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
#print axioms evalIn_type_sound
#print axioms specEval_env_prefix
#print axioms evalIn_env_prefix
#print axioms guard_modular
#print axioms nat_div_le_bound
#print axioms nat_mod_le_pred
#print axioms nat_sub_le_sub_bounds
#print axioms ir_eval_deterministic
#print axioms ir_eval_total_outcome
#print axioms ir_lower_program_correct

end Niyam
