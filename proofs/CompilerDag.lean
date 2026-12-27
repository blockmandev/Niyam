-- Append after Core.lean and Runtime.lean. Exact typed scalar dependency IR.
namespace NiyamCompilerDag
open Niyam

inductive Kind where
  | input (index : Nat) (ty : Ty)
  | num (value : Nat)
  | boolean (value : Bool)
  | neg (arg : Nat)
  | binary (op : Op) (left right : Nat)

structure Node where
  kind : Kind
  ty : Ty
  -- Ordered failure/effect predecessor, separate from pure data operands.
  effect : Option Nat

structure State where
  nodes : List Node
  stack : List Nat
  lastFault : Option Nat

structure Graph where
  nodes : List Node
  output : Nat

def fallible : Op → Bool
  | .add | .sub | .mul | .div | .rem => true
  | _ => false

def eager : Op → Bool
  | .and | .or => false
  | _ => true

def refs : Kind → List Nat
  | .neg a => [a]
  | .binary _ a b => [a,b]
  | _ => []

def dependencies (n : Node) : List Nat :=
  refs n.kind ++ (match n.effect with | some i => [i] | none => [])

def earlier (rank : Nat) : List Nat → Bool
  | [] => true
  | i :: rest => if i < rank then earlier rank rest else false

theorem earlier_sound (rank i : Nat) (xs : List Nat)
    (h : earlier rank xs = true) (hm : i ∈ xs) : i < rank := by
  induction xs with
  | nil => cases hm
  | cons x xs ih =>
    change (if x < rank then earlier rank xs else false) = true at h
    by_cases hx : x < rank
    · rw [if_pos hx] at h
      cases hm with
      | head => exact hx
      | tail _ ht => exact ih h ht
    · rw [if_neg hx] at h
      contradiction

-- An SSA scalar read never consumes or mutates its unique producing slot.
-- Only earlier indices may be used; every successful output is fresh.
def emit (s : State) (kind : Kind) (ty : Ty) (fault : Bool) : State :=
  let id := s.nodes.length
  { nodes := s.nodes ++ [⟨kind, ty, if fault then s.lastFault else none⟩]
    stack := id :: s.stack
    lastFault := if fault then some id else s.lastFault }

-- Axiom-free list facts: extending the store preserves each earlier
-- immutable read and creates exactly one new separately indexed slot.
theorem append_preserves {α : Type} (xs : List α) (v : α) (i : Nat)
    (hi : i < xs.length) : (xs ++ [v])[i]? = xs[i]? := by
  induction xs generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero _ hi)
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ hi)

theorem append_fresh {α : Type} (xs : List α) (v : α) :
    (xs ++ [v])[xs.length]? = some v := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

theorem emit_preserves (s : State) (k : Kind) (t : Ty) (fault : Bool)
    (i : Nat) (hi : i < s.nodes.length) :
    (emit s k t fault).nodes[i]? = s.nodes[i]? :=
  append_preserves s.nodes _ i hi

theorem emit_fresh (s : State) (k : Kind) (t : Ty) (fault : Bool) :
    (emit s k t fault).nodes[s.nodes.length]? =
      some ⟨k,t,if fault then s.lastFault else none⟩ :=
  append_fresh s.nodes _

theorem emit_fault_order (s : State) (k : Kind) (t : Ty) :
    (emit s k t true).lastFault = some s.nodes.length := rfl

def inputState (params : List Ty) : State :=
  params.foldl (fun s ty => emit s (.input s.nodes.length ty) ty false) ⟨[],[],none⟩

def nodeTy (s : State) (id : Nat) : Option Ty :=
  (s.nodes[id]?).map (·.ty)

def compileCode : NiyamRuntime.Code → State → Option State
  | .num n, s => if n < limit then some (emit s (.num n) .num false) else none
  | .boolean b, s => some (emit s (.boolean b) .boolean false)
  | .load depth, s => do
     let id ← s.stack[depth]?
     some {s with stack := id :: s.stack}
  | .not, s => match s.stack with
     | a :: rest => if nodeTy s a = some .boolean then
         some (emit {s with stack := rest} (.neg a) .boolean false) else none
     | _ => none
  | .binary op, s => match s.stack with
     | b :: a :: rest => do
       if !eager op then none else do
         let ta ← nodeTy s a
         let tb ← nodeTy s b
         let ty ← opType op ta tb
         some (emit {s with stack := rest} (.binary op a b) ty (fallible op))
     | _ => none
  | .dropBelow n, s => match s.stack with
     | a :: rest => if n ≤ rest.length then some {s with stack := a :: rest.drop n} else none
     | _ => none
  | .seq a b, s => do compileCode b (← compileCode a s)
  | .branch _ _, _ => none

def compile (params : List Ty) (result : Ty) (code : NiyamRuntime.Code) : Option Graph := do
  let s ← compileCode code (inputState params)
  match s.stack with
  | out :: rest => if rest = (inputState params).stack ∧ nodeTy s out = some result then
       some ⟨s.nodes,out⟩ else none
  | _ => none

-- Independent forward audit of the serialized graph, not the stack compiler.
def auditType (params prev : List Ty) (k : Kind) : Option Ty :=
  match k with
  | .input i t => if prev.length = i ∧ params[i]? = some t then some t else none
  | .num n => if n < limit then some .num else none
  | .boolean _ => some .boolean
  | .neg a => if prev[a]? = some .boolean then some .boolean else none
  | .binary op a b => do
     if !eager op then none else do
       let ta ← prev[a]?
       let tb ← prev[b]?
       opType op ta tb

def isFault (k : Kind) : Bool := match k with
  | .binary op _ _ => fallible op
  | _ => false

def isInput (k : Kind) : Bool := match k with
  | .input _ _ => true
  | _ => false

def auditNodes (params : List Ty) : List Node → List Ty → Option Nat → Option (List Ty)
  | [], prev, _ => some prev
  | node :: rest, prev, last =>
    let rank := prev.length
    if earlier rank (dependencies node) &&
        (isInput node.kind == decide (rank < params.length)) &&
        decide (auditType params prev node.kind = some node.ty) &&
        decide (node.effect = if isFault node.kind then last else none) then
      auditNodes params rest (prev ++ [node.ty]) (if isFault node.kind then some rank else last)
    else none

def audit (params : List Ty) (result : Ty) (graph : Graph) : Bool :=
  match auditNodes params graph.nodes [] none with
  | some tys => decide (params.length ≤ tys.length ∧ tys[graph.output]? = some result)
  | none => false

-- The audit's local rank test implies every data/effect edge points backward
-- to an allocated, immutable scalar slot. No heap alias authority exists.
theorem audited_dependency (rank i : Nat) (node : Node)
    (h : earlier rank (dependencies node) = true) (hm : i ∈ dependencies node) :
    i < rank := earlier_sound rank i _ h hm

theorem earlier_no_self (rank : Nat) (node : Node)
    (h : earlier rank (dependencies node) = true) :
    ¬ rank ∈ dependencies node := by
  intro hm
  exact Nat.lt_irrefl _ (audited_dependency rank rank node h hm)

def read (vs : List Value) (i : Nat) : Except Fault Value :=
  match vs[i]? with | some v => .ok v | none => .error .type

def step (inputs vs : List Value) (k : Kind) : Except Fault Value :=
  match k with
  | .input i _ => read inputs i
  | .num n => checkedNat n
  | .boolean b => .ok (.boolean b)
  | .neg a => match read vs a with
    | .ok (.boolean b) => .ok (.boolean (!b))
    | .ok _ => .error .type
    | .error f => .error f
  | .binary op a b => do binary op (← read vs a) (← read vs b)

def runNodes (inputs : List Value) : List Node → List Value → Except Fault (List Value)
  | [], vs => .ok vs
  | n :: rest, vs => do
     let v ← step inputs vs n.kind
     runNodes inputs rest (vs ++ [v])

def run (g : Graph) (inputs : List Value) : Except Fault Value := do
  read (← runNodes inputs g.nodes []) g.output

-- Success or failure is exactly one result in the reference graph model.
theorem deterministic (g : Graph) (inputs : List Value) (x y : Except Fault Value)
    (hx : run g inputs = x) (hy : run g inputs = y) : x=y :=
  hx.symm ▸ hy

#print axioms append_preserves
#print axioms append_fresh
#print axioms emit_preserves
#print axioms emit_fresh
#print axioms emit_fault_order
#print axioms earlier_sound
#print axioms audited_dependency
#print axioms earlier_no_self
#print axioms deterministic
end NiyamCompilerDag
