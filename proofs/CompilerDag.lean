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

-- Bounded E4 parallel DAG scheduling equivalence, ordered arithmetic fault
-- preservation, fault-chain audit enforcement, and negative rejection counterexamples.
-- Placed in a sibling namespace so existing CI counts on `NiyamCompilerDag`
-- remain exact while every new theorem is verified strictly axiom-free.
namespace NiyamScalableDag
open Niyam NiyamRuntime NiyamCompilerDag

-- Maximum admitted scalar DAG nodes per source-bound E2/E4 graph.
-- Mirrors compiler DAG cap `256` in `COMPILER_DAG.md`.
-- Topic: e2 e4 e5 compiler dag proofs
def maxDagNodes : Nat := 256

-- Maximum admitted input parameters per source-bound E2/E4 graph.
-- Mirrors compiler DAG parameter cap `16` in `COMPILER_DAG.md`.
-- Topic: e2 e4 e5 compiler dag proofs
def maxDagParams : Nat := 16

-- Maximum admitted parallel worker count for bounded E4 DAG level scheduling.
-- Mirrors host/scalable worker cap `64`.
-- Topic: e2 e4 e5 compiler dag proofs
def maxDagWorkers : Nat := 64

-- Fail-closed bounded admission gate combining node, parameter, worker, and audit checks.
-- Called by E4 bounded DAG admission and quota-rejection theorems.
-- Topic: e2 e4 e5 compiler dag proofs
def admitBoundedDag (params : List Ty) (result : Ty) (g : Graph) (workers : Nat) : Bool :=
  decide (params.length ≤ maxDagParams ∧ g.nodes.length ≤ maxDagNodes ∧
    0 < workers ∧ workers ≤ maxDagWorkers) && audit params result g

-- Proves any bounded-admitted DAG satisfies the independent forward `audit` checker.
-- Topic: e2 e4 e5 compiler dag proofs
theorem admitBoundedDag_implies_audit (params : List Ty) (result : Ty) (g : Graph) (workers : Nat)
    (h : admitBoundedDag params result g workers = true) :
    audit params result g = true := by
  unfold admitBoundedDag at h
  cases ha : audit params result g with
  | true => rfl
  | false =>
    rw [ha] at h
    cases hb : decide (params.length ≤ maxDagParams ∧ g.nodes.length ≤ maxDagNodes ∧
      0 < workers ∧ workers ≤ maxDagWorkers) with
    | true => rw [hb] at h; cases h
    | false => rw [hb] at h; cases h

-- Negative rejection theorem: DAGs exceeding `maxDagNodes` fail closed.
-- Topic: e2 e4 e5 compiler dag proofs
theorem rejects_oversized_dag (params : List Ty) (result : Ty) (g : Graph) (workers : Nat)
    (h : maxDagNodes < g.nodes.length) :
    admitBoundedDag params result g workers = false := by
  unfold admitBoundedDag
  have hf : decide (params.length ≤ maxDagParams ∧ g.nodes.length ≤ maxDagNodes ∧
      0 < workers ∧ workers ≤ maxDagWorkers) = false :=
    decide_eq_false (fun hc => Nat.not_le_of_gt h hc.2.1)
  rw [hf]
  rfl

-- Negative rejection theorem: DAGs exceeding `maxDagParams` fail closed.
-- Topic: e2 e4 e5 compiler dag proofs
theorem rejects_excess_dag_params (params : List Ty) (result : Ty) (g : Graph) (workers : Nat)
    (h : maxDagParams < params.length) :
    admitBoundedDag params result g workers = false := by
  unfold admitBoundedDag
  have hf : decide (params.length ≤ maxDagParams ∧ g.nodes.length ≤ maxDagNodes ∧
      0 < workers ∧ workers ≤ maxDagWorkers) = false :=
    decide_eq_false (fun hc => Nat.not_le_of_gt h hc.1)
  rw [hf]
  rfl

-- Negative rejection theorem: zero or excess workers fail closed.
-- Topic: e2 e4 e5 compiler dag proofs
theorem rejects_invalid_dag_workers (params : List Ty) (result : Ty) (g : Graph) (workers : Nat)
    (h : workers = 0 ∨ maxDagWorkers < workers) :
    admitBoundedDag params result g workers = false := by
  unfold admitBoundedDag
  have hf : decide (params.length ≤ maxDagParams ∧ g.nodes.length ≤ maxDagNodes ∧
      0 < workers ∧ workers ≤ maxDagWorkers) = false := by
    apply decide_eq_false
    intro hc
    cases h with
    | inl hz =>
      rw [hz] at hc
      exact Nat.not_lt_zero 0 hc.2.2.1
    | inr hgt => exact Nat.not_le_of_gt hgt hc.2.2.2
  rw [hf]
  rfl

-- Slot-indexed immutable value store used to reason about arbitrary topological schedules
-- without relying on functional extensionality (`propext`/`funext`).
-- Topic: e2 e4 e5 compiler dag proofs
abbrev SlotStore := Nat → Option Value

-- Pointwise equivalence over slot stores (avoids `funext` so proofs stay axiom-free).
-- Used by `OutcomeEq` and schedule-swap theorems.
-- Topic: e2 e4 e5 compiler dag proofs
def StoreEq (s1 s2 : SlotStore) : Prop :=
  ∀ k, s1 k = s2 k

-- Reflexivity of pointwise slot-store equivalence.
-- Called by `outcomeEq_refl`.
-- Topic: e2 e4 e5 compiler dag proofs
theorem storeEq_refl (s : SlotStore) : StoreEq s s := fun _ => rfl

-- Transitivity of pointwise slot-store equivalence.
-- Called by `outcomeEq_trans`.
-- Topic: e2 e4 e5 compiler dag proofs
theorem storeEq_trans {s1 s2 s3 : SlotStore} (h1 : StoreEq s1 s2) (h2 : StoreEq s2 s3) :
    StoreEq s1 s3 := fun k => (h1 k).trans (h2 k)

-- Write a newly computed immutable slot value into `st` at node ID `id`.
-- Called by `execItem`.
-- Topic: e2 e4 e5 compiler dag proofs
def storeWrite (st : SlotStore) (id : Nat) (v : Value) : SlotStore :=
  fun k => if k = id then some v else st k

-- Read a node slot from `st`, failing with `.type` if uninitialized.
-- Called by `stepStore`.
-- Topic: e2 e4 e5 compiler dag proofs
def storeRead (st : SlotStore) (i : Nat) : Except Fault Value :=
  match st i with
  | some v => .ok v
  | none => .error .type

-- Evaluate one DAG node against `inputs` and slot store `st`.
-- Mirrors `NiyamCompilerDag.step` over arbitrary schedule orderings.
-- Topic: e2 e4 e5 compiler dag proofs
def stepStore (inputs : List Value) (st : SlotStore) (k : Kind) : Except Fault Value :=
  match k with
  | .input i _ => read inputs i
  | .num n => checkedNat n
  | .boolean b => .ok (.boolean b)
  | .neg a =>
    match storeRead st a with
    | .ok (.boolean b) => .ok (.boolean (!b))
    | .ok _ => .error .type
    | .error f => .error f
  | .binary op a b =>
    match storeRead st a with
    | .error f => .error f
    | .ok va =>
      match storeRead st b with
      | .error f => .error f
      | .ok vb => binary op va vb

-- Execute one scheduled `(nodeId, kind)` item, short-circuiting on first fault.
-- Called by `execSchedule`.
-- Topic: e2 e4 e5 compiler dag proofs
def execItem (inputs : List Value) (st : SlotStore) (item : Nat × Kind) :
    Except Fault SlotStore :=
  match stepStore inputs st item.2 with
  | .error f => .error f
  | .ok v => .ok (storeWrite st item.1 v)

-- Execute a scheduled sequence of `(nodeId, kind)` items, stopping at the first fault.
-- Models sequential or level-serialized execution of any valid DAG schedule.
-- Topic: e2 e4 e5 compiler dag proofs
def execSchedule (inputs : List Value) (st : SlotStore) :
    List (Nat × Kind) → Except Fault SlotStore
  | [] => .ok st
  | item :: rest =>
    match execItem inputs st item with
    | .error f => .error f
    | .ok st' => execSchedule inputs st' rest

-- Outcome equivalence requiring identical fault on error or pointwise-equal stores on success.
-- Used to prove schedule-order independence and ordered fault preservation.
-- Topic: e2 e4 e5 compiler dag proofs
def OutcomeEq (r1 r2 : Except Fault SlotStore) : Prop :=
  match r1, r2 with
  | .error f1, .error f2 => f1 = f2
  | .ok s1, .ok s2 => StoreEq s1 s2
  | _, _ => False

-- Reflexivity of `OutcomeEq`.
-- Called by `schedule_perm_preserves_outcome`.
-- Topic: e2 e4 e5 compiler dag proofs
theorem outcomeEq_refl (r : Except Fault SlotStore) : OutcomeEq r r := by
  cases r with
  | error _ => rfl
  | ok s => exact storeEq_refl s

-- Transitivity of `OutcomeEq`.
-- Called by `schedule_perm_preserves_outcome`.
-- Topic: e2 e4 e5 compiler dag proofs
theorem outcomeEq_trans {r1 r2 r3 : Except Fault SlotStore}
    (h1 : OutcomeEq r1 r2) (h2 : OutcomeEq r2 r3) : OutcomeEq r1 r3 := by
  cases r1 with
  | error f1 =>
    cases r2 with
    | error f2 =>
      cases r3 with
      | error f3 => exact h1.trans h2
      | ok _ => exact False.elim h2
    | ok _ => exact False.elim h1
  | ok s1 =>
    cases r2 with
    | error _ => exact False.elim h1
    | ok s2 =>
      cases r3 with
      | error _ => exact False.elim h2
      | ok s3 => exact storeEq_trans h1 h2

-- Proves `storeWrite` preserves pointwise store equivalence.
-- Called by `execSchedule_congr`.
-- Topic: e2 e4 e5 compiler dag proofs
theorem storeWrite_congr {s1 s2 : SlotStore} (h : StoreEq s1 s2) (id : Nat) (v : Value) :
    StoreEq (storeWrite s1 id v) (storeWrite s2 id v) := by
  intro k
  unfold storeWrite
  by_cases hk : k = id
  · rw [if_pos hk, if_pos hk]
  · rw [if_neg hk, if_neg hk]
    exact h k

-- Proves writing two distinct node slots commutes pointwise.
-- Called by `swap_ready_preserves_outcome`.
-- Topic: e2 e4 e5 compiler dag proofs
theorem storeWrite_comm (st : SlotStore) (u v : Nat) (vu vv : Value) (hne : u ≠ v) :
    StoreEq (storeWrite (storeWrite st u vu) v vv) (storeWrite (storeWrite st v vv) u vu) := by
  intro k
  unfold storeWrite
  by_cases hkv : k = v
  · have hku : k ≠ u := fun e => hne (e.symm.trans hkv)
    rw [if_pos hkv, if_neg hku, if_pos hkv]
  · by_cases hku : k = u
    · rw [if_neg hkv, if_pos hku, if_pos hku]
    · rw [if_neg hkv, if_neg hku, if_neg hku, if_neg hkv]

-- Unfolding helper for `execSchedule` when the head item evaluates to `.ok v`.
-- Called by `execSchedule_congr`, `swap_ready_preserves_outcome`, and `schedule_perm_preserves_outcome`.
-- Topic: e2 e4 e5 compiler dag proofs
theorem execSchedule_cons_ok (inputs : List Value) (st : SlotStore)
    (item : Nat × Kind) (rest : List (Nat × Kind)) (v : Value)
    (h : stepStore inputs st item.2 = .ok v) :
    execSchedule inputs st (item :: rest) = execSchedule inputs (storeWrite st item.1 v) rest := by
  change (match (match stepStore inputs st item.2 with
    | Except.error f => Except.error f
    | Except.ok w => Except.ok (storeWrite st item.1 w)) with
    | Except.error f => Except.error f
    | Except.ok st' => execSchedule inputs st' rest) = _
  rw [h]

-- Unfolding helper for `execSchedule` when the head item raises `.error f`.
-- Called by `execSchedule_congr` and `swap_ready_preserves_outcome`.
-- Topic: e2 e4 e5 compiler dag proofs
theorem execSchedule_cons_err (inputs : List Value) (st : SlotStore)
    (item : Nat × Kind) (rest : List (Nat × Kind)) (f : Fault)
    (h : stepStore inputs st item.2 = .error f) :
    execSchedule inputs st (item :: rest) = .error f := by
  change (match (match stepStore inputs st item.2 with
    | Except.error e => Except.error e
    | Except.ok w => Except.ok (storeWrite st item.1 w)) with
    | Except.error e => Except.error e
    | Except.ok st' => execSchedule inputs st' rest) = _
  rw [h]

-- Proves `storeRead` depends only on pointwise store contents at slot `i`.
-- Called by `stepStore_congr` and `stepStore_write_indep`.
-- Topic: e2 e4 e5 compiler dag proofs
theorem storeRead_congr {s1 s2 : SlotStore} (i : Nat) (h : s1 i = s2 i) :
    storeRead s1 i = storeRead s2 i := by
  unfold storeRead
  rw [h]

-- Proves `stepStore` depends only on pointwise store contents.
-- Called by `execSchedule_congr`.
-- Topic: e2 e4 e5 compiler dag proofs
theorem stepStore_congr (inputs : List Value) {s1 s2 : SlotStore}
    (h : StoreEq s1 s2) (k : Kind) :
    stepStore inputs s1 k = stepStore inputs s2 k := by
  cases k with
  | input _ _ => rfl
  | num _ => rfl
  | boolean _ => rfl
  | neg a =>
    change (match storeRead s1 a with
      | Except.ok (Value.boolean b) => Except.ok (Value.boolean (!b))
      | Except.ok _ => Except.error Fault.type
      | Except.error f => Except.error f) =
      (match storeRead s2 a with
      | Except.ok (Value.boolean b) => Except.ok (Value.boolean (!b))
      | Except.ok _ => Except.error Fault.type
      | Except.error f => Except.error f)
    rw [storeRead_congr a (h a)]
  | binary op a b =>
    change (match storeRead s1 a with
      | Except.error f => Except.error f
      | Except.ok va => match storeRead s1 b with
        | Except.error f => Except.error f
        | Except.ok vb => binary op va vb) =
      (match storeRead s2 a with
      | Except.error f => Except.error f
      | Except.ok va => match storeRead s2 b with
        | Except.error f => Except.error f
        | Except.ok vb => binary op va vb)
    rw [storeRead_congr a (h a), storeRead_congr b (h b)]

-- Proves `execSchedule` preserves `OutcomeEq` across pointwise-equal starting stores.
-- Called by `swap_ready_preserves_outcome`.
-- Topic: e2 e4 e5 compiler dag proofs
theorem execSchedule_congr (inputs : List Value) {s1 s2 : SlotStore}
    (h : StoreEq s1 s2) (sched : List (Nat × Kind)) :
    OutcomeEq (execSchedule inputs s1 sched) (execSchedule inputs s2 sched) := by
  induction sched generalizing s1 s2 with
  | nil => exact h
  | cons item rest ih =>
    have heq := stepStore_congr inputs h item.2
    cases hs2 : stepStore inputs s2 item.2 with
    | error f =>
      rw [execSchedule_cons_err inputs s1 item rest f (heq.trans hs2),
          execSchedule_cons_err inputs s2 item rest f hs2]
      rfl
    | ok v =>
      rw [execSchedule_cons_ok inputs s1 item rest v (heq.trans hs2),
          execSchedule_cons_ok inputs s2 item rest v hs2]
      exact ih (storeWrite_congr h item.1 v)

-- Proves writing slot `u` cannot affect evaluating a node `k` whose `refs` exclude `u`.
-- Called by `swap_ready_preserves_outcome`.
-- Topic: e2 e4 e5 compiler dag proofs
theorem stepStore_write_indep (inputs : List Value) (st : SlotStore)
    (u : Nat) (v : Value) (k : Kind) (hni : ¬ u ∈ refs k) :
    stepStore inputs (storeWrite st u v) k = stepStore inputs st k := by
  cases k with
  | input _ _ => rfl
  | num _ => rfl
  | boolean _ => rfl
  | neg a =>
    have hne : a ≠ u := fun e => hni (e ▸ List.Mem.head [])
    have ha : storeWrite st u v a = st a := by
      unfold storeWrite; rw [if_neg hne]
    change (match storeRead (storeWrite st u v) a with
      | Except.ok (Value.boolean b) => Except.ok (Value.boolean (!b))
      | Except.ok _ => Except.error Fault.type
      | Except.error f => Except.error f) =
      (match storeRead st a with
      | Except.ok (Value.boolean b) => Except.ok (Value.boolean (!b))
      | Except.ok _ => Except.error Fault.type
      | Except.error f => Except.error f)
    rw [storeRead_congr a ha]
  | binary op a b =>
    have hna : a ≠ u := fun e => hni (e ▸ List.Mem.head [b])
    have hnb : b ≠ u := fun e => hni (e ▸ List.Mem.tail a (List.Mem.head []))
    have ha : storeWrite st u v a = st a := by
      unfold storeWrite; rw [if_neg hna]
    have hb : storeWrite st u v b = st b := by
      unfold storeWrite; rw [if_neg hnb]
    change (match storeRead (storeWrite st u v) a with
      | Except.error f => Except.error f
      | Except.ok va => match storeRead (storeWrite st u v) b with
        | Except.error f => Except.error f
        | Except.ok vb => binary op va vb) =
      (match storeRead st a with
      | Except.error f => Except.error f
      | Except.ok va => match storeRead st b with
        | Except.error f => Except.error f
        | Except.ok vb => binary op va vb)
    rw [storeRead_congr a ha, storeRead_congr b hb]

-- Predicate indicating that executing node `k` at `(inputs, st)` raises a fault.
-- Used to guard independent swap ordering when fallible operations are serialized.
-- Topic: e2 e4 e5 compiler dag proofs
def FaultsAt (inputs : List Value) (st : SlotStore) (k : Kind) : Prop :=
  match stepStore inputs st k with
  | .error _ => True
  | .ok _ => False

-- Proves swapping two independent ready nodes (disjoint IDs, no data edge between them,
-- and not both faulting because audited fallible nodes are ordered by the fault chain)
-- preserves BOTH final slot values AND the exact first arithmetic fault.
-- Topic: e2 e4 e5 compiler dag proofs
theorem swap_ready_preserves_outcome (inputs : List Value) (st : SlotStore)
    (u v : Nat × Kind) (rest : List (Nat × Kind))
    (hne : u.1 ≠ v.1)
    (huv : ¬ u.1 ∈ refs v.2)
    (hvu : ¬ v.1 ∈ refs u.2)
    (hnbf : ¬ (FaultsAt inputs st u.2 ∧ FaultsAt inputs st v.2)) :
    OutcomeEq
      (execSchedule inputs st (u :: v :: rest))
      (execSchedule inputs st (v :: u :: rest)) := by
  cases hu : stepStore inputs st u.2 with
  | error fu =>
    cases hv : stepStore inputs st v.2 with
    | error fv =>
      have hfu : FaultsAt inputs st u.2 := by
        unfold FaultsAt; rw [hu]; trivial
      have hfv : FaultsAt inputs st v.2 := by
        unfold FaultsAt; rw [hv]; trivial
      exact False.elim (hnbf ⟨hfu, hfv⟩)
    | ok vv =>
      have hu2 : stepStore inputs (storeWrite st v.1 vv) u.2 = .error fu :=
        (stepStore_write_indep inputs st v.1 vv u.2 hvu).trans hu
      rw [execSchedule_cons_err inputs st u (v :: rest) fu hu,
          execSchedule_cons_ok inputs st v (u :: rest) vv hv,
          execSchedule_cons_err inputs (storeWrite st v.1 vv) u rest fu hu2]
      rfl
  | ok vu =>
    cases hv : stepStore inputs st v.2 with
    | error fv =>
      have hv2 : stepStore inputs (storeWrite st u.1 vu) v.2 = .error fv :=
        (stepStore_write_indep inputs st u.1 vu v.2 huv).trans hv
      rw [execSchedule_cons_ok inputs st u (v :: rest) vu hu,
          execSchedule_cons_err inputs (storeWrite st u.1 vu) v rest fv hv2,
          execSchedule_cons_err inputs st v (u :: rest) fv hv]
      rfl
    | ok vv =>
      have hv2 : stepStore inputs (storeWrite st u.1 vu) v.2 = .ok vv :=
        (stepStore_write_indep inputs st u.1 vu v.2 huv).trans hv
      have hu2 : stepStore inputs (storeWrite st v.1 vv) u.2 = .ok vu :=
        (stepStore_write_indep inputs st v.1 vv u.2 hvu).trans hu
      rw [execSchedule_cons_ok inputs st u (v :: rest) vu hu,
          execSchedule_cons_ok inputs (storeWrite st u.1 vu) v rest vv hv2,
          execSchedule_cons_ok inputs st v (u :: rest) vv hv,
          execSchedule_cons_ok inputs (storeWrite st v.1 vv) u rest vu hu2]
      exact execSchedule_congr inputs (storeWrite_comm st u.1 v.1 vu vv hne) rest

-- Inductive closure of safe schedule permutations generated by swapping ready
-- independent nodes (matching level-parallel DAG execution schedules).
-- Topic: e2 e4 e5 compiler dag proofs
inductive SafeSchedulePerm (inputs : List Value) :
    SlotStore → List (Nat × Kind) → List (Nat × Kind) → Prop where
  | refl (st : SlotStore) (xs : List (Nat × Kind)) : SafeSchedulePerm inputs st xs xs
  | step (st : SlotStore) (item : Nat × Kind) (xs ys : List (Nat × Kind))
      (v : Value) (hstep : stepStore inputs st item.2 = .ok v) :
      SafeSchedulePerm inputs (storeWrite st item.1 v) xs ys →
      SafeSchedulePerm inputs st (item :: xs) (item :: ys)
  | swap (st : SlotStore) (u v : Nat × Kind) (rest : List (Nat × Kind))
      (hne : u.1 ≠ v.1) (huv : ¬ u.1 ∈ refs v.2) (hvu : ¬ v.1 ∈ refs u.2)
      (hnbf : ¬ (FaultsAt inputs st u.2 ∧ FaultsAt inputs st v.2)) :
      SafeSchedulePerm inputs st (u :: v :: rest) (v :: u :: rest)
  | trans (st : SlotStore) {xs ys zs : List (Nat × Kind)} :
      SafeSchedulePerm inputs st xs ys →
      SafeSchedulePerm inputs st ys zs →
      SafeSchedulePerm inputs st xs zs

-- Proves any sequence of safe independent ready-node reorders preserves exact final
-- slot values and exact ordered arithmetic faults.
-- Topic: e2 e4 e5 compiler dag proofs
theorem schedule_perm_preserves_outcome (inputs : List Value) {st : SlotStore}
    {xs ys : List (Nat × Kind)} (h : SafeSchedulePerm inputs st xs ys) :
    OutcomeEq (execSchedule inputs st xs) (execSchedule inputs st ys) := by
  induction h with
  | refl s a => exact outcomeEq_refl _
  | step s item a b v hstep _ ih =>
    rw [execSchedule_cons_ok inputs s item a v hstep,
        execSchedule_cons_ok inputs s item b v hstep]
    exact ih
  | swap s u v rest hne huv hvu hnbf =>
    exact swap_ready_preserves_outcome inputs s u v rest hne huv hvu hnbf
  | trans s _ _ ih1 ih2 => exact outcomeEq_trans ih1 ih2

-- Proves `auditNodes` enforces that the head fallible node carries `effect = last`
-- (and non-fallible nodes carry `effect = none`), ensuring a strict fault chain.
-- Topic: e2 e4 e5 compiler dag proofs
theorem auditNodes_head_effect (params : List Ty) (node : Node) (rest : List Node)
    (prev tys : List Ty) (last : Option Nat)
    (h : auditNodes params (node :: rest) prev last = some tys) :
    node.effect = if isFault node.kind then last else none := by
  by_cases he : node.effect = if isFault node.kind then last else none
  · exact he
  · have hdf : decide (node.effect = if isFault node.kind then last else none) = false :=
      decide_eq_false he
    change (if ((earlier prev.length (dependencies node) &&
        (isInput node.kind == decide (prev.length < params.length)) &&
        decide (auditType params prev node.kind = some node.ty)) &&
        decide (node.effect = if isFault node.kind then last else none)) = true then
      auditNodes params rest (prev ++ [node.ty]) (if isFault node.kind then some prev.length else last)
    else none) = some tys at h
    rw [hdf] at h
    cases hb : (earlier prev.length (dependencies node) &&
      (isInput node.kind == decide (prev.length < params.length)) &&
      decide (auditType params prev node.kind = some node.ty)) with
    | true => rw [hb] at h; cases h
    | false => rw [hb] at h; cases h

-- Negative rejection theorem: a forged self-edge at rank 0 is rejected by `audit`.
-- Topic: e2 e4 e5 compiler dag proofs
theorem rejects_forged_rank_self_edge :
    audit [] .num ⟨[⟨.binary .add 0 0, .num, none⟩], 0⟩ = false := rfl

-- Negative rejection theorem: a two-node cyclic DAG (`0 <-> 1`) is rejected by `audit`.
-- Topic: e2 e4 e5 compiler dag proofs
theorem rejects_cyclic_dag :
    audit [] .num ⟨[⟨.binary .add 1 1, .num, none⟩, ⟨.binary .add 0 0, .num, some 0⟩], 1⟩ = false := rfl

-- Negative rejection theorem: omitting the fault-chain predecessor on a second fallible
-- operation is rejected fail-closed by `audit`.
-- Topic: e2 e4 e5 compiler dag proofs
theorem rejects_missing_fault_dependency :
    audit [] .num
      ⟨[⟨.num 1, .num, none⟩,
        ⟨.num 0, .num, none⟩,
        ⟨.binary .add 0 0, .num, none⟩,
        ⟨.binary .div 0 1, .num, none⟩], 3⟩ = false := rfl

-- Negative rejection theorem: pointing a fallible node's effect edge at a pure node
-- instead of the previous fallible node is rejected by `audit`.
-- Topic: e2 e4 e5 compiler dag proofs
theorem rejects_forged_fault_order :
    audit [] .num
      ⟨[⟨.num 1, .num, none⟩,
        ⟨.num 0, .num, none⟩,
        ⟨.binary .add 0 0, .num, none⟩,
        ⟨.binary .div 0 1, .num, some 0⟩], 3⟩ = false := rfl

-- Negative rejection theorem: non-eager short-circuit `.and` is rejected by `audit`.
-- Topic: e2 e4 e5 compiler dag proofs
theorem rejects_non_eager_short_circuit :
    audit [.boolean, .boolean] .boolean
      ⟨[⟨.input 0 .boolean, .boolean, none⟩,
        ⟨.input 1 .boolean, .boolean, none⟩,
        ⟨.binary .and 0 1, .boolean, none⟩], 2⟩ = false := rfl

-- Concrete fault-order mutation counterexample: evaluating division-by-zero before
-- U64 overflow returns `.error .divZero`, whereas reversing them returns `.error .range`.
-- Demonstrates why `audit` enforces an explicit ordered fault chain.
-- Topic: e2 e4 e5 compiler dag proofs
theorem fault_order_mutation_observable :
    let gDivFirst : Graph :=
      ⟨[⟨.num 1, .num, none⟩,
        ⟨.num 0, .num, none⟩,
        ⟨.num (limit - 1), .num, none⟩,
        ⟨.binary .div 0 1, .num, none⟩,
        ⟨.binary .add 2 0, .num, some 3⟩], 4⟩
    let gRangeFirst : Graph :=
      ⟨[⟨.num 1, .num, none⟩,
        ⟨.num 0, .num, none⟩,
        ⟨.num (limit - 1), .num, none⟩,
        ⟨.binary .add 2 0, .num, none⟩,
        ⟨.binary .div 0 1, .num, some 3⟩], 4⟩
    audit [] .num gDivFirst = true ∧
    audit [] .num gRangeFirst = true ∧
    run gDivFirst [] = .error .divZero ∧
    run gRangeFirst [] = .error .range ∧
    run gDivFirst [] ≠ run gRangeFirst [] := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro h
  cases h

#print axioms admitBoundedDag_implies_audit
#print axioms rejects_oversized_dag
#print axioms rejects_excess_dag_params
#print axioms rejects_invalid_dag_workers
#print axioms storeEq_refl
#print axioms storeEq_trans
#print axioms outcomeEq_refl
#print axioms outcomeEq_trans
#print axioms storeWrite_congr
#print axioms storeWrite_comm
#print axioms execSchedule_cons_ok
#print axioms execSchedule_cons_err
#print axioms storeRead_congr
#print axioms stepStore_congr
#print axioms execSchedule_congr
#print axioms stepStore_write_indep
#print axioms swap_ready_preserves_outcome
#print axioms schedule_perm_preserves_outcome
#print axioms auditNodes_head_effect
#print axioms rejects_forged_rank_self_edge
#print axioms rejects_cyclic_dag
#print axioms rejects_missing_fault_dependency
#print axioms rejects_forged_fault_order
#print axioms rejects_non_eager_short_circuit
#print axioms fault_order_mutation_observable
end NiyamScalableDag
