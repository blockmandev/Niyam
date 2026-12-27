-- M8.4: instruction semantics for the M8.3 loop core, not all x86-64.
namespace NiyamWhileMachine
open NiyamWhileLoop

inductive Op where
  | clearCount | testState | jz (target : Nat) | incCount
  | loadInner (n : Nat) | cmp (k : Nat) | jb (target : Nat)
  | sub (k : Nat) | jump (target : Nat) | clearState
  | decInner | jnz (target : Nat) | returnCount
  deriving DecidableEq

abbrev Code := List (Nat × (Op × Nat))

-- Actual byte decoder, including signed rel8 targets and instruction lengths.
def rel (pc d : Nat) : Option Nat :=
  if d < 128 then some (pc+2+d)
  else if d < 256 && 256-d ≤ pc+2 then some (pc+2-(256-d)) else none

def one (pc : Nat) (bs : List Nat) : Option (Op × Nat) :=
  match bs with
  | 69::49::201::_ => some (.clearCount,3)
  | 72::133::192::_ => some (.testState,3)
  | 116::d::_ => (rel pc d).map (fun t => (.jz t,2))
  | 73::255::193::_ => some (.incCount,3)
  | 65::184::a::b::c::d::_ => some (.loadInner (imm a b c d),6)
  | 72::61::a::b::c::d::_ => some (.cmp (imm a b c d),6)
  | 114::d::_ => (rel pc d).map (fun t => (.jb t,2))
  | 72::45::a::b::c::d::_ => some (.sub (imm a b c d),6)
  | 235::d::_ => (rel pc d).map (fun t => (.jump t,2))
  | 49::192::_ => some (.clearState,2)
  | 73::255::200::_ => some (.decInner,3)
  | 117::d::_ => (rel pc d).map (fun t => (.jnz t,2))
  | 76::137::200::_ => some (.returnCount,3)
  | _ => none

def decodeAll : Nat → Nat → List Nat → Option Code
  | 0, _, bs => if bs.isEmpty then some [] else none
  | fuel+1, pc, bs => if bs.isEmpty then some [] else do
      let (op,len) ← one pc bs
      let rest ← decodeAll fuel (pc+len) (bs.drop len)
      some ((pc,(op,len))::rest)

def program (k batch : Nat) (nested : Bool) : Code :=
  if nested then
    [(0,(.clearCount,3)), (3,(.testState,3)), (6,(.jz 42,2)),
     (8,(.incCount,3)), (11,(.loadInner batch,6)), (17,(.cmp k,6)),
     (23,(.jb 33,2)), (25,(.sub k,6)), (31,(.jump 35,2)),
     (33,(.clearState,2)), (35,(.decInner,3)), (38,(.jnz 17,2)),
     (40,(.jump 3,2)), (42,(.returnCount,3))]
  else
    [(0,(.clearCount,3)), (3,(.testState,3)), (6,(.jz 31,2)),
     (8,(.incCount,3)), (11,(.cmp k,6)), (17,(.jb 27,2)),
     (19,(.sub k,6)), (25,(.jump 29,2)), (27,(.clearState,2)),
     (29,(.jump 3,2)), (31,(.returnCount,3))]

def fetch (code : Code) (pc : Nat) : Option (Op × Nat) :=
  match code with
  | [] => none
  | (addr, op)::rest => if addr = pc then some op else fetch rest pc

structure Reg where
  a : Nat
  b : Nat
  c : Nat
  sp : Nat
  z : Bool
  carry : Bool
  deriving Repr

structure State where
  pc : Nat
  r : Reg
  deriving Repr

-- Partial checked word semantics: excluded overflow/underflow paths
-- return none. Proof below establishes that no such path is taken.
-- Other flags are irrelevant to this instruction subset.
def execOp (op : Op) (len : Nat) (s : State) : Option State :=
  let r := s.r
  let next := s.pc+len
  match op with
  | .clearCount => some ⟨next,{r with c:=0,z:=true,carry:=false}⟩
  | .testState => some ⟨next,{r with z:=decide (r.a=0),carry:=false}⟩
  | .jz t => some ⟨if r.z then t else next,r⟩
  | .incCount => if r.c+1 < wordLimit then
      some ⟨next,{r with c:=r.c+1,z:=false}⟩ else none
  | .loadInner n => if n < 4294967296 then some ⟨next,{r with b:=n}⟩ else none
  | .cmp k => if k < 2147483648 then
      some ⟨next,{r with z:=decide (r.a=k),carry:=decide (r.a<k)}⟩ else none
  | .jb t => some ⟨if r.carry then t else next,r⟩
  | .sub k => if k ≤ r.a then
      some ⟨next,{r with a:=r.a-k,z:=decide (r.a-k=0),carry:=false}⟩ else none
  | .jump t => some ⟨t,r⟩
  | .clearState => some ⟨next,{r with a:=0,z:=true,carry:=false}⟩
  | .decInner => if 0 < r.b then
      some ⟨next,{r with b:=r.b-1,z:=decide (r.b-1=0)}⟩ else none
  | .jnz t => some ⟨if r.z then next else t,r⟩
  | .returnCount => some ⟨next,{r with a:=r.c}⟩

def stepMachine (p : Code) (s : State) : Option State := do
  let (op,len) ← fetch p s.pc
  execOp op len s

inductive Reach (p : Code) : State → State → Prop
  | refl (s) : Reach p s s
  | hop {s t u} : stepMachine p s = some t → Reach p t u → Reach p s u

theorem Reach.append {p} {s t u : State} (a : Reach p s t) (b : Reach p t u) : Reach p s u := by
  induction a with
  | refl => exact b
  | hop hs _ ih => exact .hop hs (ih b)

-- Convenience: prove a deterministic step in a known fixed instruction.
theorem hopOp {p : Code} {s t u : State} {op : Op} {len : Nat}
    (h : fetch p s.pc = some (op,len)) (e : execOp op len s = some t)
    (rest : Reach p t u) : Reach p s u := by
  apply Reach.hop (t:=t)
  · unfold stepMachine
    rw [h]
    exact e
  · exact rest

-- All admitted instructions preserve RSP, including conditional branches.
theorem exec_sp (op : Op) (len : Nat) (s t : State)
    (h : execOp op len s = some t) : t.r.sp = s.r.sp := by
  cases op <;> simp only [execOp] at h
  all_goals first | split at h | skip
  all_goals first | contradiction | cases h; rfl

theorem step_sp {p s t} (h : stepMachine p s = some t) : t.r.sp = s.r.sp := by
  unfold stepMachine at h
  cases f : fetch p s.pc with
  | none => rw [f] at h; contradiction
  | some a =>
    rw [f] at h
    exact exec_sp a.1 a.2 s t h

theorem reach_sp {p s t} (h : Reach p s t) : t.r.sp = s.r.sp := by
  induction h with
  | refl => rfl
  | hop hs _ ih => exact ih.trans (step_sp hs)

def bodyStart (nested : Bool) := if nested then 17 else 11
def bodyEnd (nested : Bool) := if nested then 35 else 29
def exitPC (nested : Bool) := if nested then 42 else 31
def haltPC (nested : Bool) := if nested then 45 else 34

def bodyReg (k : Nat) (r : Reg) : Reg :=
  {r with a:=step k r.a,z:=decide (step k r.a=0),carry:=false}

-- Each guarded subtract/zero diamond executes its actual CMP, JB,
-- SUB/JMP or XOR. No subtraction borrow occurs.
theorem body_at (p : Code) (k start : Nat) (r : Reg) (hk : k < 2147483648)
    (hcmp : fetch p start = some (.cmp k,6))
    (hjb : fetch p (start+6) = some (.jb (start+16),2))
    (hsub : fetch p (start+8) = some (.sub k,6))
    (hjmp : fetch p (start+14) = some (.jump (start+18),2))
    (hz : fetch p (start+16) = some (.clearState,2)) :
    Reach p ⟨start,r⟩ ⟨start+18,bodyReg k r⟩ := by
  let q : Reg := {r with z:=decide (r.a=k),carry:=decide (r.a<k)}
  refine hopOp (t:=⟨start+6,q⟩) hcmp ?_ ?_
  · change (if k < 2147483648 then some (State.mk (start+6) q) else none) = _
    rw [if_pos hk]
  · by_cases h : r.a < k
    · refine hopOp (t:=⟨start+16,q⟩) hjb ?_ ?_
      · change some (State.mk (if decide (r.a<k) then start+16 else start+8) q) = _
        rw [decide_eq_true h]
        rfl
      · refine hopOp (t:=⟨start+18,{q with a:=0,z:=true,carry:=false}⟩) hz rfl ?_
        unfold bodyReg step
        rw [if_pos h]
        exact .refl _
    · refine hopOp (t:=⟨start+8,q⟩) hjb ?_ ?_
      · change some (State.mk (if decide (r.a<k) then start+16 else start+8) q) = _
        rw [decide_eq_false h]
        rfl
      · let v : Reg := {q with a:=r.a-k,z:=decide (r.a-k=0),carry:=false}
        refine hopOp (t:=⟨start+14,v⟩) hsub ?_ ?_
        · unfold execOp
          change (if k ≤ r.a then some (State.mk (start+14) v) else none) = _
          rw [if_pos (Nat.le_of_not_gt h)]
        · refine hopOp (t:=⟨start+18,v⟩) hjmp rfl ?_
          unfold bodyReg step
          rw [if_neg h]
          exact .refl _

theorem body_exec (k batch : Nat) (nested : Bool) (r : Reg) (hk : k < 2147483648) :
    Reach (program k batch nested) ⟨bodyStart nested,r⟩ ⟨bodyEnd nested,bodyReg k r⟩ := by
  cases nested
  · exact body_at _ k 11 r hk rfl rfl rfl rfl rfl
  · exact body_at _ k 17 r hk rfl rfl rfl rfl rfl

-- The actual DEC/JNZ counter loop, starting with n+1 in R8.
theorem inner_exec (k batch n : Nat) (r : Reg) (hk : k < 2147483648) :
    ∃ out, Reach (program k batch true) ⟨17,{r with b:=n+1}⟩ ⟨40,out⟩ ∧
      out.a = inner k (n+1) r.a ∧ out.b = 0 ∧ out.c = r.c := by
  induction n generalizing r with
  | zero =>
    let q := bodyReg k {r with b:=1}
    let v : Reg := {q with b:=0,z:=true}
    refine ⟨v, Reach.append (body_exec k batch true {r with b:=1} hk) ?_,rfl,rfl,rfl⟩
    refine hopOp (t:=⟨38,v⟩) rfl rfl ?_
    exact hopOp (t:=⟨40,v⟩) rfl rfl (.refl _)
  | succ n ih =>
    let q := bodyReg k {r with b:=n+2}
    let v : Reg := {q with b:=n+1,z:=false}
    obtain ⟨out,hr,ha,hb,hc⟩ := ih v
    refine ⟨out,Reach.append (body_exec k batch true {r with b:=n+2} hk) ?_,ha,hb,hc⟩
    refine hopOp (t:=⟨38,v⟩) (op:=.decInner) (len:=3) rfl ?_ ?_
    · change (if 0 < n+2 then some (State.mk 38 v) else none) = _
      rw [if_pos (Nat.zero_lt_succ (n+1))]
    · exact hopOp (op:=.jnz 17) (len:=2) (t:=⟨17,v⟩) rfl rfl hr

def nested : Nat → Bool | 0 => false | _+1 => true
def code (k b : Nat) : Code := program k (b+1) (nested b)

-- Outer head at PC 3, guard must be positive.
theorem outer_exec (k b : Nat) (r : Reg) (hk : k < 2147483648)
    (hb : b+1 < 4294967296) (ha : 0 < r.a) (hc : r.c+1 < wordLimit) :
    ∃ out, Reach (code k b) ⟨3,r⟩ ⟨3,out⟩ ∧
      out.a = inner k (b+1) r.a ∧ out.c = r.c+1 := by
  let q : Reg := {r with z:=false,carry:=false}
  let v : Reg := {q with c:=r.c+1,z:=false}
  have hn : r.a ≠ 0 := Nat.ne_of_gt ha
  have ht : execOp .testState 3 ⟨3,r⟩ = some ⟨6,q⟩ := by
    change some (State.mk 6 {r with z:=decide (r.a=0),carry:=false}) = _
    rw [decide_eq_false hn]
  have hi : execOp .incCount 3 ⟨8,q⟩ = some ⟨11,v⟩ := by
    change (if r.c+1 < wordLimit then some (State.mk 11 v) else none) = _
    rw [if_pos hc]
  cases b with
  | zero =>
    let out := bodyReg k v
    refine ⟨out, ?_,rfl,rfl⟩
    refine hopOp (t:=⟨6,q⟩) rfl ht ?_
    refine hopOp (op:=.jz 31) (len:=2) (t:=⟨8,q⟩) rfl rfl ?_
    refine hopOp (t:=⟨11,v⟩) rfl hi ?_
    exact Reach.append (body_exec k 1 false v hk)
      (hopOp (op:=.jump 3) (len:=2) (t:=⟨3,out⟩) rfl rfl (.refl _))
  | succ b =>
    let w : Reg := {v with b:=b+2}
    obtain ⟨out,hr,hs,_,hcount⟩ := inner_exec k (b+2) (b+1) v hk
    refine ⟨out,?_,hs,hcount⟩
    refine hopOp (t:=⟨6,q⟩) rfl ht ?_
    refine hopOp (op:=.jz 42) (len:=2) (t:=⟨8,q⟩) rfl rfl ?_
    refine hopOp (t:=⟨11,v⟩) rfl hi ?_
    refine hopOp (op:=.loadInner (b+2)) (len:=6) (t:=⟨17,w⟩) rfl ?_ ?_
    · change (if b+2 < 4294967296 then some (State.mk 17 w) else none) = _
      rw [if_pos hb]
    · exact Reach.append hr
        (hopOp (op:=.jump 3) (len:=2) (t:=⟨3,out⟩) rfl rfl (.refl _))

theorem halt_exec (k b : Nat) (r : Reg) (ha : r.a = 0) :
    Reach (code k b) ⟨3,r⟩ ⟨haltPC (nested b),{r with a:=r.c,z:=true,carry:=false}⟩ := by
  let q : Reg := {r with z:=true,carry:=false}
  have ht : execOp .testState 3 ⟨3,r⟩ = some ⟨6,q⟩ := by
    change some (State.mk 6 {r with z:=decide (r.a=0),carry:=false}) = _
    rw [decide_eq_true ha]
  cases b with
  | zero =>
    refine hopOp (t:=⟨6,q⟩) rfl ht ?_
    refine hopOp (op:=.jz 31) (len:=2) (t:=⟨31,q⟩) rfl rfl ?_
    exact hopOp (op:=.returnCount) (len:=3) rfl rfl (.refl _)
  | succ b =>
    refine hopOp (t:=⟨6,q⟩) rfl ht ?_
    refine hopOp (op:=.jz 42) (len:=2) (t:=⟨42,q⟩) rfl rfl ?_
    exact hopOp (op:=.returnCount) (len:=3) rfl rfl (.refl _)

-- Induction over the mathematical fuel constructs a finite sequence of
-- individual machine steps and the identical abstract iteration count.
theorem simulate (k b fuel : Nat) (r : Reg) (hk : 0 < k)
    (hk32 : k < 2147483648) (hb : b+1 < 4294967296)
    (hx : r.a < wordLimit) (hf : r.a ≤ fuel) (hc : r.c+fuel < wordLimit) :
    ∃ c out, run k (b+1) fuel r.a = some (0,c) ∧
      Reach (code k b) ⟨3,r⟩ ⟨haltPC (nested b),out⟩ ∧
      out.a = r.c+c ∧ c ≤ r.a := by
  induction fuel generalizing r with
  | zero =>
    have hz := Nat.eq_zero_of_le_zero hf
    refine ⟨0,{r with a:=r.c,z:=true,carry:=false},?_,halt_exec k b r hz,rfl,Nat.zero_le _⟩
    change (if r.a=0 then some (0,0) else none) = _
    rw [if_pos hz]
  | succ fuel ih =>
    by_cases hz : r.a = 0
    · refine ⟨0,{r with a:=r.c,z:=true,carry:=false},?_,halt_exec k b r hz,rfl,Nat.zero_le _⟩
      change (if r.a=0 then some (0,0) else _) = _
      rw [if_pos hz]
    · have hn := Nat.zero_lt_of_ne_zero hz
      have hc1 : r.c+1 < wordLimit :=
        Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le fuel)) r.c) hc
      obtain ⟨w,hr,ha,hcount⟩ := outer_exec k b r hk32 hb hn hc1
      have hd := inner_decreases k b r.a hk hn
      have hwa : w.a < r.a := ha.symm ▸ hd
      have hwf := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hwa hf)
      have hwc : w.c+fuel < wordLimit := by
        rw [hcount,Nat.add_assoc,Nat.add_comm 1 fuel]
        exact hc
      obtain ⟨c,out,hre,hreach,hval,hlim⟩ := ih w (Nat.lt_trans hwa hx) hwf hwc
      refine ⟨c+1,out,?_,Reach.append hr hreach,?_,Nat.le_trans (Nat.succ_le_succ hlim) hwa⟩
      · change (if r.a=0 then some (0,0) else do
          let y ← checkedInner k (b+1) r.a
          let (z,c) ← run k (b+1) fuel y
          some (z,c+1)) = _
        rw [if_neg hz,inner_checked k (b+1) r.a hx]
        change (do let (z,c) ← run k (b+1) fuel (inner k (b+1) r.a); some (z,c+1)) = _
        rw [← ha, hre]
        rfl
      · rw [hval,hcount,Nat.add_assoc,Nat.add_comm 1 c]

theorem machine_ok (k b n : Nat) (r : Reg) (hk : 0 < k)
    (hk32 : k < 2147483648) (hb : b+1 < 4294967296)
    (hn : n < wordLimit) (ha : r.a=n) :
    ∃ c out, run k (b+1) n n = some (0,c) ∧
      Reach (code k b) ⟨0,r⟩ ⟨haltPC (nested b),out⟩ ∧
      out.a = c ∧ out.sp = r.sp ∧ c ≤ n ∧
      stepMachine (code k b) ⟨haltPC (nested b),out⟩ = none := by
  let q : Reg := {r with c:=0,z:=true,carry:=false}
  have hqa : q.a ≤ n := ha ▸ Nat.le_refl _
  have hqw : q.a < wordLimit := ha.symm ▸ hn
  obtain ⟨c,out,h,hr,hval,hlim⟩ := simulate k b n q hk hk32 hb hqw hqa ((Nat.zero_add n).symm ▸ hn)
  have hentry : Reach (code k b) ⟨0,r⟩ ⟨3,q⟩ := by
    cases b
    · exact hopOp (op:=.clearCount) (len:=3) rfl rfl (.refl _)
    · exact hopOp (op:=.clearCount) (len:=3) rfl rfl (.refl _)
  have hall := Reach.append hentry hr
  have hhalt : stepMachine (code k b) ⟨haltPC (nested b),out⟩ = none := by
    cases b <;> rfl
  exact ⟨c,out,ha ▸ h,hall,(Nat.zero_add c) ▸ hval,
    reach_sp hall,ha ▸ hlim,hhalt⟩

-- Translation validation: decode the exact bytes to the checked instruction
-- program; no Rust-proposed opcode list is accepted without this equality.
theorem bytes_machine_ok (bytes : List Nat) (k b n : Nat) (r : Reg)
    (hd : decodeAll bytes.length 0 bytes = some (code k b))
    (hk : 0 < k) (hk32 : k < 2147483648) (hb : b+1 < 4294967296)
    (hn : n < wordLimit) (ha : r.a=n) :
    ∃ p c out, decodeAll bytes.length 0 bytes = some p ∧
      run k (b+1) n n = some (0,c) ∧
      Reach p ⟨0,r⟩ ⟨haltPC (nested b),out⟩ ∧
      out.a = c ∧ out.sp = r.sp ∧ c ≤ n ∧
      stepMachine p ⟨haltPC (nested b),out⟩ = none := by
  obtain ⟨c,out,hr,hreach,hv,hs,hc,hh⟩ := machine_ok k b n r hk hk32 hb hn ha
  exact ⟨code k b,c,out,hd,hr,hreach,hv,hs,hc,hh⟩

#print axioms simulate
#print axioms machine_ok
#print axioms bytes_machine_ok
#print axioms inner_exec
#print axioms outer_exec
#print axioms halt_exec
#print axioms body_at
#print axioms body_exec
#print axioms Reach.append
#print axioms hopOp
#print axioms exec_sp
#print axioms step_sp
#print axioms reach_sp
end NiyamWhileMachine
