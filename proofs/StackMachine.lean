-- M8.5: bounded 16-byte native stack frame, two owned U64 slots.
namespace NiyamStackMachine
def wordLimit : Nat := 18446744073709551616

inductive Slot where | first | second deriving DecidableEq
def offset : Slot → Nat | .first => 0 | .second => 8
def select (s : Slot) (a b : Nat) : Nat :=
  match s with | .first => a | .second => b

inductive Op where
  | alloc | store (s : Slot) | add (k : Nat) | load (s : Slot)
  | cmp (p : Nat) | jae (target : Nat) | jump (target : Nat) | release
  deriving DecidableEq
abbrev Code := List (Nat × (Op × Nat))

def imm (a b c d : Nat) := a + 256*b + 65536*c + 16777216*d
def slot (d : Nat) : Option Slot :=
  if d = 0 then some .first else if d = 8 then some .second else none
def rel (pc d : Nat) : Option Nat :=
  if d < 128 then some (pc+2+d)
  else if d < 256 && 256-d ≤ pc+2 then some (pc+2-(256-d)) else none

def one (pc : Nat) (bs : List Nat) : Option (Op × Nat) :=
  match bs with
  | 72::131::236::16::_ => some (.alloc,4)
  | 72::137::68::36::d::_ => (slot d).map (fun s => (.store s,5))
  | 72::5::a::b::c::d::_ => some (.add (imm a b c d),6)
  | 72::139::68::36::d::_ => (slot d).map (fun s => (.load s,5))
  | 72::61::a::b::c::d::_ => some (.cmp (imm a b c d),6)
  | 115::d::_ => (rel pc d).map (fun t => (.jae t,2))
  | 235::d::_ => (rel pc d).map (fun t => (.jump t,2))
  | 72::131::196::16::_ => some (.release,4)
  | _ => none

def decodeAll : Nat → Nat → List Nat → Option Code
  | 0, _, bs => if bs.isEmpty then some [] else none
  | fuel+1, pc, bs => if bs.isEmpty then some [] else do
      let (op,len) ← one pc bs
      let rest ← decodeAll fuel (pc+len) (bs.drop len)
      some ((pc,(op,len))::rest)

def code (k p : Nat) (g t e : Slot) : Code :=
  [(0,(.alloc,4)), (4,(.store .first,5)), (9,(.add k,6)),
   (15,(.store .second,5)), (20,(.load g,5)), (25,(.cmp p,6)),
   (31,(.jae 40,2)), (33,(.load t,5)), (38,(.jump 45,2)),
   (40,(.load e,5)), (45,(.release,4))]

def fetch : Code → Nat → Option (Op × Nat)
  | [], _ => none
  | (a,op)::rest, pc => if a=pc then some op else fetch rest pc

structure Frame where
  low : Nat
  a : Option Nat
  b : Option Nat
  deriving Repr
def Frame.read (f : Frame) : Slot → Option Nat
  | .first => f.a | .second => f.b
def Frame.write (f : Frame) (s : Slot) (v : Nat) : Frame :=
  match s with | .first => {f with a:=some v} | .second => {f with b:=some v}

structure State where
  pc : Nat
  rax : Nat
  rsp : Nat
  entry : Nat
  frame : Option Frame
  carry : Bool
  deriving Repr

def owns (s : State) (f : Frame) : Prop :=
  f.low = s.rsp ∧ f.low+16 = s.entry ∧ s.entry < wordLimit ∧ f.low % 8 = 0
instance (s : State) (f : Frame) : Decidable (owns s f) := by unfold owns; infer_instance

-- The frame is uniquely owned by this core; no external references
-- enter the model. A released frame is no longer accessible.
def exec (op : Op) (len : Nat) (s : State) : Option State :=
  let next := s.pc+len
  match op with
  | .alloc =>
    if s.frame.isNone && s.rsp = s.entry && 16 ≤ s.rsp &&
        s.rsp < wordLimit && (s.rsp-16)%8 = 0 then
      some {s with pc:=next,rsp:=s.rsp-16,frame:=some ⟨s.rsp-16,none,none⟩}
    else none
  | .store d =>
    match s.frame with
    | none => none
    | some f => if owns s f ∧ s.rax < wordLimit then
        some {s with pc:=next,frame:=some (f.write d s.rax)} else none
  | .load d =>
    match s.frame with
    | none => none
    | some f => if owns s f then do
        let v ← f.read d
        if v < wordLimit then some {s with pc:=next,rax:=v} else none
      else none
  | .add k => if k < 2147483648 ∧ s.rax+k < wordLimit then
      some {s with pc:=next,rax:=s.rax+k} else none
  | .cmp p => if p < 2147483648 then
      some {s with pc:=next,carry:=decide (s.rax<p)} else none
  | .jae target => some {s with pc:=if s.carry then next else target}
  | .jump target => some {s with pc:=target}
  | .release =>
    match s.frame with
    | none => none
    | some f => if owns s f then
        some {s with pc:=next,rsp:=s.rsp+16,frame:=none} else none

def step (p : Code) (s : State) : Option State := do
  let (op,len) ← fetch p s.pc
  exec op len s

inductive Reach (p : Code) : State → State → Prop
  | refl (s) : Reach p s s
  | hop {s t u} : step p s = some t → Reach p t u → Reach p s u

theorem hopOp {p : Code} {s t u : State} {op : Op} {len : Nat}
    (h : fetch p s.pc = some (op,len)) (e : exec op len s = some t)
    (rest : Reach p t u) : Reach p s u := by
  apply Reach.hop (t:=t)
  · unfold step
    rw [h]
    exact e
  · exact rest

def AddressSafe (s : State) (f : Frame) (d : Slot) : Prop :=
  f.low ≤ s.rsp+offset d ∧ s.rsp+offset d+8 ≤ s.entry ∧
  s.entry < wordLimit ∧ f.low%8=0 ∧ offset d%8=0

theorem owned_address (s : State) (f : Frame) (d : Slot) (h : owns s f) :
    AddressSafe s f d := by
  obtain ⟨hl,he,hw,ha⟩ := h
  cases d
  · exact ⟨hl ▸ Nat.le_refl _, hl ▸ he ▸ Nat.add_le_add_left (by decide : 8≤16) f.low,hw,ha,rfl⟩
  · exact ⟨hl ▸ Nat.le_add_right _ _, hl ▸ he ▸ Nat.le_refl _,hw,ha,rfl⟩

-- Successful memory instructions necessarily use a live in-frame slot.
-- Every successful read has an initialized, bounded word.
def AccessSafe (s : State) (op : Op) : Prop :=
  match op with
  | .store d => ∃ f, s.frame=some f ∧ owns s f ∧ AddressSafe s f d
  | .load d => ∃ f v, s.frame=some f ∧ owns s f ∧ AddressSafe s f d ∧ f.read d=some v ∧ v<wordLimit
  | _ => True

theorem exec_safe (op : Op) (len : Nat) (s t : State) (h : exec op len s = some t) : AccessSafe s op := by
  cases op
  case store d =>
    change (match s.frame with
      | none => none
      | some f => if owns s f ∧ s.rax < wordLimit then
          some {s with pc:=s.pc+len,frame:=some (f.write d s.rax)} else none) = some t at h
    cases hf : s.frame with
    | none => rw [hf] at h; contradiction
    | some f =>
      rw [hf] at h
      change (if owns s f ∧ s.rax < wordLimit then some _ else none) = _ at h
      by_cases ho : owns s f ∧ s.rax < wordLimit
      · exact ⟨f,hf,ho.1,owned_address s f d ho.1⟩
      · rw [if_neg ho] at h; contradiction
  case load d =>
    change (match s.frame with
      | none => none
      | some f => if owns s f then do
          let v ← f.read d
          if v < wordLimit then some {s with pc:=s.pc+len,rax:=v} else none
        else none) = some t at h
    cases hf : s.frame with
    | none => rw [hf] at h; contradiction
    | some f =>
      rw [hf] at h
      change (if owns s f then _ else none) = _ at h
      by_cases ho : owns s f
      · rw [if_pos ho] at h
        cases hv : f.read d with
        | none => rw [hv] at h; contradiction
        | some v =>
          rw [hv] at h
          change (if v < wordLimit then some _ else none) = _ at h
          by_cases hw : v < wordLimit
          · exact ⟨f,v,hf,ho,owned_address s f d ho,hv,hw⟩
          · rw [if_neg hw] at h; contradiction
      · rw [if_neg ho] at h; contradiction
  all_goals exact True.intro

theorem step_safe {p s t} (h : step p s = some t) :
    ∃ op len, fetch p s.pc = some (op,len) ∧ AccessSafe s op := by
  unfold step at h
  cases hf : fetch p s.pc with
  | none => rw [hf] at h; contradiction
  | some v => rw [hf] at h; exact ⟨v.1,v.2,rfl,exec_safe v.1 v.2 s t h⟩

-- SafeReach is an explicit execution trace with safety at every edge,
-- not merely an end-state check.
inductive SafeReach (p : Code) : State → State → Prop
  | refl (s) : SafeReach p s s
  | hop {s t u} (op : Op) (len : Nat) :
      fetch p s.pc = some (op,len) → AccessSafe s op →
      exec op len s = some t → SafeReach p t u → SafeReach p s u

theorem all_accesses {p s t} (h : Reach p s t) : SafeReach p s t := by
  induction h with
  | refl => exact .refl _
  | hop hs _ ih =>
    obtain ⟨op,len,hf,ha⟩ := step_safe hs
    unfold step at hs
    rw [hf] at hs
    exact .hop op len hf ha hs ih

def live (pc x base : Nat) (a b : Option Nat) (cf : Bool) : State :=
  ⟨pc,x,base,base+16,some ⟨base,a,b⟩,cf⟩
def closed (pc x entry : Nat) (cf : Bool) : State :=
  ⟨pc,x,entry,entry,none,cf⟩

theorem live_owns (pc x base : Nat) (a b : Option Nat) (cf : Bool)
    (ha : base%8=0) (hw : base+16<wordLimit) :
    owns (live pc x base a b cf) ⟨base,a,b⟩ := ⟨rfl,rfl,hw,ha⟩

theorem alloc_ok (n base : Nat) (ha : base%8=0) (hw : base+16<wordLimit) :
    exec .alloc 4 (closed 0 n (base+16) false) =
      some (live 4 n base none none false) := by
  change (if (true && decide (base+16=base+16) && decide (16≤base+16) &&
    decide (base+16<wordLimit) && decide (base%8=0))
    then some (live 4 n base none none false) else none) = _
  rw [decide_eq_true (Nat.le_add_left 16 base), decide_eq_true (show base+16=base+16 from rfl), decide_eq_true hw, decide_eq_true ha]
  rfl

theorem store_first (n base : Nat) (ha : base%8=0) (hw : base+16<wordLimit)
    (hn : n<wordLimit) :
    exec (.store .first) 5 (live 4 n base none none false) =
      some (live 9 n base (some n) none false) := by
  change (if owns (live 4 n base none none false) ⟨base,none,none⟩ ∧ n<wordLimit
    then some (live 9 n base (some n) none false) else none) = _
  rw [if_pos ⟨live_owns _ _ _ _ _ _ ha hw,hn⟩]

theorem add_ok (n k base : Nat) (hk : k<2147483648) (hn : n+k<wordLimit) :
    exec (.add k) 6 (live 9 n base (some n) none false) =
    some (live 15 (n+k) base (some n) none false) := by
  change (if k<2147483648 ∧ n+k<wordLimit then some (live 15 (n+k) base (some n) none false) else none) = _
  rw [if_pos ⟨hk,hn⟩]

theorem store_second (n k base : Nat) (ha : base%8=0) (hw : base+16<wordLimit)
    (hn : n+k<wordLimit) :
    exec (.store .second) 5 (live 15 (n+k) base (some n) none false) =
      some (live 20 (n+k) base (some n) (some (n+k)) false) := by
  change (if owns (live 15 (n+k) base (some n) none false) ⟨base,some n,none⟩ ∧ n+k<wordLimit
    then some (live 20 (n+k) base (some n) (some (n+k)) false) else none) = _
  rw [if_pos ⟨live_owns _ _ _ _ _ _ ha hw,hn⟩]

theorem select_le (s : Slot) (n k : Nat) : select s n (n+k) ≤ n+k := by
  cases s
  · exact Nat.le_add_right _ _
  · exact Nat.le_refl _

theorem read_ok (s : Slot) (pc x base n k : Nat) (cf : Bool)
    (ha : base%8=0) (hw : base+16<wordLimit) (hn : n+k<wordLimit) :
    exec (.load s) 5 (live pc x base (some n) (some (n+k)) cf) =
      some (live (pc+5) (select s n (n+k)) base (some n) (some (n+k)) cf) := by
  let f : Frame := ⟨base,some n,some (n+k)⟩
  have ho := live_owns pc x base (some n) (some (n+k)) cf ha hw
  have hv : f.read s = some (select s n (n+k)) := by cases s <;> rfl
  change (if owns (live pc x base (some n) (some (n+k)) cf) f then do
    let v ← f.read s
    if v<wordLimit then some (live (pc+5) v base (some n) (some (n+k)) cf) else none
    else none) = _
  rw [if_pos ho,hv]
  change (if select s n (n+k)<wordLimit then some _ else none) = _
  rw [if_pos (Nat.lt_of_le_of_lt (select_le s n k) hn)]

theorem release_ok (x base n k : Nat) (cf : Bool) (ha : base%8=0) (hw : base+16<wordLimit) :
    exec .release 4 (live 45 x base (some n) (some (n+k)) cf) =
      some (closed 49 x (base+16) cf) := by
  change (if owns (live 45 x base (some n) (some (n+k)) cf) ⟨base,some n,some (n+k)⟩ then
    some (closed 49 x (base+16) cf) else none) = _
  rw [if_pos (live_owns _ _ _ _ _ _ ha hw)]

def result (n k p : Nat) (g t e : Slot) : Nat :=
  if select g n (n+k)<p then select t n (n+k) else select e n (n+k)

theorem result_bound (n k p : Nat) (g t e : Slot) : result n k p g t e ≤ n+k := by
  unfold result
  split
  · exact select_le t n k
  · exact select_le e n k

-- The exact decoded instruction trace: both branches share release at PC45.
theorem machine_ok (n k p base : Nat) (g t e : Slot)
    (hk : k<2147483648) (hp : p<2147483648) (ha : base%8=0)
    (hw : base+16<wordLimit) (hn : n+k<wordLimit) :
    Reach (code k p g t e) (closed 0 n (base+16) false)
      (closed 49 (result n k p g t e) (base+16) (decide (select g n (n+k)<p))) := by
  refine hopOp (t:=live 4 n base none none false) rfl (alloc_ok n base ha hw) ?_
  refine hopOp (t:=live 9 n base (some n) none false) rfl
    (store_first n base ha hw (Nat.lt_of_le_of_lt (Nat.le_add_right n k) hn)) ?_
  refine hopOp (t:=live 15 (n+k) base (some n) none false) rfl (add_ok n k base hk hn) ?_
  refine hopOp (t:=live 20 (n+k) base (some n) (some (n+k)) false) rfl (store_second n k base ha hw hn) ?_
  let x := select g n (n+k)
  refine hopOp (t:=live 25 x base (some n) (some (n+k)) false) rfl (read_ok g 20 (n+k) base n k false ha hw hn) ?_
  refine hopOp (op:=.cmp p) (len:=6) (t:=live 31 x base (some n) (some (n+k)) (decide (x<p))) rfl ?_ ?_
  · change (if p<2147483648 then some (live 31 x base (some n) (some (n+k)) (decide (x<p))) else none) = _
    rw [if_pos hp]
  · by_cases h : x<p
    · change Reach (code k p g t e) (live 31 x base (some n) (some (n+k)) (decide (x<p)))
        (closed 49 (result n k p g t e) (base+16) (decide (x<p)))
      rw [decide_eq_true h]
      refine hopOp (op:=.jae 40) (len:=2) (t:=live 33 x base (some n) (some (n+k)) true) rfl rfl ?_
      let y := select t n (n+k)
      refine hopOp (t:=live 38 y base (some n) (some (n+k)) true) rfl (read_ok t 33 x base n k true ha hw hn) ?_
      refine hopOp (op:=.jump 45) (len:=2) (t:=live 45 y base (some n) (some (n+k)) true) rfl rfl ?_
      refine hopOp (t:=closed 49 y (base+16) true) rfl (release_ok y base n k true ha hw) ?_
      unfold result
      change Reach _ _ (closed 49 (if x<p then y else _) (base+16) true)
      rw [if_pos h]
      exact .refl _
    · change Reach (code k p g t e) (live 31 x base (some n) (some (n+k)) (decide (x<p)))
        (closed 49 (result n k p g t e) (base+16) (decide (x<p)))
      rw [decide_eq_false h]
      refine hopOp (op:=.jae 40) (len:=2) (t:=live 40 x base (some n) (some (n+k)) false) rfl rfl ?_
      let y := select e n (n+k)
      refine hopOp (t:=live 45 y base (some n) (some (n+k)) false) rfl (read_ok e 40 x base n k false ha hw hn) ?_
      refine hopOp (t:=closed 49 y (base+16) false) rfl (release_ok y base n k false ha hw) ?_
      unfold result
      change Reach _ _ (closed 49 (if x<p then _ else y) (base+16) false)
      rw [if_neg h]
      exact .refl _

theorem bytes_ok (bytes : List Nat) (n k p base : Nat) (g t e : Slot)
    (hd : decodeAll bytes.length 0 bytes = some (code k p g t e))
    (hk : k<2147483648) (hp : p<2147483648)
    (ha : base%8=0) (hw : base+16<wordLimit) (hn : n+k<wordLimit) :
    ∃ ops out, decodeAll bytes.length 0 bytes = some ops ∧
      SafeReach ops (closed 0 n (base+16) false) out ∧
      out.rax = result n k p g t e ∧ out.rsp = base+16 ∧
      out.frame = none ∧ step ops out = none := by
  let out := closed 49 (result n k p g t e) (base+16) (decide (select g n (n+k)<p))
  exact ⟨code k p g t e,out,hd,all_accesses (machine_ok n k p base g t e hk hp ha hw hn),rfl,rfl,rfl,rfl⟩

-- Adversarial model cases: before initialization, after release,
-- duplicate allocation, and a displacement outside the two-slot frame.
example : exec (.load .first) 5 (live 4 7 16 none none false) = none := rfl
example : exec (.load .first) 5 (closed 49 7 32 false) = none := rfl
example : exec .release 4 (closed 49 7 32 false) = none := rfl
example : exec .alloc 4 (live 4 7 16 none none false) = none := rfl
example : one 0 [72,139,68,36,16] = none := rfl
example : one 0 [72,137,68,36,255] = none := rfl
example (base : Nat) : base+offset .first+8 ≤ base+offset .second := Nat.le_refl _

#print axioms live_owns
#print axioms alloc_ok
#print axioms store_first
#print axioms add_ok
#print axioms store_second
#print axioms select_le
#print axioms read_ok
#print axioms release_ok
#print axioms result_bound
#print axioms machine_ok
#print axioms bytes_ok
#print axioms hopOp
#print axioms owned_address
#print axioms exec_safe
#print axioms step_safe
#print axioms all_accesses
end NiyamStackMachine
