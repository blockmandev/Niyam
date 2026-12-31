-- Append after Core.lean and Runtime.lean.
-- Independent executable-byte decoder for the bounded forward-control-flow x86-64 subset.
-- Abstract stack slots assume mapped writable stack memory; OS/ELF loader and
-- output formatting are intentionally outside this model.
namespace NiyamNative

def modulus : Nat := 2 ^ 64

def addWord (a b : Nat) : Nat × Bool :=
  if a + b < modulus then (a + b, false) else ((a + b) % modulus, true)

def subWord (a b : Nat) : Nat × Bool :=
  (if b ≤ a then a - b else modulus + a - b, decide (a < b))

def mulWord (a b : Nat) : Nat × Nat × Bool :=
  if a * b < modulus then (a * b, 0, false) else ((a * b) % modulus, (a * b) / modulus, true)

theorem add_no_wrap (a b : Nat) (h : a + b < modulus) :
    addWord a b = (a + b, false) := by
  unfold addWord
  rw [if_pos h]

theorem sub_no_borrow (a b : Nat) (h : b ≤ a) :
    subWord a b = (a - b, false) := by
  unfold subWord
  rw [if_pos h, decide_eq_false (Nat.not_lt_of_ge h)]

theorem mul_no_wrap (a b : Nat) (h : a * b < modulus) :
    mulWord a b = (a * b, 0, false) := by
  unfold mulWord
  rw [if_pos h]

theorem add_carry (a b : Nat) (h : modulus ≤ a + b) :
    (addWord a b).2 = true := by
  unfold addWord
  rw [if_neg (Nat.not_lt_of_ge h)]

theorem sub_borrow (a b : Nat) (h : a < b) :
    (subWord a b).2 = true := by
  exact decide_eq_true h

theorem mul_carry (a b : Nat) (h : modulus ≤ a * b) :
    (mulWord a b).2.2 = true := by
  unfold mulWord
  rw [if_neg (Nat.not_lt_of_ge h)]

def numericResult : Except Niyam.Fault Niyam.Value → Option Nat
  | .ok (.num n) => some n.val
  | _ => none

theorem add_agrees (a b : Fin Niyam.limit) (h : a.val + b.val < Niyam.limit) :
    numericResult (Niyam.binary .add (.num a) (.num b)) =
      some (addWord a.val b.val).1 := by
  change numericResult (Niyam.checkedNat (a.val + b.val)) = _
  unfold Niyam.checkedNat
  rw [dif_pos h, add_no_wrap a.val b.val h]
  rfl

theorem sub_agrees (a b : Fin Niyam.limit) (h : b.val ≤ a.val) :
    numericResult (Niyam.binary .sub (.num a) (.num b)) =
      some (subWord a.val b.val).1 := by
  change numericResult (if b.val ≤ a.val then Niyam.checkedNat (a.val - b.val)
    else .error .range) = _
  have hr : a.val - b.val < Niyam.limit := Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt
  rw [if_pos h, sub_no_borrow a.val b.val h]
  unfold Niyam.checkedNat
  rw [dif_pos hr]
  rfl

theorem mul_agrees (a b : Fin Niyam.limit) (h : a.val * b.val < Niyam.limit) :
    numericResult (Niyam.binary .mul (.num a) (.num b)) =
      some (mulWord a.val b.val).1 := by
  change numericResult (Niyam.checkedNat (a.val * b.val)) = _
  unfold Niyam.checkedNat
  rw [dif_pos h, mul_no_wrap a.val b.val h]
  rfl

#print axioms add_agrees
#print axioms sub_agrees
#print axioms mul_agrees

def boolWord (b : Bool) : Nat := if b then 1 else 0

def condition (cc a b : Nat) : Option Bool :=
  match cc with
  | 0x94 => some (a == b)
  | 0x95 => some (a != b)
  | 0x92 => some (decide (a < b))
  | 0x96 => some (decide (a ≤ b))
  | 0x97 => some (decide (b < a))
  | 0x93 => some (decide (b ≤ a))
  | _ => none

theorem bool_not (b : Bool) : 1 - boolWord b = boolWord (!b) := by
  cases b <;> rfl

#print axioms bool_not

structure State where
  pc : Nat
  rax : Option Nat := none
  rcx : Option Nat := none
  rdx : Option Nat := none
  cf : Option Bool := none
  zf : Option Bool := none
  stack : List Nat := []

def le : List Nat → Nat
  | [] => 0
  | b :: bs => b + 256 * le bs

def advance (s : State) (n : Nat) : State := { s with pc := s.pc + n }

/-- Decode and execute a `0x48`-prefixed (REX.W) instruction in the modeled subset. -/
def stepRexW (rest : List Nat) (s : State) : Option State :=
  match rest with
  | b1 :: r1 =>
    match b1 with
    | 0xb8 =>
      match r1 with
      | a :: b :: c :: d :: e :: f :: g :: h :: _ =>
        let n := le [a,b,c,d,e,f,g,h]
        if n < modulus then some (advance { s with rax := some n } 10) else none
      | _ => none
    | 0x81 =>
      match r1 with
      | 0xc4 :: a :: b :: c :: d :: _ =>
        let n := le [a,b,c,d]
        if n < 2147483648 ∧ n % 8 = 0 ∧ n / 8 ≤ s.stack.length then
          some (advance { s with stack := s.stack.drop (n / 8), cf := none, zf := none } 7)
        else none
      | _ => none
    | 0x01 =>
      match r1 with
      | 0xc8 :: _ => do
        let a ← s.rax
        let b ← s.rcx
        let (v, cf) := addWord a b
        some (advance { s with rax := some v, cf := some cf, zf := some (v == 0) } 3)
      | _ => none
    | 0x29 =>
      match r1 with
      | 0xc8 :: _ => do
        let a ← s.rax
        let b ← s.rcx
        let (v, cf) := subWord a b
        some (advance { s with rax := some v, cf := some cf, zf := some (v == 0) } 3)
      | _ => none
    | 0xf7 =>
      match r1 with
      | b2 :: _ =>
        match b2 with
        | 0xe1 => do
          let a ← s.rax
          let b ← s.rcx
          let (lo, hi, cf) := mulWord a b
          some (advance { s with rax := some lo, rdx := some hi, cf := some cf, zf := none } 3)
        | 0xf1 => do
          let hi ← s.rdx
          let lo ← s.rax
          let b ← s.rcx
          let dividend := hi * modulus + lo
          if b != 0 && decide (dividend / b < modulus) then
            some (advance { s with rax := some (dividend / b), rdx := some (dividend % b), cf := none, zf := none } 3)
          else none
        | _ => none
      | [] => none
    | 0x85 =>
      match r1 with
      | b2 :: _ =>
        match b2 with
        | 0xc9 => do
          let b ← s.rcx
          some (advance { s with cf := some false, zf := some (b == 0) } 3)
        | 0xc0 => do
          let a ← s.rax
          some (advance { s with cf := some false, zf := some (a == 0) } 3)
        | _ => none
      | [] => none
    | 0x83 =>
      match r1 with
      | 0xf0 :: 1 :: _ => do
        let a ← s.rax
        if a ≤ 1 then
          let v := 1 - a
          some (advance { s with rax := some v, cf := some false, zf := some (v == 0) } 4)
        else none
      | _ => none
    | 0x39 =>
      match r1 with
      | 0xc8 :: 0x0f :: cc :: 0xc0 :: 0x0f :: 0xb6 :: 0xc0 :: _ => do
        let a ← s.rax
        let b ← s.rcx
        let v ← condition cc a b
        some (advance { s with rax := some (boolWord v), cf := some (decide (a < b)), zf := some (a == b) } 9)
      | _ => none
    | 0x89 =>
      match r1 with
      | 0xd0 :: _ => do
        let v ← s.rdx
        some (advance { s with rax := some v } 3)
      | _ => none
    | _ => none
  | [] => none

/-- Only accepting arithmetic guard paths are interpreted; ordinary conditional
    branches may take either direction. A taken fault guard,
    wrong displacement, unsupported encoding, stack underflow or bad division
    rejects the certificate. The fault stub is separately matched exactly. -/
def step (bytes : List Nat) (fault : Nat) (s : State) : Option State :=
  match bytes.drop s.pc with
  | [] => none
  | b0 :: rest =>
    match b0 with
    | 0x6a =>
      match rest with
      | n :: _ => if n < 128 then some (advance { s with stack := n :: s.stack } 2) else none
      | [] => none
    | 0x68 =>
      match rest with
      | a :: b :: c :: d :: _ =>
        let n := le [a,b,c,d]
        if n < 2147483648 then some (advance { s with stack := n :: s.stack } 5) else none
      | _ => none
    | 0x48 => stepRexW rest s
    | 0x50 => do
      let v ← s.rax
      some (advance { s with stack := v :: s.stack } 1)
    | 0x58 =>
      match s.stack with
      | a :: xs => some (advance { s with rax := some a, stack := xs } 1)
      | [] => none
    | 0x59 =>
      match s.stack with
      | a :: xs => some (advance { s with rcx := some a, stack := xs } 1)
      | [] => none
    | 0xff =>
      match rest with
      | 0xb4 :: 0x24 :: a :: b :: c :: d :: _ =>
        let n := le [a,b,c,d]
        if n < 2147483648 ∧ n % 8 = 0 then
          match s.stack[n / 8]? with
          | some v => some (advance { s with stack := v :: s.stack } 7)
          | none => none
        else none
      | _ => none
    | 0x31 =>
      match rest with
      | 0xd2 :: _ => some (advance { s with rdx := some 0, cf := some false, zf := some true } 2)
      | _ => none
    | 0x0f =>
      match rest with
      | cc :: a :: b :: c :: d :: _ =>
        let rel := le [a,b,c,d]
        let target := s.pc + 6 + rel
        if rel ≥ 2147483648 then none
        else if target = fault then
          if (cc == 0x82 && s.cf == some false) || (cc == 0x84 && s.zf == some false) then
            some (advance s 6)
          else none
        else if cc == 0x84 then do
          let z ← s.zf
          some (if z then { s with pc := target } else advance s 6)
        else none
      | _ => none
    | 0xe9 =>
      match rest with
      | a :: b :: c :: d :: _ =>
        let rel := le [a,b,c,d]
        if rel < 2147483648 then some (advance s (5 + rel)) else none
      | _ => none
    | _ => none

/-- Model only the bounded calculation prefix, stopping at the exact declared
    output-adapter boundary. Reject jumps/decoding crossing that boundary. -/
def run (bytes : List Nat) (stop fault : Nat) : Nat → State → Option State
  | 0, s => if s.pc = stop then some s else none
  | fuel + 1, s =>
    if s.pc = stop then some s
    else if s.pc < stop then do
      let t ← step bytes fault s
      if t.pc ≤ stop then run bytes stop fault fuel t else none
    else none

-- Structural pass: decode every instruction (including untaken branches), then
-- propagate stack depths through the acyclic CFG. Comparison groups are atomic.
inductive Flow where
  | next
  | cond (target : Nat)
  | jump (target : Nat)

structure Shape where
  width : Nat
  need : Nat := 0
  pops : Nat := 0
  pushes : Nat := 0
  flow : Flow := .next

def shapeAt (bytes : List Nat) (fault pc : Nat) : Option Shape :=
  match bytes.drop pc with
  | 0x6a :: n :: _ =>
    if n < 128 then some { width := 2, pushes := 1 } else none
  | 0x68 :: a :: b :: c :: d :: _ =>
    if le [a,b,c,d] < 2147483648 then some { width := 5, pushes := 1 } else none
  | 0x48 :: 0xb8 :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    some { width := 10 }
  | 0x50 :: _ => some { width := 1, pushes := 1 }
  | 0x58 :: _ | 0x59 :: _ => some { width := 1, need := 1, pops := 1 }
  | 0xff :: 0xb4 :: 0x24 :: a :: b :: c :: d :: _ =>
    let n := le [a,b,c,d]
    if n < 2147483648 ∧ n % 8 = 0 then
      some { width := 7, need := n / 8 + 1, pushes := 1 }
    else none
  | 0x48 :: 0x81 :: 0xc4 :: a :: b :: c :: d :: _ =>
    let n := le [a,b,c,d]
    if n < 2147483648 ∧ n % 8 = 0 then
      some { width := 7, need := n / 8, pops := n / 8 }
    else none
  | 0x48 :: 0x01 :: 0xc8 :: _
  | 0x48 :: 0x29 :: 0xc8 :: _
  | 0x48 :: 0xf7 :: 0xe1 :: _
  | 0x48 :: 0x85 :: 0xc9 :: _
  | 0x48 :: 0x85 :: 0xc0 :: _
  | 0x48 :: 0xf7 :: 0xf1 :: _
  | 0x48 :: 0x89 :: 0xd0 :: _ => some { width := 3 }
  | 0x31 :: 0xd2 :: _ => some { width := 2 }
  | 0x48 :: 0x83 :: 0xf0 :: 1 :: _ => some { width := 4 }
  | 0x48 :: 0x39 :: 0xc8 :: 0x0f :: cc :: 0xc0 :: 0x0f :: 0xb6 :: 0xc0 :: _ =>
    if (condition cc 0 0).isSome then some { width := 9 } else none
  | 0x0f :: cc :: a :: b :: c :: d :: _ =>
    let rel := le [a,b,c,d]
    let target := pc + 6 + rel
    if rel ≥ 2147483648 then none
    else if target = fault && (cc == 0x82 || cc == 0x84) then some { width := 6 }
    else if cc == 0x84 then some { width := 6, flow := .cond target }
    else none
  | 0xe9 :: a :: b :: c :: d :: _ =>
    let rel := le [a,b,c,d]
    if rel < 2147483648 then some { width := 5, flow := .jump (pc + 5 + rel) }
    else none
  | _ => none

def scan (bytes : List Nat) (stop fault : Nat) : Nat → Nat → Option (List (Nat × Shape))
  | 0, pc => if pc = stop then some [] else none
  | fuel + 1, pc =>
    if pc = stop then some []
    else if pc < stop then do
      let sh ← shapeAt bytes fault pc
      if pc + sh.width ≤ stop then
        let rest ← scan bytes stop fault fuel (pc + sh.width)
        some ((pc, sh) :: rest)
      else none
    else none

def joinDepth (incoming : Option Nat) (depth : Nat) : Option Nat :=
  match incoming with
  | none => some depth
  | some old => if old = depth then some old else none

theorem join_existing (old depth value : Nat)
    (h : joinDepth (some old) depth = some value) : old = depth := by
  change (if old = depth then some old else none) = some value at h
  by_cases eq : old = depth
  · exact eq
  · rw [if_neg eq] at h
    contradiction

#print axioms join_existing

def lookup (ds : List (Nat × Nat)) (pc : Nat) : Option Nat :=
  (ds.find? (fun p => p.1 == pc)).map Prod.snd

def recordDepth (starts : List Nat) (stop pc target depth : Nat)
    (ds : List (Nat × Nat)) : Option (List (Nat × Nat)) := do
  if pc < target && target ≤ stop && (target == stop || starts.contains target) then
    let d ← joinDepth (lookup ds target) depth
    some ((target, d) :: ds)
  else none

def propagate (starts : List Nat) (stop : Nat) :
    List (Nat × Shape) → List (Nat × Nat) → Option Nat
  | [], ds => lookup ds stop
  | (pc, sh) :: rest, ds => do
    let depth ← lookup ds pc
    if sh.need ≤ depth && sh.pops ≤ depth then
      let d := depth - sh.pops + sh.pushes
      let record := fun target state => recordDepth starts stop pc target d state
      let next := pc + sh.width
      let updated ← match sh.flow with
        | .next => record next ds
        | .jump target => record target ds
        | .cond target => do
          let after ← record next ds
          record target after
      propagate starts stop rest updated
    else none

def controlFlow (bytes : List Nat) (stop fault : Nat) : Bool :=
  match scan bytes stop fault 128 176 with
  | none => false
  | some shapes => propagate (shapes.map Prod.fst) stop shapes [(176, 0)] == some 1

def faultStub : List Nat := [0xbf,2,0,0,0,0xb8,60,0,0,0,0x0f,0x05]

def leBytes (n : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => n % 256 :: leBytes (n / 256) k

/-- Independent direct ELF64 x86-64 header check: ET_DYN, EM_X86_64, entry 176,
    one RX PT_LOAD covering the exact file size, and non-executable RW PT_GNU_STACK. -/
def elfHeader (size : Nat) : List Nat :=
  [127,69,76,70,2,1,1,0,0,0,0,0,0,0,0,0] ++
  leBytes 3 2 ++ leBytes 62 2 ++ leBytes 1 4 ++ leBytes 176 8 ++
  leBytes 64 8 ++ leBytes 0 8 ++ leBytes 0 4 ++
  leBytes 64 2 ++ leBytes 56 2 ++ leBytes 2 2 ++
  leBytes 0 2 ++ leBytes 0 2 ++ leBytes 0 2 ++
  leBytes 1 4 ++ leBytes 5 4 ++ leBytes 0 8 ++ leBytes 0 8 ++ leBytes 0 8 ++
  leBytes size 8 ++ leBytes size 8 ++ leBytes 4096 8 ++
  leBytes 1685382481 4 ++ leBytes 6 4 ++
  leBytes 0 8 ++ leBytes 0 8 ++ leBytes 0 8 ++ leBytes 0 8 ++ leBytes 0 8 ++ leBytes 16 8

def validElfHeader (bytes : List Nat) : Bool :=
  decide (176 < bytes.length ∧ bytes.length ≤ 512 ∧ bytes.take 176 = elfHeader bytes.length)

def check (bytes : List Nat) (stop fault : Nat) : Option (List Nat) := do
  if !(validElfHeader bytes && 176 < stop && stop < fault && bytes.drop fault == faultStub) then none
  else if !controlFlow bytes stop fault then none
  else
    let s ← run bytes stop fault 128 { pc := 176 }
    some s.stack

theorem deterministic (bytes : List Nat) (stop fault : Nat) (x y : List Nat)
    (hx : check bytes stop fault = some x) (hy : check bytes stop fault = some y) :
    x = y := by
  rw [hx] at hy
  cases hy
  rfl

-- Multi-step execution relation and axiom-free structural lowering correspondence
-- across both branch paths (connecting NiyamRuntime.Code to decoded x86-64 bytes).
inductive Steps (bytes : List Nat) (fault : Nat) : State → State → Prop
  | refl (s : State) : Steps bytes fault s s
  | hop {s t u : State} : step bytes fault s = some t →
      Steps bytes fault t u → Steps bytes fault s u

theorem Steps.trans {bytes : List Nat} {fault : Nat} {s t u : State}
    (h1 : Steps bytes fault s t) (h2 : Steps bytes fault t u) :
    Steps bytes fault s u := by
  induction h1 with
  | refl => exact h2
  | hop hs _ ih => exact .hop hs (ih h2)

def encodeValue : Niyam.Value → Nat
  | .num n => n.val
  | .boolean b => boolWord b

def encodeStack : List Niyam.Value → List Nat
  | [] => []
  | v :: vs => encodeValue v :: encodeStack vs

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | true => rfl
  | false => contradiction

private theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => contradiction

theorem drop_add (bs : List Nat) (n k : Nat) :
    (bs.drop n).drop k = bs.drop (n + k) := by
  induction n generalizing bs with
  | zero =>
    rw [Nat.zero_add]
    rfl
  | succ n ih =>
    cases bs with
    | nil =>
      rw [Nat.succ_add]
      cases k <;> rfl
    | cons _ xs =>
      rw [Nat.succ_add]
      exact ih xs

theorem encodeStack_length (vs : List Niyam.Value) :
    (encodeStack vs).length = vs.length := by
  induction vs with
  | nil => rfl
  | cons _ xs ih => exact congrArg Nat.succ ih

theorem encodeStack_drop (vs : List Niyam.Value) (n : Nat) :
    (encodeStack vs).drop n = encodeStack (vs.drop n) := by
  induction n generalizing vs with
  | zero => rfl
  | succ n ih =>
    cases vs with
    | nil => rfl
    | cons _ xs => exact ih xs

theorem encodeStack_get (vs : List Niyam.Value) (d : Nat) (v : Niyam.Value)
    (h : vs[d]? = some v) : (encodeStack vs)[d]? = some (encodeValue v) := by
  induction d generalizing vs with
  | zero =>
    cases vs with
    | nil => contradiction
    | cons x xs =>
      change some x = some v at h
      cases h
      rfl
  | succ d ih =>
    cases vs with
    | nil => contradiction
    | cons _ xs => exact ih xs h

/-- Consume an exact expected prefix from a byte slice. -/
def dropPrefix : List Nat → List Nat → Option (List Nat)
  | [], bs => some bs
  | _ :: _, [] => none
  | a :: as, b :: bs => if a = b then dropPrefix as bs else none

theorem eq_of_dropPrefix (p bs tail : List Nat)
    (h : dropPrefix p bs = some tail) : bs = p ++ tail := by
  induction p generalizing bs with
  | nil =>
    cases h
    rfl
  | cons a as ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      change (if a = b then dropPrefix as bs else none) = some tail at h
      by_cases hab : a = b
      · rw [if_pos hab] at h
        rw [hab, ih bs h]
        rfl
      · rw [if_neg hab] at h; contradiction

private theorem drop_of_prefix {bytes p tail : List Nat} {pc : Nat}
    (h : dropPrefix p (bytes.drop pc) = some tail) :
    bytes.drop pc = p ++ tail := eq_of_dropPrefix p (bytes.drop pc) tail h

private theorem drop_shift {bytes tail : List Nat} {pc k : Nat}
    (h : bytes.drop pc = tail) :
    bytes.drop (pc + k) = tail.drop k := by
  rw [← drop_add, h]

/-- Read 4 little-endian bytes from a slice. -/
def read4 : List Nat → Option (Nat × List Nat)
  | a :: b :: c :: d :: rest => some (le [a, b, c, d], rest)
  | _ => none

/-- Read 8 little-endian bytes from a slice. -/
def read8 : List Nat → Option (Nat × List Nat)
  | a :: b :: c :: d :: e :: f :: g :: h :: rest => some (le [a, b, c, d, e, f, g, h], rest)
  | _ => none

theorem eq_of_read4 {bs rest : List Nat} {v : Nat}
    (h : read4 bs = some (v, rest)) :
    ∃ a b c d, bs = a :: b :: c :: d :: rest ∧ v = le [a, b, c, d] := by
  cases bs with
  | nil => contradiction
  | cons a bs1 => cases bs1 with
    | nil => contradiction
    | cons b bs2 => cases bs2 with
      | nil => contradiction
      | cons c bs3 => cases bs3 with
        | nil => contradiction
        | cons d bs4 =>
          cases h
          exact ⟨a, b, c, d, rfl, rfl⟩

theorem eq_of_read8 {bs rest : List Nat} {v : Nat}
    (h : read8 bs = some (v, rest)) :
    ∃ a b c d e f g h', bs = a :: b :: c :: d :: e :: f :: g :: h' :: rest ∧
      v = le [a, b, c, d, e, f, g, h'] := by
  cases bs with
  | nil => contradiction
  | cons a bs1 => cases bs1 with
    | nil => contradiction
    | cons b bs2 => cases bs2 with
      | nil => contradiction
      | cons c bs3 => cases bs3 with
        | nil => contradiction
        | cons d bs4 => cases bs4 with
          | nil => contradiction
          | cons e bs5 => cases bs5 with
            | nil => contradiction
            | cons f bs6 => cases bs6 with
              | nil => contradiction
              | cons g bs7 => cases bs7 with
                | nil => contradiction
                | cons h' bs8 =>
                  cases h
                  exact ⟨a, b, c, d, e, f, g, h', rfl, rfl⟩

-- Single-instruction step reduction lemmas (zero axioms).
private theorem step_push8 {bytes tail : List Nat} {fault n : Nat} {s : State}
    (hd : bytes.drop s.pc = 0x6a :: n :: tail) (hn : n < 128) :
    step bytes fault s = some (advance { s with stack := n :: s.stack } 2) := by
  unfold step; rw [hd]; dsimp only; rw [if_pos hn]

private theorem step_push32 {bytes tail : List Nat} {fault a b c d : Nat} {s : State}
    (hd : bytes.drop s.pc = 0x68 :: a :: b :: c :: d :: tail) (hn : le [a, b, c, d] < 2147483648) :
    step bytes fault s = some (advance { s with stack := le [a, b, c, d] :: s.stack } 5) := by
  unfold step; rw [hd]; dsimp only; rw [if_pos hn]

private theorem step_movabs {bytes tail : List Nat} {fault a b c d e f g h : Nat} {s : State}
    (hd : bytes.drop s.pc = 0x48 :: 0xb8 :: a :: b :: c :: d :: e :: f :: g :: h :: tail)
    (hn : le [a, b, c, d, e, f, g, h] < modulus) :
    step bytes fault s = some (advance { s with rax := some (le [a, b, c, d, e, f, g, h]) } 10) := by
  unfold step; rw [hd]; unfold stepRexW; dsimp only; rw [if_pos hn]

private theorem step_push_rax {bytes tail : List Nat} {fault v : Nat} {s : State}
    (hd : bytes.drop s.pc = 0x50 :: tail) (hrax : s.rax = some v) :
    step bytes fault s = some (advance { s with stack := v :: s.stack } 1) := by
  unfold step; rw [hd, hrax]; rfl

private theorem step_pop_rax {bytes xs tail : List Nat} {fault v : Nat} {s : State}
    (hd : bytes.drop s.pc = 0x58 :: tail) (hs : s.stack = v :: xs) :
    step bytes fault s = some (advance { s with rax := some v, stack := xs } 1) := by
  unfold step; rw [hd, hs]

private theorem step_pop_rcx {bytes xs tail : List Nat} {fault v : Nat} {s : State}
    (hd : bytes.drop s.pc = 0x59 :: tail) (hs : s.stack = v :: xs) :
    step bytes fault s = some (advance { s with rcx := some v, stack := xs } 1) := by
  unfold step; rw [hd, hs]

private theorem step_load_rsp {bytes tail : List Nat} {fault a b c d v : Nat} {s : State}
    (hd : bytes.drop s.pc = 0xff :: 0xb4 :: 0x24 :: a :: b :: c :: d :: tail)
    (hlt : le [a, b, c, d] < 2147483648) (hmod : le [a, b, c, d] % 8 = 0)
    (hget : s.stack[le [a, b, c, d] / 8]? = some v) :
    step bytes fault s = some (advance { s with stack := v :: s.stack } 7) := by
  unfold step; rw [hd]; dsimp only; rw [if_pos ⟨hlt, hmod⟩, hget]

private theorem step_add_rsp {bytes tail : List Nat} {fault a b c d : Nat} {s : State}
    (hd : bytes.drop s.pc = 0x48 :: 0x81 :: 0xc4 :: a :: b :: c :: d :: tail)
    (hlt : le [a, b, c, d] < 2147483648) (hmod : le [a, b, c, d] % 8 = 0)
    (hlen : le [a, b, c, d] / 8 ≤ s.stack.length) :
    step bytes fault s = some (advance { s with stack := s.stack.drop (le [a, b, c, d] / 8), cf := none, zf := none } 7) := by
  unfold step; rw [hd]; unfold stepRexW; dsimp only; rw [if_pos ⟨hlt, hmod, hlen⟩]

private theorem step_add {bytes tail : List Nat} {fault a b : Nat} {s : State}
    (hd : bytes.drop s.pc = 0x48 :: 0x01 :: 0xc8 :: tail)
    (ha : s.rax = some a) (hb : s.rcx = some b) (hlt : a + b < modulus) :
    step bytes fault s = some (advance { s with rax := some (a + b), cf := some false, zf := some ((a + b) == 0) } 3) := by
  unfold step; rw [hd]; unfold stepRexW; dsimp only; rw [ha, hb]; dsimp only [Bind.bind, Option.bind]; rw [add_no_wrap a b hlt]

private theorem step_sub {bytes tail : List Nat} {fault a b : Nat} {s : State}
    (hd : bytes.drop s.pc = 0x48 :: 0x29 :: 0xc8 :: tail)
    (ha : s.rax = some a) (hb : s.rcx = some b) (hle : b ≤ a) :
    step bytes fault s = some (advance { s with rax := some (a - b), cf := some false, zf := some ((a - b) == 0) } 3) := by
  unfold step; rw [hd]; unfold stepRexW; dsimp only; rw [ha, hb]; dsimp only [Bind.bind, Option.bind]; rw [sub_no_borrow a b hle]

private theorem step_mul {bytes tail : List Nat} {fault a b : Nat} {s : State}
    (hd : bytes.drop s.pc = 0x48 :: 0xf7 :: 0xe1 :: tail)
    (ha : s.rax = some a) (hb : s.rcx = some b) (hlt : a * b < modulus) :
    step bytes fault s = some (advance { s with rax := some (a * b), rdx := some 0, cf := some false, zf := none } 3) := by
  unfold step; rw [hd]; unfold stepRexW; dsimp only; rw [ha, hb]; dsimp only [Bind.bind, Option.bind]; rw [mul_no_wrap a b hlt]

private theorem step_test_rcx {bytes tail : List Nat} {fault b : Nat} {s : State}
    (hd : bytes.drop s.pc = 0x48 :: 0x85 :: 0xc9 :: tail) (hb : s.rcx = some b) :
    step bytes fault s = some (advance { s with cf := some false, zf := some (b == 0) } 3) := by
  unfold step; rw [hd]; unfold stepRexW; dsimp only; rw [hb]; rfl

private theorem step_test_rax {bytes tail : List Nat} {fault a : Nat} {s : State}
    (hd : bytes.drop s.pc = 0x48 :: 0x85 :: 0xc0 :: tail) (ha : s.rax = some a) :
    step bytes fault s = some (advance { s with cf := some false, zf := some (a == 0) } 3) := by
  unfold step; rw [hd]; unfold stepRexW; dsimp only; rw [ha]; rfl

private theorem step_xor_not {bytes tail : List Nat} {fault a : Nat} {s : State}
    (hd : bytes.drop s.pc = 0x48 :: 0x83 :: 0xf0 :: 1 :: tail) (ha : s.rax = some a) (hle : a ≤ 1) :
    step bytes fault s = some (advance { s with rax := some (1 - a), cf := some false, zf := some ((1 - a) == 0) } 4) := by
  unfold step; rw [hd]; unfold stepRexW; dsimp only; rw [ha]; dsimp only [Bind.bind, Option.bind]; rw [if_pos hle]

private theorem step_cmp {bytes tail : List Nat} {fault cc a b : Nat} {v : Bool} {s : State}
    (hd : bytes.drop s.pc = 0x48 :: 0x39 :: 0xc8 :: 0x0f :: cc :: 0xc0 :: 0x0f :: 0xb6 :: 0xc0 :: tail)
    (ha : s.rax = some a) (hb : s.rcx = some b) (hcond : condition cc a b = some v) :
    step bytes fault s = some (advance { s with rax := some (boolWord v), cf := some (decide (a < b)), zf := some (a == b) } 9) := by
  unfold step; rw [hd]; unfold stepRexW; dsimp only; rw [ha, hb]; dsimp only [Bind.bind, Option.bind]; rw [hcond]

private theorem step_xor_edx {bytes tail : List Nat} {fault : Nat} {s : State}
    (hd : bytes.drop s.pc = 0x31 :: 0xd2 :: tail) :
    step bytes fault s = some (advance { s with rdx := some 0, cf := some false, zf := some true } 2) := by
  unfold step; rw [hd]

private theorem step_div {bytes tail : List Nat} {fault lo b : Nat} {s : State}
    (hd : bytes.drop s.pc = 0x48 :: 0xf7 :: 0xf1 :: tail)
    (hhi : s.rdx = some 0) (hlo : s.rax = some lo) (hb : s.rcx = some b)
    (hnz : b ≠ 0) (hlt : lo / b < modulus) :
    step bytes fault s = some (advance { s with rax := some (lo / b), rdx := some (lo % b), cf := none, zf := none } 3) := by
  have hdiv0 : 0 * modulus + lo = lo := by rw [Nat.zero_mul, Nat.zero_add]
  have hbne : (b != 0) = true := by
    change (!(decide (b = 0))) = true
    rw [decide_eq_false hnz]; rfl
  have hdec : decide (lo / b < modulus) = true := decide_eq_true hlt
  unfold step; rw [hd]; unfold stepRexW; dsimp only; rw [hhi, hlo, hb]; dsimp only [Bind.bind, Option.bind]; rw [hdiv0, hbne, hdec]; rfl

private theorem step_mov_rax_rdx {bytes tail : List Nat} {fault v : Nat} {s : State}
    (hd : bytes.drop s.pc = 0x48 :: 0x89 :: 0xd0 :: tail) (hrdx : s.rdx = some v) :
    step bytes fault s = some (advance { s with rax := some v } 3) := by
  unfold step; rw [hd]; unfold stepRexW; dsimp only; rw [hrdx]; rfl

private theorem step_fault_cf {bytes tail : List Nat} {fault a b c d : Nat} {s : State}
    (hd : bytes.drop s.pc = 0x0f :: 0x82 :: a :: b :: c :: d :: tail)
    (hrel : le [a, b, c, d] < 2147483648) (ht : s.pc + 6 + le [a, b, c, d] = fault)
    (hcf : s.cf = some false) :
    step bytes fault s = some (advance s 6) := by
  unfold step; rw [hd]; dsimp only; rw [if_neg (Nat.not_le_of_gt hrel), if_pos ht, hcf]; rfl

private theorem step_fault_zf {bytes tail : List Nat} {fault a b c d : Nat} {s : State}
    (hd : bytes.drop s.pc = 0x0f :: 0x84 :: a :: b :: c :: d :: tail)
    (hrel : le [a, b, c, d] < 2147483648) (ht : s.pc + 6 + le [a, b, c, d] = fault)
    (hzf : s.zf = some false) :
    step bytes fault s = some (advance s 6) := by
  unfold step; rw [hd]; dsimp only; rw [if_neg (Nat.not_le_of_gt hrel), if_pos ht, hzf]; rfl

private theorem step_jz_branch {bytes tail : List Nat} {fault a b c d : Nat} {z : Bool} {s : State}
    (hd : bytes.drop s.pc = 0x0f :: 0x84 :: a :: b :: c :: d :: tail)
    (hrel : le [a, b, c, d] < 2147483648) (ht : s.pc + 6 + le [a, b, c, d] ≠ fault)
    (hzf : s.zf = some z) :
    step bytes fault s = some (if z then { s with pc := s.pc + 6 + le [a, b, c, d] } else advance s 6) := by
  unfold step; rw [hd]; dsimp only; rw [if_neg (Nat.not_le_of_gt hrel), if_neg ht, hzf]; rfl

private theorem step_jmp {bytes tail : List Nat} {fault a b c d : Nat} {s : State}
    (hd : bytes.drop s.pc = 0xe9 :: a :: b :: c :: d :: tail)
    (hrel : le [a, b, c, d] < 2147483648) :
    step bytes fault s = some (advance s (5 + le [a, b, c, d])) := by
  unfold step; rw [hd]; dsimp only; rw [if_pos hrel]

def cmpCode : Niyam.Op → Option Nat
  | .eq => some 0x94
  | .ne => some 0x95
  | .lt => some 0x92
  | .le => some 0x96
  | .gt => some 0x97
  | .ge => some 0x93
  | _ => none

def matchPush (bytes : List Nat) (n pc : Nat) : Option Nat :=
  match dropPrefix [0x6a] (bytes.drop pc) with
  | some rest =>
    match rest with
    | k :: _ => if k < 128 ∧ k = n then some (pc + 2) else none
    | [] => none
  | none =>
    match dropPrefix [0x68] (bytes.drop pc) with
    | some rest =>
      match read4 rest with
      | some (v, _) => if v < 2147483648 ∧ v = n then some (pc + 5) else none
      | none => none
    | none =>
      match dropPrefix [0x48, 0xb8] (bytes.drop pc) with
      | some rest =>
        match read8 rest with
        | some (v, after) =>
          match dropPrefix [0x50] after with
          | some _ => if v < modulus ∧ v = n then some (pc + 11) else none
          | none => none
        | none => none
      | none => none

def matchFaultGuard (bytes : List Nat) (cc fault pc : Nat) : Option Nat :=
  match dropPrefix [0x0f, cc] (bytes.drop pc) with
  | none => none
  | some rest =>
    match read4 rest with
    | none => none
    | some (rel, _) =>
      if rel < 2147483648 ∧ pc + 6 + rel = fault then some (pc + 6) else none

def matchBinary (bytes : List Nat) (fault : Nat) (op : Niyam.Op) (pc : Nat) : Option Nat :=
  match op with
  | .add =>
    match dropPrefix [0x59, 0x58, 0x48, 0x01, 0xc8] (bytes.drop pc) with
    | none => none
    | some _ =>
      match matchFaultGuard bytes 0x82 fault (pc + 5) with
      | none => none
      | some p1 =>
        match dropPrefix [0x50] (bytes.drop p1) with
        | none => none
        | some _ => some (pc + 12)
  | .sub =>
    match dropPrefix [0x59, 0x58, 0x48, 0x29, 0xc8] (bytes.drop pc) with
    | none => none
    | some _ =>
      match matchFaultGuard bytes 0x82 fault (pc + 5) with
      | none => none
      | some p1 =>
        match dropPrefix [0x50] (bytes.drop p1) with
        | none => none
        | some _ => some (pc + 12)
  | .mul =>
    match dropPrefix [0x59, 0x58, 0x48, 0xf7, 0xe1] (bytes.drop pc) with
    | none => none
    | some _ =>
      match matchFaultGuard bytes 0x82 fault (pc + 5) with
      | none => none
      | some p1 =>
        match dropPrefix [0x50] (bytes.drop p1) with
        | none => none
        | some _ => some (pc + 12)
  | .div =>
    match dropPrefix [0x59, 0x58, 0x48, 0x85, 0xc9] (bytes.drop pc) with
    | none => none
    | some _ =>
      match matchFaultGuard bytes 0x84 fault (pc + 5) with
      | none => none
      | some p1 =>
        match dropPrefix [0x31, 0xd2, 0x48, 0xf7, 0xf1, 0x50] (bytes.drop p1) with
        | none => none
        | some _ => some (pc + 17)
  | .rem =>
    match dropPrefix [0x59, 0x58, 0x48, 0x85, 0xc9] (bytes.drop pc) with
    | none => none
    | some _ =>
      match matchFaultGuard bytes 0x84 fault (pc + 5) with
      | none => none
      | some p1 =>
        match dropPrefix [0x31, 0xd2, 0x48, 0xf7, 0xf1, 0x48, 0x89, 0xd0, 0x50] (bytes.drop p1) with
        | none => none
        | some _ => some (pc + 20)
  | _ =>
    match cmpCode op with
    | none => none
    | some cc =>
      match dropPrefix [0x59, 0x58, 0x48, 0x39, 0xc8, 0x0f, cc, 0xc0, 0x0f, 0xb6, 0xc0, 0x50] (bytes.drop pc) with
      | none => none
      | some _ => some (pc + 12)

/-- Independently decode and match actual emitted x86-64 bytes against lowered
    `NiyamRuntime.Code`, checking every instruction, immediate, fault-guard
    displacement, and both structural branch arms (`yes` and `no`) plus their
    join jump. -/
def matchLower (bytes : List Nat) (fault : Nat) : NiyamRuntime.Code → Nat → Option Nat
  | .num n, pc => matchPush bytes n pc
  | .boolean b, pc =>
    match dropPrefix [0x6a] (bytes.drop pc) with
    | none => none
    | some rest =>
      match rest with
      | k :: _ => if k = boolWord b then some (pc + 2) else none
      | [] => none
  | .load d, pc =>
    match dropPrefix [0xff, 0xb4, 0x24] (bytes.drop pc) with
    | none => none
    | some rest =>
      match read4 rest with
      | none => none
      | some (off, _) =>
        if off < 2147483648 ∧ off % 8 = 0 ∧ off / 8 = d then some (pc + 7) else none
  | .dropBelow n, pc =>
    match dropPrefix [0x58, 0x48, 0x81, 0xc4] (bytes.drop pc) with
    | none => none
    | some rest =>
      match read4 rest with
      | none => none
      | some (off, after) =>
        match dropPrefix [0x50] after with
        | none => none
        | some _ =>
          if off < 2147483648 ∧ off % 8 = 0 ∧ off / 8 = n then some (pc + 9) else none
  | .not, pc =>
    match dropPrefix [0x58, 0x48, 0x83, 0xf0, 1, 0x50] (bytes.drop pc) with
    | none => none
    | some _ => some (pc + 6)
  | .binary op, pc => matchBinary bytes fault op pc
  | .seq a b, pc =>
    match matchLower bytes fault a pc with
    | none => none
    | some mid => matchLower bytes fault b mid
  | .branch yes no, pc =>
    match dropPrefix [0x58, 0x48, 0x85, 0xc0, 0x0f, 0x84] (bytes.drop pc) with
    | none => none
    | some rest =>
      match read4 rest with
      | none => none
      | some (relElse, _) =>
        let elsePc := pc + 10 + relElse
        if relElse < 2147483648 ∧ elsePc ≠ fault then
          match matchLower bytes fault yes (pc + 10) with
          | none => none
          | some yesEnd =>
            match dropPrefix [0xe9] (bytes.drop yesEnd) with
            | none => none
            | some jmpRest =>
              match read4 jmpRest with
              | none => none
              | some (relEnd, _) =>
                if relEnd < 2147483648 ∧ yesEnd + 5 = elsePc then
                  match matchLower bytes fault no elsePc with
                  | none => none
                  | some noEnd =>
                    if elsePc + relEnd = noEnd then some noEnd else none
                else none
        else none

def lowerMatches (bytes : List Nat) (stop fault : Nat) (c : NiyamRuntime.Code) : Bool :=
  validElfHeader bytes && 176 < stop && stop < fault &&
  bytes.drop fault == faultStub &&
  controlFlow bytes stop fault &&
  matchLower bytes fault c 176 == some stop

theorem div_agrees (a b : Fin Niyam.limit) (hb : b.val ≠ 0) :
    ∃ r : Fin Niyam.limit, Niyam.binary .div (.num a) (.num b) = .ok (.num r) ∧
      r.val = a.val / b.val ∧ a.val / b.val < modulus := by
  have hlt : a.val / b.val < Niyam.limit :=
    Nat.lt_of_le_of_lt (Niyam.nat_div_le_self a.val b.val) a.isLt
  refine ⟨⟨a.val / b.val, hlt⟩, ?_, rfl, hlt⟩
  change (if b.val = 0 then .error .divZero else Niyam.checkedNat (a.val / b.val)) = _
  rw [if_neg hb]
  unfold Niyam.checkedNat
  rw [dif_pos hlt]

theorem rem_agrees (a b : Fin Niyam.limit) (hb : b.val ≠ 0) :
    ∃ r : Fin Niyam.limit, Niyam.binary .rem (.num a) (.num b) = .ok (.num r) ∧
      r.val = a.val % b.val ∧ a.val / b.val < modulus := by
  have hdiv : a.val / b.val < Niyam.limit :=
    Nat.lt_of_le_of_lt (Niyam.nat_div_le_self a.val b.val) a.isLt
  have hmod : a.val % b.val < Niyam.limit :=
    Nat.lt_trans (Niyam.nat_mod_lt a.val b.val (Nat.pos_of_ne_zero hb)) b.isLt
  refine ⟨⟨a.val % b.val, hmod⟩, ?_, rfl, hdiv⟩
  change (if b.val = 0 then .error .divZero else Niyam.checkedNat (a.val % b.val)) = _
  rw [if_neg hb]
  unfold Niyam.checkedNat
  rw [dif_pos hmod]

theorem cmp_agrees (op : Niyam.Op) (cc : Nat) (va vb vr : Niyam.Value)
    (hcc : cmpCode op = some cc) (hbin : Niyam.binary op va vb = .ok vr) :
    ∃ b : Bool, vr = .boolean b ∧ condition cc (encodeValue va) (encodeValue vb) = some b := by
  cases op with
  | eq =>
    cases hcc
    cases va with
    | num x =>
      cases vb with
      | num y =>
        cases hbin
        exact ⟨decide (x.val = y.val), rfl, rfl⟩
      | boolean _ => contradiction
    | boolean x =>
      cases vb with
      | num _ => contradiction
      | boolean y =>
        cases hbin
        cases x <;> cases y <;> exact ⟨_, rfl, rfl⟩
  | ne =>
    cases hcc
    cases va with
    | num x =>
      cases vb with
      | num y =>
        cases hbin
        refine ⟨decide (x.val ≠ y.val), rfl, ?_⟩
        change some (!(decide (x.val = y.val))) = some (decide (x.val ≠ y.val))
        by_cases h : x.val = y.val
        · rw [decide_eq_true h, decide_eq_false (fun hn => hn h)]; rfl
        · rw [decide_eq_false h, decide_eq_true h]; rfl
      | boolean _ => contradiction
    | boolean x =>
      cases vb with
      | num _ => contradiction
      | boolean y =>
        cases hbin
        cases x <;> cases y <;> exact ⟨_, rfl, rfl⟩
  | lt =>
    cases hcc
    cases va <;> cases vb <;> try contradiction
    cases hbin
    exact ⟨_, rfl, rfl⟩
  | le =>
    cases hcc
    cases va <;> cases vb <;> try contradiction
    cases hbin
    exact ⟨_, rfl, rfl⟩
  | gt =>
    cases hcc
    cases va <;> cases vb <;> try contradiction
    cases hbin
    exact ⟨_, rfl, rfl⟩
  | ge =>
    cases hcc
    cases va <;> cases vb <;> try contradiction
    cases hbin
    exact ⟨_, rfl, rfl⟩
  | add | sub | mul | div | rem | and | or => contradiction

private theorem matchFaultGuard_unpack {bytes : List Nat} {cc fault pc p1 : Nat}
    (h : matchFaultGuard bytes cc fault pc = some p1) :
    p1 = pc + 6 ∧ ∃ a b c d tail,
      bytes.drop pc = 0x0f :: cc :: a :: b :: c :: d :: tail ∧
      le [a, b, c, d] < 2147483648 ∧ pc + 6 + le [a, b, c, d] = fault := by
  unfold matchFaultGuard at h
  cases hp : dropPrefix [0x0f, cc] (bytes.drop pc) with
  | none => rw [hp] at h; contradiction
  | some rest =>
    rw [hp] at h; dsimp only at h
    cases hr : read4 rest with
    | none => rw [hr] at h; contradiction
    | some p =>
      cases p with
      | mk rel after =>
        rw [hr] at h; dsimp only at h
        by_cases hc : rel < 2147483648 ∧ pc + 6 + rel = fault
        · rw [if_pos hc] at h; cases h
          obtain ⟨a, b, c, d, hrest, hrel⟩ := eq_of_read4 hr
          refine ⟨rfl, a, b, c, d, after, ?_, hrel ▸ hc.1, hrel ▸ hc.2⟩
          rw [drop_of_prefix hp, hrest]; rfl
        · rw [if_neg hc] at h; contradiction

private theorem step_push_num (bytes : List Nat) (fault pc endPc n : Nat)
    (hlow : matchPush bytes n pc = some endPc) (s : State) (hpc : s.pc = pc) :
    ∃ s', Steps bytes fault s s' ∧ s'.pc = endPc ∧ s'.stack = n :: s.stack := by
  cases hpc
  unfold matchPush at hlow
  cases hp1 : dropPrefix [0x6a] (bytes.drop s.pc) with
  | some rest1 =>
    rw [hp1] at hlow
    cases rest1 with
    | nil => contradiction
    | cons k tail1 =>
      dsimp only at hlow
      by_cases hk : k < 128 ∧ k = n
      · rw [if_pos hk] at hlow; cases hlow
        have hdrop : bytes.drop s.pc = 0x6a :: k :: tail1 := drop_of_prefix hp1
        have hst := step_push8 (fault := fault) hdrop hk.1
        rw [hk.2] at hst
        exact ⟨_, .hop hst (.refl _), rfl, rfl⟩
      · rw [if_neg hk] at hlow; contradiction
  | none =>
    rw [hp1] at hlow; dsimp only at hlow
    cases hp2 : dropPrefix [0x68] (bytes.drop s.pc) with
    | some rest2 =>
      rw [hp2] at hlow; dsimp only at hlow
      cases hr2 : read4 rest2 with
      | none => rw [hr2] at hlow; contradiction
      | some p =>
        cases p with
        | mk v tail2 =>
          rw [hr2] at hlow; dsimp only at hlow
          by_cases hv : v < 2147483648 ∧ v = n
          · rw [if_pos hv] at hlow; cases hlow
            obtain ⟨a, b, c, d, hrest, hveq⟩ := eq_of_read4 hr2
            have hdrop : bytes.drop s.pc = 0x68 :: a :: b :: c :: d :: tail2 := by
              rw [drop_of_prefix hp2, hrest]; rfl
            have hst := step_push32 (fault := fault) hdrop (hveq ▸ hv.1)
            rw [← hveq, hv.2] at hst
            exact ⟨_, .hop hst (.refl _), rfl, rfl⟩
          · rw [if_neg hv] at hlow; contradiction
    | none =>
      rw [hp2] at hlow; dsimp only at hlow
      cases hp3 : dropPrefix [0x48, 0xb8] (bytes.drop s.pc) with
      | none => rw [hp3] at hlow; contradiction
      | some rest3 =>
        rw [hp3] at hlow; dsimp only at hlow
        cases hr3 : read8 rest3 with
        | none => rw [hr3] at hlow; contradiction
        | some p =>
          cases p with
          | mk v after =>
            rw [hr3] at hlow; dsimp only at hlow
            cases hp4 : dropPrefix [0x50] after with
            | none => rw [hp4] at hlow; contradiction
            | some tail3 =>
              rw [hp4] at hlow; dsimp only at hlow
              by_cases hv : v < modulus ∧ v = n
              · rw [if_pos hv] at hlow; cases hlow
                obtain ⟨a, b, c, d, e, f, g, h', hrest, hveq⟩ := eq_of_read8 hr3
                have hafter : after = 0x50 :: tail3 := eq_of_dropPrefix [0x50] after tail3 hp4
                have hdrop : bytes.drop s.pc = 0x48 :: 0xb8 :: a :: b :: c :: d :: e :: f :: g :: h' :: 0x50 :: tail3 := by
                  rw [drop_of_prefix hp3, hrest, hafter]; rfl
                have hdrop10 : bytes.drop (s.pc + 10) = 0x50 :: tail3 := drop_shift hdrop
                have hst1 := step_movabs (fault := fault) hdrop (hveq ▸ hv.1)
                rw [← hveq, hv.2] at hst1
                have hst2 := step_push_rax (fault := fault) (s := advance { s with rax := some n } 10) hdrop10 rfl
                exact ⟨_, .hop hst1 (.hop hst2 (.refl _)), rfl, rfl⟩
              · rw [if_neg hv] at hlow; contradiction

private theorem step_binary_arith_guard (bytes : List Nat) (fault pc endPc : Nat)
    (op : Niyam.Op) (hlow : matchBinary bytes fault op pc = some endPc)
    (va vb vr : Niyam.Value) (rest : List Niyam.Value) (s : State)
    (hpc : s.pc = pc) (hstack : s.stack = encodeValue vb :: encodeValue va :: encodeStack rest)
    (hbin : Niyam.binary op va vb = .ok vr) :
    ∃ s', Steps bytes fault s s' ∧ s'.pc = endPc ∧ s'.stack = encodeValue vr :: encodeStack rest := by
  cases hpc
  cases op with
  | add =>
    cases va with
    | boolean _ => contradiction
    | num a =>
      cases vb with
      | boolean _ => contradiction
      | num b =>
        change Niyam.checkedNat (a.val + b.val) = .ok vr at hbin
        unfold Niyam.checkedNat at hbin
        by_cases hlt : a.val + b.val < Niyam.limit
        · rw [dif_pos hlt] at hbin; cases hbin
          unfold matchBinary at hlow; dsimp only at hlow
          cases hp1 : dropPrefix [0x59, 0x58, 0x48, 0x01, 0xc8] (bytes.drop s.pc) with
          | none => rw [hp1] at hlow; contradiction
          | some tail1 =>
            rw [hp1] at hlow; dsimp only at hlow
            cases hg : matchFaultGuard bytes 0x82 fault (s.pc + 5) with
            | none => rw [hg] at hlow; contradiction
            | some p1 =>
              rw [hg] at hlow; dsimp only at hlow
              obtain ⟨hp1eq, ga, gb, gc, gd, gtail, hgd, hgrel, hgt⟩ := matchFaultGuard_unpack hg
              cases hp2 : dropPrefix [0x50] (bytes.drop p1) with
              | none => rw [hp2] at hlow; contradiction
              | some tail2 =>
                rw [hp2] at hlow; dsimp only at hlow; cases hlow
                have hd0 : bytes.drop s.pc = 0x59 :: 0x58 :: 0x48 :: 0x01 :: 0xc8 :: tail1 := drop_of_prefix hp1
                have hd1 := drop_shift (k := 1) hd0
                have hd2 : bytes.drop (s.pc + 1 + 1) = 0x48 :: 0x01 :: 0xc8 :: tail1 := by
                  rw [Nat.add_assoc]; exact drop_shift (k := 2) hd0
                have hgd' : bytes.drop (s.pc + 1 + 1 + 3) = 0x0f :: 0x82 :: ga :: gb :: gc :: gd :: gtail := hgd
                have hd11 : bytes.drop (s.pc + 1 + 1 + 3 + 6) = 0x50 :: tail2 := by
                  rw [← hp1eq]; exact drop_of_prefix hp2
                have h1 := step_pop_rcx (fault := fault) hd0 hstack
                have h2 := step_pop_rax (fault := fault) (s := advance { s with rcx := some b.val, stack := a.val :: encodeStack rest } 1) hd1 rfl
                have h3 := step_add (fault := fault) (s := advance { advance { s with rcx := some b.val, stack := a.val :: encodeStack rest } 1 with rax := some a.val, stack := encodeStack rest } 1) hd2 rfl rfl hlt
                have h4 := step_fault_cf (fault := fault) (s := advance { advance { advance { s with rcx := some b.val, stack := a.val :: encodeStack rest } 1 with rax := some a.val, stack := encodeStack rest } 1 with rax := some (a.val + b.val), cf := some false, zf := some ((a.val + b.val) == 0) } 3) hgd' hgrel hgt rfl
                have h5 := step_push_rax (fault := fault) (s := advance (advance { advance { advance { s with rcx := some b.val, stack := a.val :: encodeStack rest } 1 with rax := some a.val, stack := encodeStack rest } 1 with rax := some (a.val + b.val), cf := some false, zf := some ((a.val + b.val) == 0) } 3) 6) hd11 rfl
                exact ⟨_, .hop h1 (.hop h2 (.hop h3 (.hop h4 (.hop h5 (.refl _))))), rfl, rfl⟩
        · rw [dif_neg hlt] at hbin; contradiction
  | sub =>
    cases va with
    | boolean _ => contradiction
    | num a =>
      cases vb with
      | boolean _ => contradiction
      | num b =>
        change (if b.val ≤ a.val then Niyam.checkedNat (a.val - b.val) else .error .range) = .ok vr at hbin
        by_cases hle : b.val ≤ a.val
        · rw [if_pos hle] at hbin
          unfold Niyam.checkedNat at hbin
          have hlt : a.val - b.val < Niyam.limit := Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt
          rw [dif_pos hlt] at hbin; cases hbin
          unfold matchBinary at hlow; dsimp only at hlow
          cases hp1 : dropPrefix [0x59, 0x58, 0x48, 0x29, 0xc8] (bytes.drop s.pc) with
          | none => rw [hp1] at hlow; contradiction
          | some tail1 =>
            rw [hp1] at hlow; dsimp only at hlow
            cases hg : matchFaultGuard bytes 0x82 fault (s.pc + 5) with
            | none => rw [hg] at hlow; contradiction
            | some p1 =>
              rw [hg] at hlow; dsimp only at hlow
              obtain ⟨hp1eq, ga, gb, gc, gd, gtail, hgd, hgrel, hgt⟩ := matchFaultGuard_unpack hg
              cases hp2 : dropPrefix [0x50] (bytes.drop p1) with
              | none => rw [hp2] at hlow; contradiction
              | some tail2 =>
                rw [hp2] at hlow; dsimp only at hlow; cases hlow
                have hd0 : bytes.drop s.pc = 0x59 :: 0x58 :: 0x48 :: 0x29 :: 0xc8 :: tail1 := drop_of_prefix hp1
                have hd1 := drop_shift (k := 1) hd0
                have hd2 : bytes.drop (s.pc + 1 + 1) = 0x48 :: 0x29 :: 0xc8 :: tail1 := by
                  rw [Nat.add_assoc]; exact drop_shift (k := 2) hd0
                have hgd' : bytes.drop (s.pc + 1 + 1 + 3) = 0x0f :: 0x82 :: ga :: gb :: gc :: gd :: gtail := hgd
                have hd11 : bytes.drop (s.pc + 1 + 1 + 3 + 6) = 0x50 :: tail2 := by
                  rw [← hp1eq]; exact drop_of_prefix hp2
                have h1 := step_pop_rcx (fault := fault) hd0 hstack
                have h2 := step_pop_rax (fault := fault) (s := advance { s with rcx := some b.val, stack := a.val :: encodeStack rest } 1) hd1 rfl
                have h3 := step_sub (fault := fault) (s := advance { advance { s with rcx := some b.val, stack := a.val :: encodeStack rest } 1 with rax := some a.val, stack := encodeStack rest } 1) hd2 rfl rfl hle
                have h4 := step_fault_cf (fault := fault) (s := advance { advance { advance { s with rcx := some b.val, stack := a.val :: encodeStack rest } 1 with rax := some a.val, stack := encodeStack rest } 1 with rax := some (a.val - b.val), cf := some false, zf := some ((a.val - b.val) == 0) } 3) hgd' hgrel hgt rfl
                have h5 := step_push_rax (fault := fault) (s := advance (advance { advance { advance { s with rcx := some b.val, stack := a.val :: encodeStack rest } 1 with rax := some a.val, stack := encodeStack rest } 1 with rax := some (a.val - b.val), cf := some false, zf := some ((a.val - b.val) == 0) } 3) 6) hd11 rfl
                exact ⟨_, .hop h1 (.hop h2 (.hop h3 (.hop h4 (.hop h5 (.refl _))))), rfl, rfl⟩
        · rw [if_neg hle] at hbin; contradiction
  | mul =>
    cases va with
    | boolean _ => contradiction
    | num a =>
      cases vb with
      | boolean _ => contradiction
      | num b =>
        change Niyam.checkedNat (a.val * b.val) = .ok vr at hbin
        unfold Niyam.checkedNat at hbin
        by_cases hlt : a.val * b.val < Niyam.limit
        · rw [dif_pos hlt] at hbin; cases hbin
          unfold matchBinary at hlow; dsimp only at hlow
          cases hp1 : dropPrefix [0x59, 0x58, 0x48, 0xf7, 0xe1] (bytes.drop s.pc) with
          | none => rw [hp1] at hlow; contradiction
          | some tail1 =>
            rw [hp1] at hlow; dsimp only at hlow
            cases hg : matchFaultGuard bytes 0x82 fault (s.pc + 5) with
            | none => rw [hg] at hlow; contradiction
            | some p1 =>
              rw [hg] at hlow; dsimp only at hlow
              obtain ⟨hp1eq, ga, gb, gc, gd, gtail, hgd, hgrel, hgt⟩ := matchFaultGuard_unpack hg
              cases hp2 : dropPrefix [0x50] (bytes.drop p1) with
              | none => rw [hp2] at hlow; contradiction
              | some tail2 =>
                rw [hp2] at hlow; dsimp only at hlow; cases hlow
                have hd0 : bytes.drop s.pc = 0x59 :: 0x58 :: 0x48 :: 0xf7 :: 0xe1 :: tail1 := drop_of_prefix hp1
                have hd1 := drop_shift (k := 1) hd0
                have hd2 : bytes.drop (s.pc + 1 + 1) = 0x48 :: 0xf7 :: 0xe1 :: tail1 := by
                  rw [Nat.add_assoc]; exact drop_shift (k := 2) hd0
                have hgd' : bytes.drop (s.pc + 1 + 1 + 3) = 0x0f :: 0x82 :: ga :: gb :: gc :: gd :: gtail := hgd
                have hd11 : bytes.drop (s.pc + 1 + 1 + 3 + 6) = 0x50 :: tail2 := by
                  rw [← hp1eq]; exact drop_of_prefix hp2
                have h1 := step_pop_rcx (fault := fault) hd0 hstack
                have h2 := step_pop_rax (fault := fault) (s := advance { s with rcx := some b.val, stack := a.val :: encodeStack rest } 1) hd1 rfl
                have h3 := step_mul (fault := fault) (s := advance { advance { s with rcx := some b.val, stack := a.val :: encodeStack rest } 1 with rax := some a.val, stack := encodeStack rest } 1) hd2 rfl rfl hlt
                have h4 := step_fault_cf (fault := fault) (s := advance { advance { advance { s with rcx := some b.val, stack := a.val :: encodeStack rest } 1 with rax := some a.val, stack := encodeStack rest } 1 with rax := some (a.val * b.val), rdx := some 0, cf := some false, zf := none } 3) hgd' hgrel hgt rfl
                have h5 := step_push_rax (fault := fault) (s := advance (advance { advance { advance { s with rcx := some b.val, stack := a.val :: encodeStack rest } 1 with rax := some a.val, stack := encodeStack rest } 1 with rax := some (a.val * b.val), rdx := some 0, cf := some false, zf := none } 3) 6) hd11 rfl
                exact ⟨_, .hop h1 (.hop h2 (.hop h3 (.hop h4 (.hop h5 (.refl _))))), rfl, rfl⟩
        · rw [dif_neg hlt] at hbin; contradiction
  | div =>
    cases va with
    | boolean _ => contradiction
    | num a =>
      cases vb with
      | boolean _ => contradiction
      | num b =>
        change (if b.val = 0 then .error .divZero else Niyam.checkedNat (a.val / b.val)) = .ok vr at hbin
        by_cases hbz : b.val = 0
        · rw [if_pos hbz] at hbin; contradiction
        · rw [if_neg hbz] at hbin
          have hlt : a.val / b.val < Niyam.limit :=
            Nat.lt_of_le_of_lt (Niyam.nat_div_le_self a.val b.val) a.isLt
          unfold Niyam.checkedNat at hbin
          rw [dif_pos hlt] at hbin; cases hbin
          unfold matchBinary at hlow; dsimp only at hlow
          cases hp1 : dropPrefix [0x59, 0x58, 0x48, 0x85, 0xc9] (bytes.drop s.pc) with
          | none => rw [hp1] at hlow; contradiction
          | some tail1 =>
            rw [hp1] at hlow; dsimp only at hlow
            cases hg : matchFaultGuard bytes 0x84 fault (s.pc + 5) with
            | none => rw [hg] at hlow; contradiction
            | some p1 =>
              rw [hg] at hlow; dsimp only at hlow
              obtain ⟨hp1eq, ga, gb, gc, gd, gtail, hgd, hgrel, hgt⟩ := matchFaultGuard_unpack hg
              cases hp2 : dropPrefix [0x31, 0xd2, 0x48, 0xf7, 0xf1, 0x50] (bytes.drop p1) with
              | none => rw [hp2] at hlow; contradiction
              | some tail2 =>
                rw [hp2] at hlow; dsimp only at hlow; cases hlow
                have hd0 : bytes.drop s.pc = 0x59 :: 0x58 :: 0x48 :: 0x85 :: 0xc9 :: tail1 := drop_of_prefix hp1
                have hd1 := drop_shift (k := 1) hd0
                have hd2 : bytes.drop (s.pc + 1 + 1) = 0x48 :: 0x85 :: 0xc9 :: tail1 := by
                  rw [Nat.add_assoc]; exact drop_shift (k := 2) hd0
                have hgd' : bytes.drop (s.pc + 1 + 1 + 3) = 0x0f :: 0x84 :: ga :: gb :: gc :: gd :: gtail := hgd
                have hd11 : bytes.drop (s.pc + 1 + 1 + 3 + 6) = 0x31 :: 0xd2 :: 0x48 :: 0xf7 :: 0xf1 :: 0x50 :: tail2 := by
                  rw [← hp1eq]; exact drop_of_prefix hp2
                have hd13 : bytes.drop (s.pc + 1 + 1 + 3 + 6 + 2) = 0x48 :: 0xf7 :: 0xf1 :: 0x50 :: tail2 := drop_shift (k := 2) hd11
                have hd16 : bytes.drop (s.pc + 1 + 1 + 3 + 6 + 2 + 3) = 0x50 :: tail2 := drop_shift (k := 3) hd13
                have hzf : (b.val == 0) = false := decide_eq_false hbz
                let s1 := advance { s with rcx := some b.val, stack := a.val :: encodeStack rest } 1
                let s2 := advance { s1 with rax := some a.val, stack := encodeStack rest } 1
                let s3 := advance { s2 with cf := some false, zf := some (b.val == 0) } 3
                let s4 := advance s3 6
                let s5 := advance { s4 with rdx := some 0, cf := some false, zf := some true } 2
                let s6 := advance { s5 with rax := some (a.val / b.val), rdx := some (a.val % b.val), cf := none, zf := none } 3
                have h1 := step_pop_rcx (fault := fault) hd0 hstack
                have h2 := step_pop_rax (fault := fault) (s := s1) hd1 rfl
                have h3 := step_test_rcx (fault := fault) (s := s2) hd2 rfl
                have h4 := step_fault_zf (fault := fault) (s := s3) hgd' hgrel hgt (by change some (b.val == 0) = some false; rw [hzf])
                have h5 := step_xor_edx (fault := fault) (s := s4) hd11
                have h6 := step_div (fault := fault) (s := s5) hd13 rfl rfl rfl hbz hlt
                have h7 := step_push_rax (fault := fault) (s := s6) hd16 rfl
                exact ⟨_, .hop h1 (.hop h2 (.hop h3 (.hop h4 (.hop h5 (.hop h6 (.hop h7 (.refl _))))))), rfl, rfl⟩
  | rem =>
    cases va with
    | boolean _ => contradiction
    | num a =>
      cases vb with
      | boolean _ => contradiction
      | num b =>
        change (if b.val = 0 then .error .divZero else Niyam.checkedNat (a.val % b.val)) = .ok vr at hbin
        by_cases hbz : b.val = 0
        · rw [if_pos hbz] at hbin; contradiction
        · rw [if_neg hbz] at hbin
          have hdivlt : a.val / b.val < Niyam.limit :=
            Nat.lt_of_le_of_lt (Niyam.nat_div_le_self a.val b.val) a.isLt
          have hmodlt : a.val % b.val < Niyam.limit :=
            Nat.lt_trans (Niyam.nat_mod_lt a.val b.val (Nat.pos_of_ne_zero hbz)) b.isLt
          unfold Niyam.checkedNat at hbin
          rw [dif_pos hmodlt] at hbin; cases hbin
          unfold matchBinary at hlow; dsimp only at hlow
          cases hp1 : dropPrefix [0x59, 0x58, 0x48, 0x85, 0xc9] (bytes.drop s.pc) with
          | none => rw [hp1] at hlow; contradiction
          | some tail1 =>
            rw [hp1] at hlow; dsimp only at hlow
            cases hg : matchFaultGuard bytes 0x84 fault (s.pc + 5) with
            | none => rw [hg] at hlow; contradiction
            | some p1 =>
              rw [hg] at hlow; dsimp only at hlow
              obtain ⟨hp1eq, ga, gb, gc, gd, gtail, hgd, hgrel, hgt⟩ := matchFaultGuard_unpack hg
              cases hp2 : dropPrefix [0x31, 0xd2, 0x48, 0xf7, 0xf1, 0x48, 0x89, 0xd0, 0x50] (bytes.drop p1) with
              | none => rw [hp2] at hlow; contradiction
              | some tail2 =>
                rw [hp2] at hlow; dsimp only at hlow; cases hlow
                have hd0 : bytes.drop s.pc = 0x59 :: 0x58 :: 0x48 :: 0x85 :: 0xc9 :: tail1 := drop_of_prefix hp1
                have hd1 := drop_shift (k := 1) hd0
                have hd2 : bytes.drop (s.pc + 1 + 1) = 0x48 :: 0x85 :: 0xc9 :: tail1 := by
                  rw [Nat.add_assoc]; exact drop_shift (k := 2) hd0
                have hgd' : bytes.drop (s.pc + 1 + 1 + 3) = 0x0f :: 0x84 :: ga :: gb :: gc :: gd :: gtail := hgd
                have hd11 : bytes.drop (s.pc + 1 + 1 + 3 + 6) = 0x31 :: 0xd2 :: 0x48 :: 0xf7 :: 0xf1 :: 0x48 :: 0x89 :: 0xd0 :: 0x50 :: tail2 := by
                  rw [← hp1eq]; exact drop_of_prefix hp2
                have hd13 : bytes.drop (s.pc + 1 + 1 + 3 + 6 + 2) = 0x48 :: 0xf7 :: 0xf1 :: 0x48 :: 0x89 :: 0xd0 :: 0x50 :: tail2 := drop_shift (k := 2) hd11
                have hd16 : bytes.drop (s.pc + 1 + 1 + 3 + 6 + 2 + 3) = 0x48 :: 0x89 :: 0xd0 :: 0x50 :: tail2 := drop_shift (k := 3) hd13
                have hd19 : bytes.drop (s.pc + 1 + 1 + 3 + 6 + 2 + 3 + 3) = 0x50 :: tail2 := drop_shift (k := 3) hd16
                have hzf : (b.val == 0) = false := decide_eq_false hbz
                let s1 := advance { s with rcx := some b.val, stack := a.val :: encodeStack rest } 1
                let s2 := advance { s1 with rax := some a.val, stack := encodeStack rest } 1
                let s3 := advance { s2 with cf := some false, zf := some (b.val == 0) } 3
                let s4 := advance s3 6
                let s5 := advance { s4 with rdx := some 0, cf := some false, zf := some true } 2
                let s6 := advance { s5 with rax := some (a.val / b.val), rdx := some (a.val % b.val), cf := none, zf := none } 3
                let s7 := advance { s6 with rax := some (a.val % b.val) } 3
                have h1 := step_pop_rcx (fault := fault) hd0 hstack
                have h2 := step_pop_rax (fault := fault) (s := s1) hd1 rfl
                have h3 := step_test_rcx (fault := fault) (s := s2) hd2 rfl
                have h4 := step_fault_zf (fault := fault) (s := s3) hgd' hgrel hgt (by change some (b.val == 0) = some false; rw [hzf])
                have h5 := step_xor_edx (fault := fault) (s := s4) hd11
                have h6 := step_div (fault := fault) (s := s5) hd13 rfl rfl rfl hbz hdivlt
                have h7 := step_mov_rax_rdx (fault := fault) (s := s6) hd16 rfl
                have h8 := step_push_rax (fault := fault) (s := s7) hd19 rfl
                exact ⟨_, .hop h1 (.hop h2 (.hop h3 (.hop h4 (.hop h5 (.hop h6 (.hop h7 (.hop h8 (.refl _)))))))), rfl, rfl⟩
  | eq | ne | lt | le | gt | ge =>
    unfold matchBinary at hlow; dsimp only at hlow
    cases hcc : cmpCode _ with
    | none => rw [hcc] at hlow; contradiction
    | some cc =>
      rw [hcc] at hlow; dsimp only at hlow
      cases hp1 : dropPrefix [0x59, 0x58, 0x48, 0x39, 0xc8, 0x0f, cc, 0xc0, 0x0f, 0xb6, 0xc0, 0x50] (bytes.drop s.pc) with
      | none => rw [hp1] at hlow; contradiction
      | some tail1 =>
        rw [hp1] at hlow; dsimp only at hlow; cases hlow
        obtain ⟨br, hvr, hcond⟩ := cmp_agrees _ cc va vb vr hcc hbin
        cases hvr
        have hd0 : bytes.drop s.pc = 0x59 :: 0x58 :: 0x48 :: 0x39 :: 0xc8 :: 0x0f :: cc :: 0xc0 :: 0x0f :: 0xb6 :: 0xc0 :: 0x50 :: tail1 := drop_of_prefix hp1
        have hd1 := drop_shift (k := 1) hd0
        have hd2 : bytes.drop (s.pc + 1 + 1) = 0x48 :: 0x39 :: 0xc8 :: 0x0f :: cc :: 0xc0 :: 0x0f :: 0xb6 :: 0xc0 :: 0x50 :: tail1 := by
          rw [Nat.add_assoc]; exact drop_shift (k := 2) hd0
        have hd11 : bytes.drop (s.pc + 1 + 1 + 9) = 0x50 :: tail1 := drop_shift (k := 9) hd2
        let s1 := advance { s with rcx := some (encodeValue vb), stack := encodeValue va :: encodeStack rest } 1
        let s2 := advance { s1 with rax := some (encodeValue va), stack := encodeStack rest } 1
        let s3 := advance { s2 with rax := some (boolWord br), cf := some (decide (encodeValue va < encodeValue vb)), zf := some (encodeValue va == encodeValue vb) } 9
        have h1 := step_pop_rcx (fault := fault) hd0 hstack
        have h2 := step_pop_rax (fault := fault) (s := s1) hd1 rfl
        have h3 := step_cmp (fault := fault) (s := s2) hd2 rfl rfl hcond
        have h4 := step_push_rax (fault := fault) (s := s3) hd11 rfl
        exact ⟨_, .hop h1 (.hop h2 (.hop h3 (.hop h4 (.refl _)))), rfl, rfl⟩
  | and | or =>
    unfold matchBinary at hlow
    contradiction

/-- Structural lowering correspondence theorem: for every lowered
    `NiyamRuntime.Code` tree whose emitted bytes match `matchLower`, every
    successful stack evaluation `NiyamRuntime.run c vs = .ok vs'` is simulated
    by finite decoded x86-64 `Steps` landing at `endPc` with encoded stack
    `encodeStack vs'`, covering both structural arms of every branch. -/
theorem matchLower_corresponds (bytes : List Nat) (fault : Nat)
    (c : NiyamRuntime.Code) :
    ∀ (pc endPc : Nat) (vs vs' : List Niyam.Value) (s : State),
      matchLower bytes fault c pc = some endPc →
      s.pc = pc →
      s.stack = encodeStack vs →
      NiyamRuntime.run c vs = .ok vs' →
      ∃ s', Steps bytes fault s s' ∧ s'.pc = endPc ∧ s'.stack = encodeStack vs' := by
  induction c with
  | num n =>
    intro pc endPc vs vs' s hlow hpc hstack hrun
    change (do return (← Niyam.checkedNat n) :: vs) = .ok vs' at hrun
    unfold Niyam.checkedNat at hrun
    by_cases hlt : n < Niyam.limit
    · rw [dif_pos hlt] at hrun; cases hrun
      obtain ⟨s', hsteps, hend, hst⟩ := step_push_num bytes fault pc endPc n hlow s hpc
      exact ⟨s', hsteps, hend, by rw [hst, hstack]; rfl⟩
    · rw [dif_neg hlt] at hrun; contradiction
  | boolean b =>
    intro pc endPc vs vs' s hlow hpc hstack hrun
    cases hpc; cases hrun
    unfold matchLower at hlow
    cases hp : dropPrefix [0x6a] (bytes.drop s.pc) with
    | none => rw [hp] at hlow; contradiction
    | some rest =>
      rw [hp] at hlow; dsimp only at hlow
      cases rest with
      | nil => contradiction
      | cons k tail =>
        dsimp only at hlow
        by_cases hk : k = boolWord b
        · rw [if_pos hk] at hlow; cases hlow
          have hdrop : bytes.drop s.pc = 0x6a :: k :: tail := drop_of_prefix hp
          have hlt : boolWord b < 128 := by cases b <;> decide
          have h1 := step_push8 (fault := fault) hdrop (hk.symm ▸ hlt)
          rw [hk, hstack] at h1
          exact ⟨_, .hop h1 (.refl _), rfl, rfl⟩
        · rw [if_neg hk] at hlow; contradiction
  | load d =>
    intro pc endPc vs vs' s hlow hpc hstack hrun
    cases hpc
    change (match vs[d]? with | some v => Except.ok (v :: vs) | none => Except.error Niyam.Fault.type) = Except.ok vs' at hrun
    cases hv : vs[d]? with
    | none => rw [hv] at hrun; contradiction
    | some v =>
      rw [hv] at hrun; cases hrun
      unfold matchLower at hlow
      cases hp : dropPrefix [0xff, 0xb4, 0x24] (bytes.drop s.pc) with
      | none => rw [hp] at hlow; contradiction
      | some rest =>
        rw [hp] at hlow; dsimp only at hlow
        cases hr : read4 rest with
        | none => rw [hr] at hlow; contradiction
        | some p =>
          cases p with
          | mk off tail =>
            rw [hr] at hlow; dsimp only at hlow
            by_cases hoff : off < 2147483648 ∧ off % 8 = 0 ∧ off / 8 = d
            · rw [if_pos hoff] at hlow; cases hlow
              obtain ⟨a, b, c, d', hrest, hveq⟩ := eq_of_read4 hr
              have hdrop : bytes.drop s.pc = 0xff :: 0xb4 :: 0x24 :: a :: b :: c :: d' :: tail := by
                rw [drop_of_prefix hp, hrest]; rfl
              have hget : s.stack[le [a, b, c, d'] / 8]? = some (encodeValue v) := by
                rw [hstack, ← hveq, hoff.2.2]
                exact encodeStack_get vs d v hv
              have hlt' : le [a, b, c, d'] < 2147483648 := hveq ▸ hoff.1
              have hmod' : le [a, b, c, d'] % 8 = 0 := hveq ▸ hoff.2.1
              have h1 := step_load_rsp (fault := fault) hdrop hlt' hmod' hget
              exact ⟨_, Steps.hop h1 (Steps.refl _), rfl, by rw [hstack]; rfl⟩
            · rw [if_neg hoff] at hlow; contradiction
  | dropBelow n =>
    intro pc endPc vs vs' s hlow hpc hstack hrun
    cases hpc
    cases vs with
    | nil => contradiction
    | cons v rest =>
      change (if n ≤ rest.length then Except.ok (v :: rest.drop n) else Except.error Niyam.Fault.type) = Except.ok vs' at hrun
      by_cases hle : n ≤ rest.length
      · rw [if_pos hle] at hrun; cases hrun
        unfold matchLower at hlow
        cases hp1 : dropPrefix [0x58, 0x48, 0x81, 0xc4] (bytes.drop s.pc) with
        | none => rw [hp1] at hlow; contradiction
        | some r1 =>
          rw [hp1] at hlow; dsimp only at hlow
          cases hr : read4 r1 with
          | none => rw [hr] at hlow; contradiction
          | some p =>
            cases p with
            | mk off after =>
              rw [hr] at hlow; dsimp only at hlow
              cases hp2 : dropPrefix [0x50] after with
              | none => rw [hp2] at hlow; contradiction
              | some tail =>
                rw [hp2] at hlow; dsimp only at hlow
                by_cases hoff : off < 2147483648 ∧ off % 8 = 0 ∧ off / 8 = n
                · rw [if_pos hoff] at hlow; cases hlow
                  obtain ⟨a, b, c, d, hrest, hveq⟩ := eq_of_read4 hr
                  have hafter : after = 0x50 :: tail := eq_of_dropPrefix [0x50] after tail hp2
                  have hd0 : bytes.drop s.pc = 0x58 :: 0x48 :: 0x81 :: 0xc4 :: a :: b :: c :: d :: 0x50 :: tail := by
                    rw [drop_of_prefix hp1, hrest, hafter]; rfl
                  have hd1 := drop_shift (k := 1) hd0
                  have hd8 : bytes.drop (s.pc + 1 + 7) = 0x50 :: tail := by
                    rw [Nat.add_assoc]; exact drop_shift (k := 8) hd0
                  have hlen : le [a, b, c, d] / 8 ≤ (encodeStack rest).length := by
                    rw [← hveq, hoff.2.2, encodeStack_length]; exact hle
                  let s1 := advance { s with rax := some (encodeValue v), stack := encodeStack rest } 1
                  let s2 := advance { s1 with stack := (encodeStack rest).drop (le [a, b, c, d] / 8), cf := none, zf := none } 7
                  have h1 := step_pop_rax (fault := fault) hd0 hstack
                  have hlt' : le [a, b, c, d] < 2147483648 := hveq ▸ hoff.1
                  have hmod' : le [a, b, c, d] % 8 = 0 := hveq ▸ hoff.2.1
                  have h2 := step_add_rsp (fault := fault) (s := s1) hd1 hlt' hmod' hlen
                  have h3 := step_push_rax (fault := fault) (s := s2) hd8 rfl
                  refine ⟨_, Steps.hop h1 (Steps.hop h2 (Steps.hop h3 (Steps.refl _))), rfl, ?_⟩
                  change encodeValue v :: (encodeStack rest).drop (le [a, b, c, d] / 8) = encodeValue v :: encodeStack (rest.drop n)
                  rw [← hveq, hoff.2.2, encodeStack_drop]
                · rw [if_neg hoff] at hlow; contradiction
      · rw [if_neg hle] at hrun; contradiction
  | not =>
    intro pc endPc vs vs' s hlow hpc hstack hrun
    cases hpc
    cases vs with
    | nil => contradiction
    | cons v rest =>
      cases v with
      | num _ => contradiction
      | boolean b =>
        cases hrun
        unfold matchLower at hlow
        cases hp : dropPrefix [0x58, 0x48, 0x83, 0xf0, 1, 0x50] (bytes.drop s.pc) with
        | none => rw [hp] at hlow; contradiction
        | some tail =>
          rw [hp] at hlow; dsimp only at hlow; cases hlow
          have hd0 : bytes.drop s.pc = 0x58 :: 0x48 :: 0x83 :: 0xf0 :: 1 :: 0x50 :: tail := drop_of_prefix hp
          have hd1 := drop_shift (k := 1) hd0
          have hd5 : bytes.drop (s.pc + 1 + 4) = 0x50 :: tail := by
            rw [Nat.add_assoc]; exact drop_shift (k := 5) hd0
          have hble : boolWord b ≤ 1 := by cases b <;> decide
          let s1 := advance { s with rax := some (boolWord b), stack := encodeStack rest } 1
          let s2 := advance { s1 with rax := some (1 - boolWord b), cf := some false, zf := some ((1 - boolWord b) == 0) } 4
          have h1 := step_pop_rax (fault := fault) hd0 hstack
          have h2 := step_xor_not (fault := fault) (s := s1) hd1 rfl hble
          have h3 := step_push_rax (fault := fault) (s := s2) hd5 rfl
          refine ⟨_, .hop h1 (.hop h2 (.hop h3 (.refl _))), rfl, ?_⟩
          change (1 - boolWord b) :: encodeStack rest = boolWord (!b) :: encodeStack rest
          rw [bool_not]
  | binary op =>
    intro pc endPc vs vs' s hlow hpc hstack hrun
    cases vs with
    | nil => contradiction
    | cons vb rest1 =>
      cases rest1 with
      | nil => contradiction
      | cons va rest =>
        change (do return (← Niyam.binary op va vb) :: rest) = .ok vs' at hrun
        cases hbin : Niyam.binary op va vb with
        | error _ => rw [hbin] at hrun; contradiction
        | ok vr =>
          rw [hbin] at hrun; cases hrun
          exact step_binary_arith_guard bytes fault pc endPc op hlow va vb vr rest s hpc hstack hbin
  | seq a b iha ihb =>
    intro pc endPc vs vs' s hlow hpc hstack hrun
    unfold matchLower at hlow
    cases ha : matchLower bytes fault a pc with
    | none => rw [ha] at hlow; contradiction
    | some mid =>
      rw [ha] at hlow; dsimp only at hlow
      change (do NiyamRuntime.run b (← NiyamRuntime.run a vs)) = .ok vs' at hrun
      cases hra : NiyamRuntime.run a vs with
      | error _ => rw [hra] at hrun; contradiction
      | ok vm =>
        rw [hra] at hrun
        change NiyamRuntime.run b vm = .ok vs' at hrun
        obtain ⟨sm, hsteps1, hmid, hsm⟩ := iha pc mid vs vm s ha hpc hstack hra
        obtain ⟨sf, hsteps2, hend, hsf⟩ := ihb mid endPc vm vs' sm hlow hmid hsm hrun
        exact ⟨sf, Steps.trans hsteps1 hsteps2, hend, hsf⟩
  | branch yes no ihyes ihno =>
    intro pc endPc vs vs' s hlow hpc hstack hrun
    cases hpc
    cases vs with
    | nil => contradiction
    | cons cond rest =>
      cases cond with
      | num _ => contradiction
      | boolean b =>
        unfold matchLower at hlow
        cases hp1 : dropPrefix [0x58, 0x48, 0x85, 0xc0, 0x0f, 0x84] (bytes.drop s.pc) with
        | none => rw [hp1] at hlow; contradiction
        | some r1 =>
          rw [hp1] at hlow; dsimp only at hlow
          cases hr1 : read4 r1 with
          | none => rw [hr1] at hlow; contradiction
          | some p1 =>
            cases p1 with
            | mk relElse tail1 =>
              rw [hr1] at hlow; dsimp only at hlow
              by_cases hrelE : relElse < 2147483648 ∧ s.pc + 10 + relElse ≠ fault
              · rw [if_pos hrelE] at hlow
                cases hy : matchLower bytes fault yes (s.pc + 10) with
                | none => rw [hy] at hlow; contradiction
                | some yesEnd =>
                  rw [hy] at hlow; dsimp only at hlow
                  cases hp2 : dropPrefix [0xe9] (bytes.drop yesEnd) with
                  | none => rw [hp2] at hlow; contradiction
                  | some r2 =>
                    rw [hp2] at hlow; dsimp only at hlow
                    cases hr2 : read4 r2 with
                    | none => rw [hr2] at hlow; contradiction
                    | some p2 =>
                      cases p2 with
                      | mk relEnd tail2 =>
                        rw [hr2] at hlow; dsimp only at hlow
                        by_cases hjmp : relEnd < 2147483648 ∧ yesEnd + 5 = s.pc + 10 + relElse
                        · rw [if_pos hjmp] at hlow
                          cases hn : matchLower bytes fault no (s.pc + 10 + relElse) with
                          | none => rw [hn] at hlow; contradiction
                          | some noEnd =>
                            rw [hn] at hlow; dsimp only at hlow
                            by_cases hjoin : s.pc + 10 + relElse + relEnd = noEnd
                            · rw [if_pos hjoin] at hlow; cases hlow
                              obtain ⟨a, b', c, d, hr1eq, hre1⟩ := eq_of_read4 hr1
                              obtain ⟨e, f, g, h', hr2eq, hre2⟩ := eq_of_read4 hr2
                              have hd0 : bytes.drop s.pc = 0x58 :: 0x48 :: 0x85 :: 0xc0 :: 0x0f :: 0x84 :: a :: b' :: c :: d :: tail1 := by
                                rw [drop_of_prefix hp1, hr1eq]; rfl
                              have hd1 := drop_shift (k := 1) hd0
                              have hd4 : bytes.drop (s.pc + 1 + 3) = 0x0f :: 0x84 :: a :: b' :: c :: d :: tail1 := by
                                rw [Nat.add_assoc]; exact drop_shift (k := 4) hd0
                              have hdJmp : bytes.drop yesEnd = 0xe9 :: e :: f :: g :: h' :: tail2 := by
                                rw [drop_of_prefix hp2, hr2eq]; rfl
                              let s1 := advance { s with rax := some (boolWord b), stack := encodeStack rest } 1
                              let s2 := advance { s1 with cf := some false, zf := some (boolWord b == 0) } 3
                              have h1 := step_pop_rax (fault := fault) hd0 hstack
                              have h2 := step_test_rax (fault := fault) (s := s1) hd1 rfl
                              have ht_ne : s2.pc + 6 + le [a, b', c, d] ≠ fault := by
                                change s.pc + 1 + 3 + 6 + le [a, b', c, d] ≠ fault
                                rw [← hre1]; exact hrelE.2
                              have h3 := step_jz_branch (fault := fault) (s := s2) hd4 (hre1 ▸ hrelE.1) ht_ne rfl
                              cases b with
                              | true =>
                                change NiyamRuntime.run yes rest = .ok vs' at hrun
                                have h3t : step bytes fault s2 = some (advance s2 6) := h3
                                obtain ⟨sy, hstepsY, hsy_pc, hsy_stack⟩ := ihyes (s.pc + 10) yesEnd rest vs' (advance s2 6) hy rfl rfl hrun
                                have hdJmp' : bytes.drop sy.pc = 0xe9 :: e :: f :: g :: h' :: tail2 := hsy_pc ▸ hdJmp
                                have h4 := step_jmp (fault := fault) (s := sy) hdJmp' (hre2 ▸ hjmp.1)
                                have hsf_pc : (advance sy (5 + le [e, f, g, h'])).pc = endPc := by
                                  change sy.pc + (5 + le [e, f, g, h']) = endPc
                                  rw [hsy_pc, ← Nat.add_assoc, ← hre2, hjmp.2, hjoin]
                                exact ⟨_, .hop h1 (.hop h2 (.hop h3t (Steps.trans hstepsY (.hop h4 (.refl _))))), hsf_pc, hsy_stack⟩
                              | false =>
                                change NiyamRuntime.run no rest = .ok vs' at hrun
                                have h3f : step bytes fault s2 = some { s2 with pc := s.pc + 10 + relElse } := by
                                  rw [h3, ← hre1]; rfl
                                obtain ⟨sn, hstepsN, hsn_pc, hsn_stack⟩ := ihno (s.pc + 10 + relElse) endPc rest vs' { s2 with pc := s.pc + 10 + relElse } hn rfl rfl hrun
                                exact ⟨sn, .hop h1 (.hop h2 (.hop h3f hstepsN)), hsn_pc, hsn_stack⟩
                            · rw [if_neg hjoin] at hlow; contradiction
                        · rw [if_neg hjmp] at hlow; contradiction
              · rw [if_neg hrelE] at hlow; contradiction

/-- Explicit both-branch structural lowering correspondence theorem: for any
    lowered conditional `.branch yes no`, BOTH the `true` (`yes`) arm AND the
    `false` (`no`) arm are verified against the decoded x86-64 bytes for every
    admitted stack and register state, not only a single concrete taken path. -/
theorem lower_branch_both_paths (bytes : List Nat) (fault pc endPc : Nat)
    (yes no : NiyamRuntime.Code)
    (hlow : matchLower bytes fault (.branch yes no) pc = some endPc) :
    (∀ vs vs' s, s.pc = pc → s.stack = encodeStack (.boolean true :: vs) →
      NiyamRuntime.run yes vs = .ok vs' →
      ∃ s', Steps bytes fault s s' ∧ s'.pc = endPc ∧ s'.stack = encodeStack vs') ∧
    (∀ vs vs' s, s.pc = pc → s.stack = encodeStack (.boolean false :: vs) →
      NiyamRuntime.run no vs = .ok vs' →
      ∃ s', Steps bytes fault s s' ∧ s'.pc = endPc ∧ s'.stack = encodeStack vs') := by
  constructor
  · intro vs vs' s hpc hstack hrun
    exact matchLower_corresponds bytes fault (.branch yes no) pc endPc (.boolean true :: vs) vs' s hlow hpc hstack hrun
  · intro vs vs' s hpc hstack hrun
    exact matchLower_corresponds bytes fault (.branch yes no) pc endPc (.boolean false :: vs) vs' s hlow hpc hstack hrun

/-- Connects `lowerMatches` and `NiyamRuntime.run` directly to finite decoded
    x86-64 `Steps` starting at ELF entry 176 and terminating at `stop` with
    singleton encoded witness `[encodeValue w]`. -/
theorem check_lowered_program (bytes : List Nat) (stop fault : Nat)
    (c : NiyamRuntime.Code) (w : Niyam.Value)
    (hmatch : lowerMatches bytes stop fault c = true)
    (hrun : NiyamRuntime.run c [] = .ok [w]) :
    validElfHeader bytes = true ∧ controlFlow bytes stop fault = true ∧
    ∃ s', Steps bytes fault { pc := 176 } s' ∧ s'.pc = stop ∧ s'.stack = [encodeValue w] := by
  unfold lowerMatches at hmatch
  have h1 := bool_and_left hmatch
  have hml_beq := bool_and_right hmatch
  have h2 := bool_and_left h1
  have hcf := bool_and_right h1
  have h3 := bool_and_left h2
  have h4 := bool_and_left h3
  have hv := bool_and_left h4
  have hm : matchLower bytes fault c 176 = some stop := by
    cases e : matchLower bytes fault c 176 with
    | none => rw [e] at hml_beq; contradiction
    | some k =>
      rw [e] at hml_beq
      have hkeq : k = stop := of_decide_eq_true hml_beq
      rw [hkeq]
  exact ⟨hv, hcf, matchLower_corresponds bytes fault c 176 stop [] [w] { pc := 176 } hm rfl rfl hrun⟩

#print axioms add_no_wrap
#print axioms sub_no_borrow
#print axioms mul_no_wrap
#print axioms add_carry
#print axioms sub_borrow
#print axioms mul_carry
#print axioms deterministic
#print axioms div_agrees
#print axioms rem_agrees
#print axioms cmp_agrees
#print axioms Steps.trans
#print axioms matchLower_corresponds
#print axioms lower_branch_both_paths
#print axioms check_lowered_program
end NiyamNative
