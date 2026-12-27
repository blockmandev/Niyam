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

/-- Only accepting arithmetic guard paths are interpreted; ordinary conditional
    branches may take either direction. A taken fault guard,
    wrong displacement, unsupported encoding, stack underflow or bad division
    rejects the certificate. The fault stub is separately matched exactly. -/
def step (bytes : List Nat) (fault : Nat) (s : State) : Option State :=
  match bytes.drop s.pc with
  | 0x6a :: n :: _ =>
    if n < 128 then some (advance { s with stack := n :: s.stack } 2) else none
  | 0x68 :: a :: b :: c :: d :: _ =>
    let n := le [a,b,c,d]
    if n < 2147483648 then some (advance { s with stack := n :: s.stack } 5) else none
  | 0x48 :: 0xb8 :: a :: b :: c :: d :: e :: f :: g :: h :: _ =>
    let n := le [a,b,c,d,e,f,g,h]
    if n < modulus then some (advance { s with rax := some n } 10) else none
  | 0x50 :: _ => do
    let v ← s.rax
    some (advance { s with stack := v :: s.stack } 1)
  | 0x58 :: _ => match s.stack with
    | a :: xs => some (advance { s with rax := some a, stack := xs } 1)
    | [] => none
  | 0x59 :: _ => match s.stack with
    | a :: xs => some (advance { s with rcx := some a, stack := xs } 1)
    | [] => none
  | 0xff :: 0xb4 :: 0x24 :: a :: b :: c :: d :: _ =>
    let n := le [a,b,c,d]
    if n < 2147483648 ∧ n % 8 = 0 then
      match s.stack[n / 8]? with
      | some v => some (advance { s with stack := v :: s.stack } 7)
      | none => none
    else none
  | 0x48 :: 0x81 :: 0xc4 :: a :: b :: c :: d :: _ =>
    let n := le [a,b,c,d]
    if n < 2147483648 ∧ n % 8 = 0 ∧ n / 8 ≤ s.stack.length then
      some (advance { s with stack := s.stack.drop (n / 8), cf := none, zf := none } 7)
    else none
  | 0x48 :: 0x01 :: 0xc8 :: _ => do
    let a ← s.rax
    let b ← s.rcx
    let (v, cf) := addWord a b
    some (advance { s with rax := some v, cf := some cf, zf := some (v == 0) } 3)
  | 0x48 :: 0x29 :: 0xc8 :: _ => do
    let a ← s.rax
    let b ← s.rcx
    let (v, cf) := subWord a b
    some (advance { s with rax := some v, cf := some cf, zf := some (v == 0) } 3)
  | 0x48 :: 0xf7 :: 0xe1 :: _ => do
    let a ← s.rax
    let b ← s.rcx
    let (lo, hi, cf) := mulWord a b
    some (advance { s with rax := some lo, rdx := some hi, cf := some cf, zf := none } 3)
  | 0x48 :: 0x85 :: 0xc9 :: _ => do
    let b ← s.rcx
    some (advance { s with cf := some false, zf := some (b == 0) } 3)
  | 0x48 :: 0x85 :: 0xc0 :: _ => do
    let a ← s.rax
    some (advance { s with cf := some false, zf := some (a == 0) } 3)
  | 0x48 :: 0x83 :: 0xf0 :: 1 :: _ => do
    let a ← s.rax
    if a ≤ 1 then
      let v := 1 - a
      some (advance { s with rax := some v, cf := some false, zf := some (v == 0) } 4)
    else none
  | 0x48 :: 0x39 :: 0xc8 :: 0x0f :: cc :: 0xc0 :: 0x0f :: 0xb6 :: 0xc0 :: _ => do
    let a ← s.rax
    let b ← s.rcx
    let v ← condition cc a b
    some (advance { s with rax := some (boolWord v), cf := some (decide (a < b)), zf := some (a == b) } 9)
  | 0x31 :: 0xd2 :: _ =>
    some (advance { s with rdx := some 0, cf := some false, zf := some true } 2)
  | 0x48 :: 0xf7 :: 0xf1 :: _ => do
    let hi ← s.rdx
    let lo ← s.rax
    let b ← s.rcx
    let dividend := hi * modulus + lo
    if b != 0 && decide (dividend / b < modulus) then
      some (advance { s with rax := some (dividend / b), rdx := some (dividend % b), cf := none, zf := none } 3)
    else none
  | 0x48 :: 0x89 :: 0xd0 :: _ => do
    let v ← s.rdx
    some (advance { s with rax := some v } 3)
  | 0x0f :: cc :: a :: b :: c :: d :: _ =>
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
  | 0xe9 :: a :: b :: c :: d :: _ =>
    let rel := le [a,b,c,d]
    if rel < 2147483648 then some (advance s (5 + rel)) else none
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

def check (bytes : List Nat) (stop fault : Nat) : Option (List Nat) := do
  if !(176 < stop && stop < fault && bytes.drop fault == faultStub) then none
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

#print axioms add_no_wrap
#print axioms sub_no_borrow
#print axioms mul_no_wrap
#print axioms add_carry
#print axioms sub_borrow
#print axioms mul_carry
#print axioms deterministic
end NiyamNative
