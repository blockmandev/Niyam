-- Append after Core.lean and Runtime.lean.
-- Independent executable-byte decoder for the straight-line unsigned x86-64 subset.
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

/-- Only accepting arithmetic guard paths are interpreted. A taken fault guard,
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
    if rel < 2147483648 ∧ s.pc + 6 + rel = fault then
      if (cc == 0x82 && s.cf == some false) || (cc == 0x84 && s.zf == some false) then
        some (advance s 6)
      else none
    else none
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

def faultStub : List Nat := [0xbf,2,0,0,0,0xb8,60,0,0,0,0x0f,0x05]

def check (bytes : List Nat) (stop fault : Nat) : Option (List Nat) := do
  if !(176 < stop && stop < fault && bytes.drop fault == faultStub) then none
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
