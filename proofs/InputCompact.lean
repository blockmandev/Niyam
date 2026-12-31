-- Append after InputRewrite. An abstract register-selection plan. Native
-- opcodes, register allocation, ABI and the input/output stubs remain trusted.
namespace NiyamInputCompact
open Niyam NiyamInput NiyamInputOptimize

inductive Plan where
  | input
  | literal (n : Nat)
  | immediate (o : ArithOp) (a : Plan) (n : Nat)
  | inputRight (o : ArithOp) (a : Plan)
  | binary (o : ArithOp) (a b : Plan)

def expand : Plan → Tree
  | .input => .input
  | .literal n => .num n
  | .immediate o a n => .binary o (expand a) (.num n)
  | .inputRight o a => .binary o (expand a) .input
  | .binary o a b => .binary o (expand a) (expand b)

def combine (o : ArithOp) (a b : Nat × Bool) : Nat × Bool :=
  let (v, carry) := wordBinary o a.1 b.1
  (v, a.2 && b.2 && !carry)

-- The Boolean tracks absence of carry/borrow in the modeled word operations,
-- not the actual processor flags of the chosen machine instruction.
def evaluate : Plan → Nat → Nat × Bool
  | .input, x => (x, true)
  | .literal n, _ => (n, true)
  | .immediate o a n, x => combine o (evaluate a x) (n, true)
  | .inputRight o a, x => combine o (evaluate a x) (x, true)
  | .binary o a b, x => combine o (evaluate a x) (evaluate b x)

theorem literal_correct (k : Nat) (x n : Fin limit)
    (h : evalIn [.num x] (source (.num k)) = .ok (.num n)) :
    (k, true) = (n.val, true) := by
  change checkedNat k = .ok (.num n) at h
  unfold checkedNat at h
  split at h
  next hk => cases h; rfl
  next => contradiction

theorem input_correct (x n : Fin limit)
    (h : evalIn [.num x] (source .input) = .ok (.num n)) :
    (x.val, true) = (n.val, true) := by
  change (Except.ok (.num x) : Except Fault Value) = .ok (.num n) at h
  cases h
  rfl

theorem combine_correct (o : ArithOp) (a b : Tree) (x n : Fin limit)
    (l r : Nat × Bool)
    (hl : ∀ v : Fin limit, evalIn [.num x] (source a) = .ok (.num v) → l = (v.val, true))
    (hr : ∀ v : Fin limit, evalIn [.num x] (source b) = .ok (.num v) → r = (v.val, true))
    (h : evalIn [.num x] (source (.binary o a b)) = .ok (.num n)) :
    combine o l r = (n.val, true) := by
  obtain ⟨va, vb, ha, hb, hv⟩ := binary_eval o a b (.num x) (.num n) h
  cases va with
  | boolean v => cases o <;> cases vb <;> contradiction
  | num va =>
    cases vb with
    | boolean v => cases o <;> contradiction
    | num vb =>
      rw [hl va ha, hr vb hb]
      unfold combine
      change (let (v, carry) := wordBinary o va.val vb.val; (v, true && true && !carry)) = _
      rw [word_agrees o va vb n hv]
      rfl

theorem selection_correct (p : Plan) (x n : Fin limit)
    (h : evalIn [.num x] (source (expand p)) = .ok (.num n)) :
    evaluate p x.val = (n.val, true) := by
  induction p generalizing n with
  | input => exact input_correct x n h
  | literal k => exact literal_correct k x n h
  | immediate o a k ih =>
    exact combine_correct o (expand a) (.num k) x n (evaluate a x.val) (k, true)
      ih (fun v hv => literal_correct k x v hv) h
  | inputRight o a ih =>
    exact combine_correct o (expand a) .input x n (evaluate a x.val) (x.val, true)
      ih (fun v hv => input_correct x v hv) h
  | binary o a b iha ihb =>
    exact combine_correct o (expand a) (expand b) x n (evaluate a x.val) (evaluate b x.val) iha ihb h

#print axioms literal_correct
#print axioms input_correct
#print axioms combine_correct
#print axioms selection_correct

-- Decoded x86-64 register/immediate/spill and admission-guard semantics for
-- the compact direct ELF profile (offsets 253 .. bytes.length - 64).
-- Combined with NativeIO.lean (ELF header 0..176, parser 176..253, printer
-- last 64 bytes), every emitted compact ELF byte is independently decoded.
open NiyamNative

def signExt8 (b : Nat) : Nat :=
  if b < 128 then b else modulus - (256 - b)

def signExt32 (w : Nat) : Nat :=
  if w < 2147483648 then w else modulus - (4294967296 - w)

def rel8 (pc d : Nat) : Option Nat :=
  if d < 128 then some (pc + 2 + d)
  else if d < 256 ∧ 256 - d ≤ pc + 2 then some (pc + 2 - (256 - d))
  else none

def rel32 (pc w : Nat) : Option Nat :=
  if w < 2147483648 then some (pc + 6 + w)
  else if w < 4294967296 ∧ 4294967296 - w ≤ pc + 6 then some (pc + 6 - (4294967296 - w))
  else none

inductive GuardOp where
  | eq | lt | le | gt | ge
  deriving DecidableEq

structure Guard where
  op : GuardOp
  bound : Nat
  deriving DecidableEq

def guardHolds (g : Guard) (x : Nat) : Bool :=
  match g.op with
  | .eq => decide (x = g.bound)
  | .lt => decide (x < g.bound)
  | .le => decide (x ≤ g.bound)
  | .gt => decide (g.bound < x)
  | .ge => decide (g.bound ≤ x)

def allGuardsHold : List Guard → Nat → Bool
  | [], _ => true
  | g :: gs, x => guardHolds g x && allGuardsHold gs x

def failCC : GuardOp → Nat
  | .eq => 5 -- jne
  | .lt => 3 -- jae
  | .le => 7 -- ja
  | .gt => 6 -- jbe
  | .ge => 2 -- jb

def jccTaken (cc : Nat) (cf zf : Bool) : Option Bool :=
  match cc with
  | 2 => some cf
  | 3 => some (!cf)
  | 5 => some (!zf)
  | 6 => some (cf || zf)
  | 7 => some (!cf && !zf)
  | _ => none

theorem failCC_agrees (g : Guard) (x : Nat) :
    jccTaken (failCC g.op) (decide (x < g.bound)) (decide (x = g.bound)) =
      some (!(guardHolds g x)) := by
  cases g with
  | mk op k =>
    cases op with
    | eq => rfl
    | lt => rfl
    | ge =>
      unfold failCC jccTaken guardHolds; dsimp only
      by_cases h : k ≤ x
      · rw [decide_eq_true h, decide_eq_false (Nat.not_lt_of_ge h)]; rfl
      · rw [decide_eq_false h, decide_eq_true (Nat.lt_of_not_ge h)]; rfl
    | le =>
      unfold failCC jccTaken guardHolds; dsimp only
      by_cases hlt : x < k
      · rw [decide_eq_true hlt, decide_eq_true (Nat.le_of_lt hlt)]
        rw [decide_eq_false (Nat.ne_of_lt hlt)]; rfl
      · by_cases heq : x = k
        · rw [decide_eq_false hlt, decide_eq_true heq, decide_eq_true (Nat.le_of_eq heq)]; rfl
        · have hnotle : ¬ x ≤ k := fun hle =>
            heq (Nat.le_antisymm hle (Nat.le_of_not_lt hlt))
          rw [decide_eq_false hlt, decide_eq_false heq, decide_eq_false hnotle]; rfl
    | gt =>
      unfold failCC jccTaken guardHolds; dsimp only
      by_cases hlt : x < k
      · rw [decide_eq_true hlt, decide_eq_false (Nat.not_lt_of_ge (Nat.le_of_lt hlt))]; rfl
      · by_cases heq : x = k
        · rw [decide_eq_false hlt, decide_eq_true heq, decide_eq_false (Nat.not_lt_of_ge (Nat.le_of_eq heq))]; rfl
        · have hgt : k < x := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h => heq h.symm)
          rw [decide_eq_false hlt, decide_eq_false heq, decide_eq_true hgt]; rfl

structure CompactState where
  pc : Nat
  rax : Option Nat := none
  rcx : Option Nat := none
  rdi : Option Nat := none
  cf : Option Bool := none
  zf : Option Bool := none
  stack : List Nat := []

def cAdvance (s : CompactState) (n : Nat) : CompactState :=
  { s with pc := s.pc + n }

def compactStepRexW (rest : List Nat) (s : CompactState) : Option CompactState :=
  match rest with
  | b1 :: r1 =>
    match b1 with
    | 0x89 =>
      match r1 with
      | b2 :: _ =>
        match b2 with
        | 0xc7 =>
          match s.rax with
          | some v => some (cAdvance { s with rdi := some v } 3)
          | none => none
        | 0xf8 =>
          match s.rdi with
          | some v => some (cAdvance { s with rax := some v } 3)
          | none => none
        | 0xc1 =>
          match s.rax with
          | some v => some (cAdvance { s with rcx := some v } 3)
          | none => none
        | _ => none
      | [] => none
    | 0xb8 =>
      match r1 with
      | a :: b :: c :: d :: e :: f :: g :: h :: _ =>
        let n := le [a, b, c, d, e, f, g, h]
        if n < modulus then some (cAdvance { s with rax := some n } 10) else none
      | _ => none
    | 0xb9 =>
      match r1 with
      | a :: b :: c :: d :: e :: f :: g :: h :: _ =>
        let n := le [a, b, c, d, e, f, g, h]
        if n < modulus then some (cAdvance { s with rcx := some n } 10) else none
      | _ => none
    | 0x83 =>
      match r1 with
      | b2 :: imm :: _ =>
        if imm < 256 then
          let k := signExt8 imm
          match b2 with
          | 0xf8 =>
            match s.rax with
            | some a => some (cAdvance { s with cf := some (decide (a < k)), zf := some (decide (a = k)) } 4)
            | none => none
          | 0xc0 =>
            match s.rax with
            | some a => some (cAdvance { s with rax := some (wordBinary .add a k).1 } 4)
            | none => none
          | 0xe8 =>
            match s.rax with
            | some a => some (cAdvance { s with rax := some (wordBinary .sub a k).1 } 4)
            | none => none
          | _ => none
        else none
      | _ => none
    | 0x6b =>
      match r1 with
      | 0xc0 :: imm :: _ =>
        if imm < 256 then
          let k := signExt8 imm
          match s.rax with
          | some a => some (cAdvance { s with rax := some (wordBinary .mul a k).1 } 4)
          | none => none
        else none
      | _ => none
    | 0x3d =>
      match r1 with
      | a :: b :: c :: d :: _ =>
        let w := le [a, b, c, d]
        if w < 4294967296 then
          let k := signExt32 w
          match s.rax with
          | some x => some (cAdvance { s with cf := some (decide (x < k)), zf := some (decide (x = k)) } 6)
          | none => none
        else none
      | _ => none
    | 0x05 =>
      match r1 with
      | a :: b :: c :: d :: _ =>
        let w := le [a, b, c, d]
        if w < 4294967296 then
          match s.rax with
          | some x => some (cAdvance { s with rax := some (wordBinary .add x (signExt32 w)).1 } 6)
          | none => none
        else none
      | _ => none
    | 0x2d =>
      match r1 with
      | a :: b :: c :: d :: _ =>
        let w := le [a, b, c, d]
        if w < 4294967296 then
          match s.rax with
          | some x => some (cAdvance { s with rax := some (wordBinary .sub x (signExt32 w)).1 } 6)
          | none => none
        else none
      | _ => none
    | 0x69 =>
      match r1 with
      | 0xc0 :: a :: b :: c :: d :: _ =>
        let w := le [a, b, c, d]
        if w < 4294967296 then
          match s.rax with
          | some x => some (cAdvance { s with rax := some (wordBinary .mul x (signExt32 w)).1 } 7)
          | none => none
        else none
      | _ => none
    | 0x39 =>
      match r1 with
      | 0xc8 :: _ =>
        match s.rax, s.rcx with
        | some a, some b => some (cAdvance { s with cf := some (decide (a < b)), zf := some (decide (a = b)) } 3)
        | _, _ => none
      | _ => none
    | 0x01 =>
      match r1 with
      | b2 :: _ =>
        match b2 with
        | 0xc8 =>
          match s.rax, s.rcx with
          | some a, some b => some (cAdvance { s with rax := some (wordBinary .add a b).1 } 3)
          | _, _ => none
        | 0xf8 =>
          match s.rax, s.rdi with
          | some a, some b => some (cAdvance { s with rax := some (wordBinary .add a b).1 } 3)
          | _, _ => none
        | _ => none
      | [] => none
    | 0x29 =>
      match r1 with
      | b2 :: _ =>
        match b2 with
        | 0xc8 =>
          match s.rax, s.rcx with
          | some a, some b => some (cAdvance { s with rax := some (wordBinary .sub a b).1 } 3)
          | _, _ => none
        | 0xf8 =>
          match s.rax, s.rdi with
          | some a, some b => some (cAdvance { s with rax := some (wordBinary .sub a b).1 } 3)
          | _, _ => none
        | _ => none
      | [] => none
    | 0xf7 =>
      match r1 with
      | b2 :: _ =>
        match b2 with
        | 0xe1 =>
          match s.rax, s.rcx with
          | some a, some b => some (cAdvance { s with rax := some (wordBinary .mul a b).1 } 3)
          | _, _ => none
        | 0xe7 =>
          match s.rax, s.rdi with
          | some a, some b => some (cAdvance { s with rax := some (wordBinary .mul a b).1 } 3)
          | _, _ => none
        | _ => none
      | [] => none
    | _ => none
  | [] => none

/-- Exact modeled x86-64 instruction subset for compact register/immediate/spill
    selection and unsigned runtime admission guards. Any opcode outside this
    subset returns `none`. -/
def compactStep (bytes : List Nat) (s : CompactState) : Option CompactState :=
  match bytes.drop s.pc with
  | [] => none
  | b0 :: rest =>
    match b0 with
    | 0x48 => compactStepRexW rest s
    | 0x31 =>
      match rest with
      | 0xc0 :: _ => some (cAdvance { s with rax := some 0 } 2)
      | _ => none
    | 0x6a =>
      match rest with
      | imm :: _ =>
        if imm < 256 then some (cAdvance { s with stack := signExt8 imm :: s.stack } 2) else none
      | [] => none
    | 0x50 =>
      match s.rax with
      | some v => some (cAdvance { s with stack := v :: s.stack } 1)
      | none => none
    | 0x58 =>
      match s.stack with
      | v :: xs => some (cAdvance { s with rax := some v, stack := xs } 1)
      | [] => none
    | 0xb8 =>
      match rest with
      | a :: b :: c :: d :: _ =>
        let w := le [a, b, c, d]
        if w < 4294967296 then some (cAdvance { s with rax := some w } 5) else none
      | _ => none
    | 0xb9 =>
      match rest with
      | a :: b :: c :: d :: _ =>
        let w := le [a, b, c, d]
        if w < 4294967296 then some (cAdvance { s with rcx := some w } 5) else none
      | _ => none
    | 0x0f =>
      match rest with
      | op2 :: a :: b :: c :: d :: _ =>
        if 0x80 ≤ op2 then
          match s.cf, s.zf with
          | some cf, some zf =>
            match jccTaken (op2 - 0x80) cf zf, rel32 s.pc (le [a, b, c, d]) with
            | some taken, some target =>
              some (if taken then { s with pc := target } else cAdvance s 6)
            | _, _ => none
          | _, _ => none
        else none
      | _ => none
    | _ =>
      if 0x70 ≤ b0 ∧ b0 ≤ 0x77 then
        match rest with
        | d :: _ =>
          match s.cf, s.zf with
          | some cf, some zf =>
            match jccTaken (b0 - 0x70) cf zf, rel8 s.pc d with
            | some taken, some target =>
              some (if taken then { s with pc := target } else cAdvance s 2)
            | _, _ => none
          | _, _ => none
        | [] => none
      else none

inductive CompactSteps (bytes : List Nat) : CompactState → CompactState → Prop
  | refl (s : CompactState) : CompactSteps bytes s s
  | hop {s t u : CompactState} : compactStep bytes s = some t →
      CompactSteps bytes t u → CompactSteps bytes s u

theorem CompactSteps.trans {bytes : List Nat} {s t u : CompactState}
    (h1 : CompactSteps bytes s t) (h2 : CompactSteps bytes t u) :
    CompactSteps bytes s u := by
  induction h1 with
  | refl => exact h2
  | hop hs _ ih => exact .hop hs (ih h2)

def hasInput : Plan → Bool
  | .input => true
  | .inputRight _ _ => true
  | .literal _ => false
  | .immediate _ a _ => hasInput a
  | .binary _ a b => hasInput a || hasInput b

def matchLiteralRcx (bytes : List Nat) (n pc : Nat) : Option Nat :=
  match dropPrefix [0xb9] (bytes.drop pc) with
  | some r =>
    match read4 r with
    | some (w, _) => if w < 4294967296 ∧ w = n then some (pc + 5) else none
    | none => none
  | none =>
    match dropPrefix [0x48, 0xb9] (bytes.drop pc) with
    | some r =>
      match read8 r with
      | some (w, _) => if w < modulus ∧ w = n then some (pc + 10) else none
      | none => none
    | none => none

def matchLiteralRax (bytes : List Nat) (n pc : Nat) : Option Nat :=
  match dropPrefix [0x31, 0xc0] (bytes.drop pc) with
  | some _ => if n = 0 then some (pc + 2) else none
  | none =>
    match dropPrefix [0x6a] (bytes.drop pc) with
    | some r =>
      match r with
      | imm :: op2 :: _ =>
        if op2 = 0x58 ∧ imm < 256 ∧ signExt8 imm = n then some (pc + 3) else none
      | _ => none
    | none =>
      match dropPrefix [0xb8] (bytes.drop pc) with
      | some r =>
        match read4 r with
        | some (w, _) => if w < 4294967296 ∧ w = n then some (pc + 5) else none
        | none => none
      | none =>
        match dropPrefix [0x48, 0xb8] (bytes.drop pc) with
        | some r =>
          match read8 r with
          | some (w, _) => if w < modulus ∧ w = n then some (pc + 10) else none
          | none => none
        | none => none

def matchRegOp (bytes : List Nat) (o : ArithOp) (inputRight : Bool) (pc : Nat) : Option Nat :=
  let pat :=
    match o, inputRight with
    | .add, false => [0x48, 0x01, 0xc8]
    | .sub, false => [0x48, 0x29, 0xc8]
    | .mul, false => [0x48, 0xf7, 0xe1]
    | .add, true => [0x48, 0x01, 0xf8]
    | .sub, true => [0x48, 0x29, 0xf8]
    | .mul, true => [0x48, 0xf7, 0xe7]
  match dropPrefix pat (bytes.drop pc) with
  | some _ => some (pc + 3)
  | none => none

def matchImmediate (bytes : List Nat) (o : ArithOp) (n pc : Nat) : Option Nat :=
  let p8 := match o with
    | .add => [0x48, 0x83, 0xc0]
    | .sub => [0x48, 0x83, 0xe8]
    | .mul => [0x48, 0x6b, 0xc0]
  match dropPrefix p8 (bytes.drop pc) with
  | some (imm :: _) => if imm < 256 ∧ signExt8 imm = n then some (pc + 4) else none
  | _ =>
    let p32 := match o with
      | .add => [0x48, 0x05]
      | .sub => [0x48, 0x2d]
      | .mul => [0x48, 0x69, 0xc0]
    match dropPrefix p32 (bytes.drop pc) with
    | some r =>
      match read4 r with
      | some (w, _) =>
        if w < 4294967296 ∧ signExt32 w = n then some (pc + p32.length + 4) else none
      | none => none
    | none =>
      match matchLiteralRcx bytes n pc with
      | some mid => matchRegOp bytes o false mid
      | none => none

def matchPlan (bytes : List Nat) : Plan → Nat → Option Nat
  | .input, pc =>
    match dropPrefix [0x48, 0x89, 0xf8] (bytes.drop pc) with
    | some _ => some (pc + 3)
    | none => none
  | .literal n, pc => matchLiteralRax bytes n pc
  | .immediate o a n, pc =>
    match matchPlan bytes a pc with
    | some mid => matchImmediate bytes o n mid
    | none => none
  | .inputRight o a, pc =>
    match matchPlan bytes a pc with
    | some mid => matchRegOp bytes o true mid
    | none => none
  | .binary o a b, pc =>
    match matchPlan bytes a pc with
    | none => none
    | some p1 =>
      match dropPrefix [0x50] (bytes.drop p1) with
      | none => none
      | some _ =>
        match matchPlan bytes b (p1 + 1) with
        | none => none
        | some p2 =>
          match dropPrefix [0x48, 0x89, 0xc1, 0x58] (bytes.drop p2) with
          | none => none
          | some _ => matchRegOp bytes o false (p2 + 4)

def matchCmp (bytes : List Nat) (n pc : Nat) : Option Nat :=
  match dropPrefix [0x48, 0x83, 0xf8] (bytes.drop pc) with
  | some (imm :: _) => if imm < 256 ∧ signExt8 imm = n then some (pc + 4) else none
  | _ =>
    match dropPrefix [0x48, 0x3d] (bytes.drop pc) with
    | some r =>
      match read4 r with
      | some (w, _) => if w < 4294967296 ∧ signExt32 w = n then some (pc + 6) else none
      | none => none
    | none =>
      match matchLiteralRcx bytes n pc with
      | none => none
      | some mid =>
        match dropPrefix [0x48, 0x39, 0xc8] (bytes.drop mid) with
        | some _ => some (mid + 3)
        | none => none

def matchJcc (bytes : List Nat) (cc failPc pc : Nat) : Option Nat :=
  match dropPrefix [0x70 + cc] (bytes.drop pc) with
  | some (d :: _) =>
    if rel8 pc d = some failPc then some (pc + 2) else none
  | _ =>
    match dropPrefix [0x0f, 0x80 + cc] (bytes.drop pc) with
    | some r =>
      match read4 r with
      | some (w, _) => if rel32 pc w = some failPc then some (pc + 6) else none
      | none => none
    | none => none

def matchGuard (bytes : List Nat) (failPc : Nat) (g : Guard) (pc : Nat) : Option Nat :=
  match matchCmp bytes g.bound pc with
  | none => none
  | some mid => matchJcc bytes (failCC g.op) failPc mid

def matchGuards (bytes : List Nat) (failPc : Nat) : List Guard → Nat → Option Nat
  | [], pc => some pc
  | g :: gs, pc =>
    match matchGuard bytes failPc g pc with
    | none => none
    | some mid => matchGuards bytes failPc gs mid

def matchCompactBody (bytes : List Nat) (p : Plan) (pc : Nat) : Option Nat :=
  match p with
  | .input => some pc
  | _ =>
    match hasInput p with
    | true =>
      match dropPrefix [0x48, 0x89, 0xc7] (bytes.drop pc) with
      | none => none
      | some _ => matchPlan bytes p (pc + 3)
    | false =>
      matchPlan bytes p pc

def compactBytesMatch (bytes : List Nat) (gs : List Guard) (p : Plan) : Bool :=
  validElfHeader bytes &&
  decide (317 ≤ bytes.length ∧ bytes.length ≤ 512) &&
  match matchGuards bytes 178 gs 253 with
  | none => false
  | some bodyStart =>
    match matchCompactBody bytes p bodyStart with
    | none => false
    | some endPc => decide (endPc = bytes.length - 64)

private theorem cdrop_shift {bytes tail : List Nat} {pc k : Nat}
    (h : bytes.drop pc = tail) :
    bytes.drop (pc + k) = tail.drop k := by
  rw [← drop_add, h]

private theorem step_literal_rcx {bytes : List Nat} {n pc endPc : Nat} {s : CompactState}
    (h : matchLiteralRcx bytes n pc = some endPc) (hpc : s.pc = pc) :
    ∃ s', CompactSteps bytes s s' ∧ s'.pc = endPc ∧ s'.rax = s.rax ∧
      s'.rcx = some n ∧ s'.rdi = s.rdi ∧ s'.stack = s.stack := by
  cases hpc
  unfold matchLiteralRcx at h
  cases hp1 : dropPrefix [0xb9] (bytes.drop s.pc) with
  | some r =>
    rw [hp1] at h; dsimp only at h
    cases hr : read4 r with
    | none => rw [hr] at h; contradiction
    | some p =>
      cases p with
      | mk w tail =>
        rw [hr] at h; dsimp only at h
        by_cases hw : w < 4294967296 ∧ w = n
        · rw [if_pos hw] at h; cases h
          obtain ⟨a, b, c, d, hreq, hweq⟩ := eq_of_read4 hr
          have hd : bytes.drop s.pc = 0xb9 :: a :: b :: c :: d :: tail := by
            rw [eq_of_dropPrefix [0xb9] _ _ hp1, hreq]; rfl
          have hst : compactStep bytes s = some (cAdvance { s with rcx := some n } 5) := by
            unfold compactStep; rw [hd]; dsimp only
            rw [← hweq, if_pos hw.1, hw.2]
          exact ⟨_, .hop hst (.refl _), rfl, rfl, rfl, rfl, rfl⟩
        · rw [if_neg hw] at h; contradiction
  | none =>
    rw [hp1] at h; dsimp only at h
    cases hp2 : dropPrefix [0x48, 0xb9] (bytes.drop s.pc) with
    | none => rw [hp2] at h; contradiction
    | some r =>
      rw [hp2] at h; dsimp only at h
      cases hr : read8 r with
      | none => rw [hr] at h; contradiction
      | some p =>
        cases p with
        | mk w tail =>
          rw [hr] at h; dsimp only at h
          by_cases hw : w < modulus ∧ w = n
          · rw [if_pos hw] at h; cases h
            obtain ⟨a, b, c, d, e, f, g, h', hreq, hweq⟩ := eq_of_read8 hr
            have hd : bytes.drop s.pc = 0x48 :: 0xb9 :: a :: b :: c :: d :: e :: f :: g :: h' :: tail := by
              rw [eq_of_dropPrefix [0x48, 0xb9] _ _ hp2, hreq]; rfl
            have hst : compactStep bytes s = some (cAdvance { s with rcx := some n } 10) := by
              unfold compactStep; rw [hd]; unfold compactStepRexW; dsimp only
              rw [← hweq, if_pos hw.1, hw.2]
            exact ⟨_, .hop hst (.refl _), rfl, rfl, rfl, rfl, rfl⟩
          · rw [if_neg hw] at h; contradiction

private theorem step_literal_rax {bytes : List Nat} {n pc endPc : Nat} {s : CompactState}
    (h : matchLiteralRax bytes n pc = some endPc) (hpc : s.pc = pc) :
    ∃ s', CompactSteps bytes s s' ∧ s'.pc = endPc ∧ s'.rax = some n ∧
      s'.rdi = s.rdi ∧ s'.stack = s.stack := by
  cases hpc
  unfold matchLiteralRax at h
  cases hp0 : dropPrefix [0x31, 0xc0] (bytes.drop s.pc) with
  | some tail =>
    rw [hp0] at h; dsimp only at h
    by_cases hn : n = 0
    · rw [if_pos hn] at h; cases h; cases hn
      have hd : bytes.drop s.pc = 0x31 :: 0xc0 :: tail := eq_of_dropPrefix _ _ _ hp0
      have hst : compactStep bytes s = some (cAdvance { s with rax := some 0 } 2) := by
        unfold compactStep; rw [hd]
      exact ⟨_, .hop hst (.refl _), rfl, rfl, rfl, rfl⟩
    · rw [if_neg hn] at h; contradiction
  | none =>
    rw [hp0] at h; dsimp only at h
    cases hp1 : dropPrefix [0x6a] (bytes.drop s.pc) with
    | some rest1 =>
      rw [hp1] at h; dsimp only at h
      cases rest1 with
      | nil => contradiction
      | cons imm rest2 =>
        cases rest2 with
        | nil => contradiction
        | cons op2 tail =>
          dsimp only at h
          by_cases hi : op2 = 0x58 ∧ imm < 256 ∧ signExt8 imm = n
          · rw [if_pos hi] at h; cases h
            have hd0 : bytes.drop s.pc = 0x6a :: imm :: 0x58 :: tail := by
              rw [eq_of_dropPrefix _ _ _ hp1, hi.1]; rfl
            have hd2 : bytes.drop (s.pc + 2) = 0x58 :: tail := cdrop_shift hd0
            let s1 := cAdvance { s with stack := n :: s.stack } 2
            have h1 : compactStep bytes s = some s1 := by
              unfold compactStep; rw [hd0]; dsimp only; rw [if_pos hi.2.1, hi.2.2]
            have h2 : compactStep bytes s1 = some (cAdvance { s1 with rax := some n, stack := s.stack } 1) := by
              unfold compactStep; rw [show s1.pc = s.pc + 2 from rfl, hd2]; rfl
            exact ⟨_, .hop h1 (.hop h2 (.refl _)), rfl, rfl, rfl, rfl⟩
          · rw [if_neg hi] at h; contradiction
    | none =>
      rw [hp1] at h; dsimp only at h
      cases hp2 : dropPrefix [0xb8] (bytes.drop s.pc) with
      | some r =>
        rw [hp2] at h; dsimp only at h
        cases hr : read4 r with
        | none => rw [hr] at h; contradiction
        | some p =>
          cases p with
          | mk w tail =>
            rw [hr] at h; dsimp only at h
            by_cases hw : w < 4294967296 ∧ w = n
            · rw [if_pos hw] at h; cases h
              obtain ⟨a, b, c, d, hreq, hweq⟩ := eq_of_read4 hr
              have hd : bytes.drop s.pc = 0xb8 :: a :: b :: c :: d :: tail := by
                rw [eq_of_dropPrefix [0xb8] _ _ hp2, hreq]; rfl
              have hst : compactStep bytes s = some (cAdvance { s with rax := some n } 5) := by
                unfold compactStep; rw [hd]; dsimp only; rw [← hweq, if_pos hw.1, hw.2]
              exact ⟨_, .hop hst (.refl _), rfl, rfl, rfl, rfl⟩
            · rw [if_neg hw] at h; contradiction
      | none =>
        rw [hp2] at h; dsimp only at h
        cases hp3 : dropPrefix [0x48, 0xb8] (bytes.drop s.pc) with
        | none => rw [hp3] at h; contradiction
        | some r =>
          rw [hp3] at h; dsimp only at h
          cases hr : read8 r with
          | none => rw [hr] at h; contradiction
          | some p =>
            cases p with
            | mk w tail =>
              rw [hr] at h; dsimp only at h
              by_cases hw : w < modulus ∧ w = n
              · rw [if_pos hw] at h; cases h
                obtain ⟨a, b, c, d, e, f, g, h', hreq, hweq⟩ := eq_of_read8 hr
                have hd : bytes.drop s.pc = 0x48 :: 0xb8 :: a :: b :: c :: d :: e :: f :: g :: h' :: tail := by
                  rw [eq_of_dropPrefix [0x48, 0xb8] _ _ hp3, hreq]; rfl
                have hst : compactStep bytes s = some (cAdvance { s with rax := some n } 10) := by
                  unfold compactStep; rw [hd]; unfold compactStepRexW; dsimp only
                  rw [← hweq, if_pos hw.1, hw.2]
                exact ⟨_, .hop hst (.refl _), rfl, rfl, rfl, rfl⟩
              · rw [if_neg hw] at h; contradiction

private theorem step_reg_op {bytes : List Nat} {o : ArithOp} {ir : Bool} {pc endPc a b : Nat}
    {s : CompactState}
    (h : matchRegOp bytes o ir pc = some endPc)
    (hpc : s.pc = pc) (ha : s.rax = some a)
    (hb : if ir then s.rdi = some b else s.rcx = some b) :
    ∃ s', CompactSteps bytes s s' ∧ s'.pc = endPc ∧
      s'.rax = some (wordBinary o a b).1 ∧ s'.rdi = s.rdi ∧ s'.stack = s.stack := by
  cases hpc
  cases o <;> cases ir
  · unfold matchRegOp at h; dsimp only at h
    cases hp : dropPrefix [0x48, 0x01, 0xc8] (bytes.drop s.pc) with
    | none => rw [hp] at h; contradiction
    | some tail =>
      rw [hp] at h; cases h
      have hd : bytes.drop s.pc = 0x48 :: 0x01 :: 0xc8 :: tail := eq_of_dropPrefix _ _ _ hp
      have hst : compactStep bytes s = some (cAdvance { s with rax := some (wordBinary .add a b).1 } 3) := by
        unfold compactStep; rw [hd]; unfold compactStepRexW; dsimp only; rw [ha, hb]
      exact ⟨_, .hop hst (.refl _), rfl, rfl, rfl, rfl⟩
  · unfold matchRegOp at h; dsimp only at h
    cases hp : dropPrefix [0x48, 0x01, 0xf8] (bytes.drop s.pc) with
    | none => rw [hp] at h; contradiction
    | some tail =>
      rw [hp] at h; cases h
      have hd : bytes.drop s.pc = 0x48 :: 0x01 :: 0xf8 :: tail := eq_of_dropPrefix _ _ _ hp
      have hst : compactStep bytes s = some (cAdvance { s with rax := some (wordBinary .add a b).1 } 3) := by
        unfold compactStep; rw [hd]; unfold compactStepRexW; dsimp only; rw [ha, hb]
      exact ⟨_, .hop hst (.refl _), rfl, rfl, rfl, rfl⟩
  · unfold matchRegOp at h; dsimp only at h
    cases hp : dropPrefix [0x48, 0x29, 0xc8] (bytes.drop s.pc) with
    | none => rw [hp] at h; contradiction
    | some tail =>
      rw [hp] at h; cases h
      have hd : bytes.drop s.pc = 0x48 :: 0x29 :: 0xc8 :: tail := eq_of_dropPrefix _ _ _ hp
      have hst : compactStep bytes s = some (cAdvance { s with rax := some (wordBinary .sub a b).1 } 3) := by
        unfold compactStep; rw [hd]; unfold compactStepRexW; dsimp only; rw [ha, hb]
      exact ⟨_, .hop hst (.refl _), rfl, rfl, rfl, rfl⟩
  · unfold matchRegOp at h; dsimp only at h
    cases hp : dropPrefix [0x48, 0x29, 0xf8] (bytes.drop s.pc) with
    | none => rw [hp] at h; contradiction
    | some tail =>
      rw [hp] at h; cases h
      have hd : bytes.drop s.pc = 0x48 :: 0x29 :: 0xf8 :: tail := eq_of_dropPrefix _ _ _ hp
      have hst : compactStep bytes s = some (cAdvance { s with rax := some (wordBinary .sub a b).1 } 3) := by
        unfold compactStep; rw [hd]; unfold compactStepRexW; dsimp only; rw [ha, hb]
      exact ⟨_, .hop hst (.refl _), rfl, rfl, rfl, rfl⟩
  · unfold matchRegOp at h; dsimp only at h
    cases hp : dropPrefix [0x48, 0xf7, 0xe1] (bytes.drop s.pc) with
    | none => rw [hp] at h; contradiction
    | some tail =>
      rw [hp] at h; cases h
      have hd : bytes.drop s.pc = 0x48 :: 0xf7 :: 0xe1 :: tail := eq_of_dropPrefix _ _ _ hp
      have hst : compactStep bytes s = some (cAdvance { s with rax := some (wordBinary .mul a b).1 } 3) := by
        unfold compactStep; rw [hd]; unfold compactStepRexW; dsimp only; rw [ha, hb]
      exact ⟨_, .hop hst (.refl _), rfl, rfl, rfl, rfl⟩
  · unfold matchRegOp at h; dsimp only at h
    cases hp : dropPrefix [0x48, 0xf7, 0xe7] (bytes.drop s.pc) with
    | none => rw [hp] at h; contradiction
    | some tail =>
      rw [hp] at h; cases h
      have hd : bytes.drop s.pc = 0x48 :: 0xf7 :: 0xe7 :: tail := eq_of_dropPrefix _ _ _ hp
      have hst : compactStep bytes s = some (cAdvance { s with rax := some (wordBinary .mul a b).1 } 3) := by
        unfold compactStep; rw [hd]; unfold compactStepRexW; dsimp only; rw [ha, hb]
      exact ⟨_, .hop hst (.refl _), rfl, rfl, rfl, rfl⟩

private theorem step_immediate {bytes : List Nat} {o : ArithOp} {n pc endPc a : Nat}
    {s : CompactState}
    (h : matchImmediate bytes o n pc = some endPc) (hpc : s.pc = pc) (ha : s.rax = some a) :
    ∃ s', CompactSteps bytes s s' ∧ s'.pc = endPc ∧
      s'.rax = some (wordBinary o a n).1 ∧ s'.rdi = s.rdi ∧ s'.stack = s.stack := by
  cases hpc
  cases o
  · unfold matchImmediate at h; dsimp only at h
    cases hp8 : dropPrefix [0x48, 0x83, 0xc0] (bytes.drop s.pc) with
    | some r8 =>
      rw [hp8] at h
      cases r8 with
      | nil =>
        have hd0 := eq_of_dropPrefix _ _ _ hp8
        have h32 : dropPrefix [0x48, 0x05] (bytes.drop s.pc) = none := by rw [hd0]; rfl
        have hrcx : matchLiteralRcx bytes n s.pc = none := by
          unfold matchLiteralRcx; rw [hd0]; rfl
        dsimp only at h; rw [h32] at h; dsimp only at h; rw [hrcx] at h; contradiction
      | cons imm tail =>
        dsimp only at h
        by_cases hi : imm < 256 ∧ signExt8 imm = n
        · rw [if_pos hi] at h; cases h
          have hd : bytes.drop s.pc = 0x48 :: 0x83 :: 0xc0 :: imm :: tail := eq_of_dropPrefix _ _ _ hp8
          have hst : compactStep bytes s = some (cAdvance { s with rax := some (wordBinary .add a n).1 } 4) := by
            unfold compactStep; rw [hd]; unfold compactStepRexW; dsimp only; rw [if_pos hi.1, hi.2, ha]
          exact ⟨_, .hop hst (.refl _), rfl, rfl, rfl, rfl⟩
        · rw [if_neg hi] at h; contradiction
    | none =>
      rw [hp8] at h; dsimp only at h
      cases hp32 : dropPrefix [0x48, 0x05] (bytes.drop s.pc) with
      | some r =>
        rw [hp32] at h; dsimp only at h
        cases hr : read4 r with
        | none => rw [hr] at h; contradiction
        | some p =>
          cases p with
          | mk w tail =>
            rw [hr] at h; dsimp only at h
            by_cases hw : w < 4294967296 ∧ signExt32 w = n
            · rw [if_pos hw] at h; cases h
              obtain ⟨x0, x1, x2, x3, hreq, hweq⟩ := eq_of_read4 hr
              have hd : bytes.drop s.pc = 0x48 :: 0x05 :: x0 :: x1 :: x2 :: x3 :: tail := by
                rw [eq_of_dropPrefix _ _ _ hp32, hreq]; rfl
              have hst : compactStep bytes s = some (cAdvance { s with rax := some (wordBinary .add a n).1 } 6) := by
                unfold compactStep; rw [hd]; unfold compactStepRexW; dsimp only; rw [← hweq, if_pos hw.1, hw.2, ha]
              exact ⟨_, .hop hst (.refl _), rfl, rfl, rfl, rfl⟩
            · rw [if_neg hw] at h; contradiction
      | none =>
        rw [hp32] at h; dsimp only at h
        cases hrcx : matchLiteralRcx bytes n s.pc with
        | none => rw [hrcx] at h; contradiction
        | some mid =>
          rw [hrcx] at h; dsimp only at h
          obtain ⟨s1, hs1, hpc1, hrax1, hrcx1, hrdi1, hst1⟩ := step_literal_rcx hrcx rfl
          obtain ⟨s2, hs2, hpc2, hrax2, hrdi2, hst2⟩ := step_reg_op h hpc1 (hrax1.trans ha) hrcx1
          exact ⟨s2, CompactSteps.trans hs1 hs2, hpc2, hrax2, hrdi2.trans hrdi1, hst2.trans hst1⟩
  · unfold matchImmediate at h; dsimp only at h
    cases hp8 : dropPrefix [0x48, 0x83, 0xe8] (bytes.drop s.pc) with
    | some r8 =>
      rw [hp8] at h
      cases r8 with
      | nil =>
        have hd0 := eq_of_dropPrefix _ _ _ hp8
        have h32 : dropPrefix [0x48, 0x2d] (bytes.drop s.pc) = none := by rw [hd0]; rfl
        have hrcx : matchLiteralRcx bytes n s.pc = none := by
          unfold matchLiteralRcx; rw [hd0]; rfl
        dsimp only at h; rw [h32] at h; dsimp only at h; rw [hrcx] at h; contradiction
      | cons imm tail =>
        dsimp only at h
        by_cases hi : imm < 256 ∧ signExt8 imm = n
        · rw [if_pos hi] at h; cases h
          have hd : bytes.drop s.pc = 0x48 :: 0x83 :: 0xe8 :: imm :: tail := eq_of_dropPrefix _ _ _ hp8
          have hst : compactStep bytes s = some (cAdvance { s with rax := some (wordBinary .sub a n).1 } 4) := by
            unfold compactStep; rw [hd]; unfold compactStepRexW; dsimp only; rw [if_pos hi.1, hi.2, ha]
          exact ⟨_, .hop hst (.refl _), rfl, rfl, rfl, rfl⟩
        · rw [if_neg hi] at h; contradiction
    | none =>
      rw [hp8] at h; dsimp only at h
      cases hp32 : dropPrefix [0x48, 0x2d] (bytes.drop s.pc) with
      | some r =>
        rw [hp32] at h; dsimp only at h
        cases hr : read4 r with
        | none => rw [hr] at h; contradiction
        | some p =>
          cases p with
          | mk w tail =>
            rw [hr] at h; dsimp only at h
            by_cases hw : w < 4294967296 ∧ signExt32 w = n
            · rw [if_pos hw] at h; cases h
              obtain ⟨x0, x1, x2, x3, hreq, hweq⟩ := eq_of_read4 hr
              have hd : bytes.drop s.pc = 0x48 :: 0x2d :: x0 :: x1 :: x2 :: x3 :: tail := by
                rw [eq_of_dropPrefix _ _ _ hp32, hreq]; rfl
              have hst : compactStep bytes s = some (cAdvance { s with rax := some (wordBinary .sub a n).1 } 6) := by
                unfold compactStep; rw [hd]; unfold compactStepRexW; dsimp only; rw [← hweq, if_pos hw.1, hw.2, ha]
              exact ⟨_, .hop hst (.refl _), rfl, rfl, rfl, rfl⟩
            · rw [if_neg hw] at h; contradiction
      | none =>
        rw [hp32] at h; dsimp only at h
        cases hrcx : matchLiteralRcx bytes n s.pc with
        | none => rw [hrcx] at h; contradiction
        | some mid =>
          rw [hrcx] at h; dsimp only at h
          obtain ⟨s1, hs1, hpc1, hrax1, hrcx1, hrdi1, hst1⟩ := step_literal_rcx hrcx rfl
          obtain ⟨s2, hs2, hpc2, hrax2, hrdi2, hst2⟩ := step_reg_op h hpc1 (hrax1.trans ha) hrcx1
          exact ⟨s2, CompactSteps.trans hs1 hs2, hpc2, hrax2, hrdi2.trans hrdi1, hst2.trans hst1⟩
  · unfold matchImmediate at h; dsimp only at h
    cases hp8 : dropPrefix [0x48, 0x6b, 0xc0] (bytes.drop s.pc) with
    | some r8 =>
      rw [hp8] at h
      cases r8 with
      | nil =>
        have hd0 := eq_of_dropPrefix _ _ _ hp8
        have h32 : dropPrefix [0x48, 0x69, 0xc0] (bytes.drop s.pc) = none := by rw [hd0]; rfl
        have hrcx : matchLiteralRcx bytes n s.pc = none := by
          unfold matchLiteralRcx; rw [hd0]; rfl
        dsimp only at h; rw [h32] at h; dsimp only at h; rw [hrcx] at h; contradiction
      | cons imm tail =>
        dsimp only at h
        by_cases hi : imm < 256 ∧ signExt8 imm = n
        · rw [if_pos hi] at h; cases h
          have hd : bytes.drop s.pc = 0x48 :: 0x6b :: 0xc0 :: imm :: tail := eq_of_dropPrefix _ _ _ hp8
          have hst : compactStep bytes s = some (cAdvance { s with rax := some (wordBinary .mul a n).1 } 4) := by
            unfold compactStep; rw [hd]; unfold compactStepRexW; dsimp only; rw [if_pos hi.1, hi.2, ha]
          exact ⟨_, .hop hst (.refl _), rfl, rfl, rfl, rfl⟩
        · rw [if_neg hi] at h; contradiction
    | none =>
      rw [hp8] at h; dsimp only at h
      cases hp32 : dropPrefix [0x48, 0x69, 0xc0] (bytes.drop s.pc) with
      | some r =>
        rw [hp32] at h; dsimp only at h
        cases hr : read4 r with
        | none => rw [hr] at h; contradiction
        | some p =>
          cases p with
          | mk w tail =>
            rw [hr] at h; dsimp only at h
            by_cases hw : w < 4294967296 ∧ signExt32 w = n
            · rw [if_pos hw] at h; cases h
              obtain ⟨x0, x1, x2, x3, hreq, hweq⟩ := eq_of_read4 hr
              have hd : bytes.drop s.pc = 0x48 :: 0x69 :: 0xc0 :: x0 :: x1 :: x2 :: x3 :: tail := by
                rw [eq_of_dropPrefix _ _ _ hp32, hreq]; rfl
              have hst : compactStep bytes s = some (cAdvance { s with rax := some (wordBinary .mul a n).1 } 7) := by
                unfold compactStep; rw [hd]; unfold compactStepRexW; dsimp only; rw [← hweq, if_pos hw.1, hw.2, ha]
              exact ⟨_, .hop hst (.refl _), rfl, rfl, rfl, rfl⟩
            · rw [if_neg hw] at h; contradiction
      | none =>
        rw [hp32] at h; dsimp only at h
        cases hrcx : matchLiteralRcx bytes n s.pc with
        | none => rw [hrcx] at h; contradiction
        | some mid =>
          rw [hrcx] at h; dsimp only at h
          obtain ⟨s1, hs1, hpc1, hrax1, hrcx1, hrdi1, hst1⟩ := step_literal_rcx hrcx rfl
          obtain ⟨s2, hs2, hpc2, hrax2, hrdi2, hst2⟩ := step_reg_op h hpc1 (hrax1.trans ha) hrcx1
          exact ⟨s2, CompactSteps.trans hs1 hs2, hpc2, hrax2, hrdi2.trans hrdi1, hst2.trans hst1⟩

/-- Lowering correspondence theorem for the compact register/immediate/spill
    selector: every `Plan` matched against decoded x86-64 bytes executes via
    `CompactSteps` to `rax = some (evaluate p x).1` with preserved `rdi` and
    balanced temporary spill stack. -/
theorem compact_plan_corresponds (bytes : List Nat) (p : Plan) :
    ∀ (pc endPc x : Nat) (s : CompactState),
      matchPlan bytes p pc = some endPc →
      s.pc = pc →
      (hasInput p = true → s.rdi = some x) →
      ∃ s', CompactSteps bytes s s' ∧ s'.pc = endPc ∧
        s'.rax = some (evaluate p x).1 ∧ s'.rdi = s.rdi ∧ s'.stack = s.stack := by
  induction p with
  | input =>
    intro pc endPc x s hlow hpc hdi
    cases hpc
    unfold matchPlan at hlow
    cases hp : dropPrefix [0x48, 0x89, 0xf8] (bytes.drop s.pc) with
    | none => rw [hp] at hlow; contradiction
    | some tail =>
      rw [hp] at hlow; cases hlow
      have hd : bytes.drop s.pc = 0x48 :: 0x89 :: 0xf8 :: tail := eq_of_dropPrefix _ _ _ hp
      have hst : compactStep bytes s = some (cAdvance { s with rax := some x } 3) := by
        unfold compactStep; rw [hd]; unfold compactStepRexW; dsimp only; rw [hdi rfl]
      exact ⟨_, .hop hst (.refl _), rfl, rfl, rfl, rfl⟩
  | literal n =>
    intro pc endPc x s hlow hpc _
    exact step_literal_rax hlow hpc
  | immediate o a n iha =>
    intro pc endPc x s hlow hpc hdi
    unfold matchPlan at hlow
    cases ha : matchPlan bytes a pc with
    | none => rw [ha] at hlow; contradiction
    | some mid =>
      rw [ha] at hlow; dsimp only at hlow
      obtain ⟨s1, hs1, hpc1, hrax1, hrdi1, hst1⟩ := iha pc mid x s ha hpc hdi
      obtain ⟨s2, hs2, hpc2, hrax2, hrdi2, hst2⟩ := step_immediate hlow hpc1 hrax1
      exact ⟨s2, CompactSteps.trans hs1 hs2, hpc2, hrax2, hrdi2.trans hrdi1, hst2.trans hst1⟩
  | inputRight o a iha =>
    intro pc endPc x s hlow hpc hdi
    unfold matchPlan at hlow
    cases ha : matchPlan bytes a pc with
    | none => rw [ha] at hlow; contradiction
    | some mid =>
      rw [ha] at hlow; dsimp only at hlow
      have hsdi : s.rdi = some x := hdi rfl
      obtain ⟨s1, hs1, hpc1, hrax1, hrdi1, hst1⟩ := iha pc mid x s ha hpc (fun _ => hsdi)
      obtain ⟨s2, hs2, hpc2, hrax2, hrdi2, hst2⟩ := step_reg_op hlow hpc1 hrax1 (hrdi1.trans hsdi)
      exact ⟨s2, CompactSteps.trans hs1 hs2, hpc2, hrax2, hrdi2.trans hrdi1, hst2.trans hst1⟩
  | binary o a b iha ihb =>
    intro pc endPc x s hlow hpc hdi
    unfold matchPlan at hlow
    cases ha : matchPlan bytes a pc with
    | none => rw [ha] at hlow; contradiction
    | some p1 =>
      rw [ha] at hlow; dsimp only at hlow
      cases hpush : dropPrefix [0x50] (bytes.drop p1) with
      | none => rw [hpush] at hlow; contradiction
      | some tpush =>
        rw [hpush] at hlow; dsimp only at hlow
        cases hb : matchPlan bytes b (p1 + 1) with
        | none => rw [hb] at hlow; contradiction
        | some p2 =>
          rw [hb] at hlow; dsimp only at hlow
          cases hpop : dropPrefix [0x48, 0x89, 0xc1, 0x58] (bytes.drop p2) with
          | none => rw [hpop] at hlow; contradiction
          | some tpop =>
            rw [hpop] at hlow; dsimp only at hlow
            have hdia : hasInput a = true → s.rdi = some x := fun h => by
              apply hdi; change (hasInput a || hasInput b) = true; rw [h]; rfl
            have hdib : hasInput b = true → s.rdi = some x := fun h => by
              apply hdi; change (hasInput a || hasInput b) = true; rw [h]; cases hasInput a <;> rfl
            obtain ⟨s1, hs1, hpc1, hrax1, hrdi1, hst1⟩ := iha pc p1 x s ha hpc hdia
            have hdpush : bytes.drop s1.pc = 0x50 :: tpush := by
              rw [hpc1]; exact eq_of_dropPrefix _ _ _ hpush
            let s2 := cAdvance { s1 with stack := (evaluate a x).1 :: s1.stack } 1
            have hstepPush : compactStep bytes s1 = some s2 := by
              unfold compactStep; rw [hdpush]; dsimp only [s2]; rw [hrax1]
            obtain ⟨s3, hs3, hpc3, hrax3, hrdi3, hst3⟩ :=
              ihb (p1 + 1) p2 x s2 hb (by change s1.pc + 1 = p1 + 1; rw [hpc1])
                (fun h => hrdi1.trans (hdib h))
            have hdpop0 : bytes.drop s3.pc = 0x48 :: 0x89 :: 0xc1 :: 0x58 :: tpop := by
              rw [hpc3]; exact eq_of_dropPrefix _ _ _ hpop
            have hdpop3 : bytes.drop (s3.pc + 3) = 0x58 :: tpop := cdrop_shift hdpop0
            let s4 := cAdvance { s3 with rcx := some (evaluate b x).1 } 3
            have hstepMov : compactStep bytes s3 = some s4 := by
              unfold compactStep; rw [hdpop0]; unfold compactStepRexW; dsimp only [s4]; rw [hrax3]
            have hs4st : s4.stack = (evaluate a x).1 :: s.stack := by
              change s3.stack = _; rw [hst3]; change (evaluate a x).1 :: s1.stack = _; rw [hst1]
            let s5 := cAdvance { s4 with rax := some (evaluate a x).1, stack := s.stack } 1
            have hstepPop : compactStep bytes s4 = some s5 := by
              unfold compactStep; rw [show s4.pc = s3.pc + 3 from rfl, hdpop3, hs4st]; rfl
            obtain ⟨s6, hs6, hpc6, hrax6, hrdi6, hst6⟩ :=
              step_reg_op (s := s5) hlow (by change s3.pc + 3 + 1 = p2 + 4; rw [hpc3]) rfl rfl
            exact ⟨s6, CompactSteps.trans hs1 (.hop hstepPush (CompactSteps.trans hs3
              (.hop hstepMov (.hop hstepPop hs6)))), hpc6, hrax6,
              hrdi6.trans (hrdi3.trans hrdi1), hst6⟩

private theorem step_cmp_guard {bytes : List Nat} {n pc mid x : Nat} {s : CompactState}
    (h : matchCmp bytes n pc = some mid) (hpc : s.pc = pc) (hrax : s.rax = some x) :
    ∃ s', CompactSteps bytes s s' ∧ s'.pc = mid ∧ s'.rax = some x ∧
      s'.cf = some (decide (x < n)) ∧ s'.zf = some (decide (x = n)) ∧ s'.stack = s.stack := by
  cases hpc
  unfold matchCmp at h
  cases hp8 : dropPrefix [0x48, 0x83, 0xf8] (bytes.drop s.pc) with
  | some r8 =>
    rw [hp8] at h
    cases r8 with
    | nil =>
      have hd0 := eq_of_dropPrefix _ _ _ hp8
      have h32 : dropPrefix [0x48, 0x3d] (bytes.drop s.pc) = none := by rw [hd0]; rfl
      have hrcx : matchLiteralRcx bytes n s.pc = none := by unfold matchLiteralRcx; rw [hd0]; rfl
      dsimp only at h; rw [h32] at h; dsimp only at h; rw [hrcx] at h; contradiction
    | cons imm tail =>
      dsimp only at h
      by_cases hi : imm < 256 ∧ signExt8 imm = n
      · rw [if_pos hi] at h; cases h
        have hd : bytes.drop s.pc = 0x48 :: 0x83 :: 0xf8 :: imm :: tail := eq_of_dropPrefix _ _ _ hp8
        have hst : compactStep bytes s = some (cAdvance { s with cf := some (decide (x < n)), zf := some (decide (x = n)) } 4) := by
          unfold compactStep; rw [hd]; unfold compactStepRexW; dsimp only; rw [if_pos hi.1, hi.2, hrax]
        exact ⟨_, .hop hst (.refl _), rfl, hrax, rfl, rfl, rfl⟩
      · rw [if_neg hi] at h; contradiction
  | none =>
    rw [hp8] at h; dsimp only at h
    cases hp32 : dropPrefix [0x48, 0x3d] (bytes.drop s.pc) with
    | some r =>
      rw [hp32] at h; dsimp only at h
      cases hr : read4 r with
      | none => rw [hr] at h; contradiction
      | some p =>
        cases p with
        | mk w tail =>
          rw [hr] at h; dsimp only at h
          by_cases hw : w < 4294967296 ∧ signExt32 w = n
          · rw [if_pos hw] at h; cases h
            obtain ⟨a, b, c, d, hreq, hweq⟩ := eq_of_read4 hr
            have hd : bytes.drop s.pc = 0x48 :: 0x3d :: a :: b :: c :: d :: tail := by
              rw [eq_of_dropPrefix _ _ _ hp32, hreq]; rfl
            have hst : compactStep bytes s = some (cAdvance { s with cf := some (decide (x < n)), zf := some (decide (x = n)) } 6) := by
              unfold compactStep; rw [hd]; unfold compactStepRexW; dsimp only; rw [← hweq, if_pos hw.1, hw.2, hrax]
            exact ⟨_, .hop hst (.refl _), rfl, hrax, rfl, rfl, rfl⟩
          · rw [if_neg hw] at h; contradiction
    | none =>
      rw [hp32] at h; dsimp only at h
      cases hrcx : matchLiteralRcx bytes n s.pc with
      | none => rw [hrcx] at h; contradiction
      | some m1 =>
        rw [hrcx] at h; dsimp only at h
        cases hcmp : dropPrefix [0x48, 0x39, 0xc8] (bytes.drop m1) with
        | none => rw [hcmp] at h; contradiction
        | some tail =>
          rw [hcmp] at h; cases h
          obtain ⟨s1, hs1, hpc1, hrax1, hrcx1, _, hst1⟩ := step_literal_rcx hrcx rfl
          have hd : bytes.drop s1.pc = 0x48 :: 0x39 :: 0xc8 :: tail := by
            rw [hpc1]; exact eq_of_dropPrefix _ _ _ hcmp
          have hst : compactStep bytes s1 = some (cAdvance { s1 with cf := some (decide (x < n)), zf := some (decide (x = n)) } 3) := by
            unfold compactStep; rw [hd]; unfold compactStepRexW; dsimp only; rw [hrax1.trans hrax, hrcx1]
          exact ⟨_, CompactSteps.trans hs1 (.hop hst (.refl _)), by change s1.pc + 3 = m1 + 3; rw [hpc1], hrax1.trans hrax, rfl, rfl, hst1⟩

private theorem step_jcc_guard {bytes : List Nat} {op : GuardOp} {failPc pc endPc : Nat}
    {cf zf taken : Bool} {s : CompactState}
    (h : matchJcc bytes (failCC op) failPc pc = some endPc)
    (hpc : s.pc = pc) (hcf : s.cf = some cf) (hzf : s.zf = some zf)
    (htaken : jccTaken (failCC op) cf zf = some taken) :
    compactStep bytes s = some (if taken then { s with pc := failPc } else { s with pc := endPc }) := by
  cases s with
  | mk pc0 rax0 rcx0 rdi0 cf0 zf0 st0 =>
    dsimp only at hpc hcf hzf
    cases hpc; cases hcf; cases hzf
    have hbounds : 0x80 ≤ 0x80 + failCC op ∧ (0x80 + failCC op) - 0x80 = failCC op := by
      cases op <;> decide
    unfold matchJcc at h
    cases hp1 : dropPrefix [0x70 + failCC op] (bytes.drop pc) with
    | some r1 =>
      rw [hp1] at h
      cases r1 with
      | nil =>
        have hd0 := eq_of_dropPrefix _ _ _ hp1
        have h0f : dropPrefix [0x0f, 0x80 + failCC op] (bytes.drop pc) = none := by
          rw [hd0]; cases op <;> rfl
        dsimp only at h; rw [h0f] at h; contradiction
      | cons d tail =>
        dsimp only at h
        by_cases hrel : rel8 pc d = some failPc
        · rw [if_pos hrel] at h; cases h
          have hd : bytes.drop pc = (0x70 + failCC op) :: d :: tail := eq_of_dropPrefix _ _ _ hp1
          cases op with
          | eq =>
            unfold compactStep; rw [hd]; dsimp only [failCC] at htaken ⊢
            rw [if_pos (show 0x70 ≤ 0x75 ∧ 0x75 ≤ 0x77 from by decide), htaken, hrel]; cases taken <;> rfl
          | lt =>
            unfold compactStep; rw [hd]; dsimp only [failCC] at htaken ⊢
            rw [if_pos (show 0x70 ≤ 0x73 ∧ 0x73 ≤ 0x77 from by decide), htaken, hrel]; cases taken <;> rfl
          | le =>
            unfold compactStep; rw [hd]; dsimp only [failCC] at htaken ⊢
            rw [if_pos (show 0x70 ≤ 0x77 ∧ 0x77 ≤ 0x77 from by decide), htaken, hrel]; cases taken <;> rfl
          | gt =>
            unfold compactStep; rw [hd]; dsimp only [failCC] at htaken ⊢
            rw [if_pos (show 0x70 ≤ 0x76 ∧ 0x76 ≤ 0x77 from by decide), htaken, hrel]; cases taken <;> rfl
          | ge =>
            unfold compactStep; rw [hd]; dsimp only [failCC] at htaken ⊢
            rw [if_pos (show 0x70 ≤ 0x72 ∧ 0x72 ≤ 0x77 from by decide), htaken, hrel]; cases taken <;> rfl
        · rw [if_neg hrel] at h; contradiction
    | none =>
      rw [hp1] at h; dsimp only at h
      cases hp2 : dropPrefix [0x0f, 0x80 + failCC op] (bytes.drop pc) with
      | none => rw [hp2] at h; contradiction
      | some r2 =>
        rw [hp2] at h; dsimp only at h
        cases hr : read4 r2 with
        | none => rw [hr] at h; contradiction
        | some p =>
          cases p with
          | mk w tail =>
            rw [hr] at h; dsimp only at h
            by_cases hrel : rel32 pc w = some failPc
            · rw [if_pos hrel] at h; cases h
              obtain ⟨a, b, c, d, hreq, hweq⟩ := eq_of_read4 hr
              have hd : bytes.drop pc = 0x0f :: (0x80 + failCC op) :: a :: b :: c :: d :: tail := by
                rw [eq_of_dropPrefix _ _ _ hp2, hreq]; rfl
              unfold compactStep; rw [hd]; dsimp only
              rw [if_pos hbounds.1]
              rw [hbounds.2, htaken, ← hweq, hrel]; dsimp only
              cases taken <;> rfl
            · rw [if_neg hrel] at h; contradiction

/-- Both-branch guard correspondence theorem: for every compact admission guard
    matched against decoded x86-64 bytes, the passing branch falls through to
    `endPc` preserving `rax`/`stack`, while the failing branch jumps directly
    to `failPc` (offset 178, the decoded `exit(2)` stub). -/
theorem compact_guard_both_paths (bytes : List Nat) (failPc pc endPc : Nat)
    (g : Guard) (h : matchGuard bytes failPc g pc = some endPc) :
    (∀ x s, s.pc = pc → s.rax = some x → guardHolds g x = true →
      ∃ s', CompactSteps bytes s s' ∧ s'.pc = endPc ∧ s'.rax = some x ∧ s'.stack = s.stack) ∧
    (∀ x s, s.pc = pc → s.rax = some x → guardHolds g x = false →
      ∃ s', CompactSteps bytes s s' ∧ s'.pc = failPc ∧ s'.stack = s.stack) := by
  unfold matchGuard at h
  cases hcmp : matchCmp bytes g.bound pc with
  | none => rw [hcmp] at h; contradiction
  | some mid =>
    rw [hcmp] at h; dsimp only at h
    constructor
    · intro x s hpc hrax htrue
      obtain ⟨s1, hs1, hpc1, hrax1, hcf1, hzf1, hst1⟩ := step_cmp_guard hcmp hpc hrax
      have ht : jccTaken (failCC g.op) (decide (x < g.bound)) (decide (x = g.bound)) = some false := by
        rw [failCC_agrees, htrue]; rfl
      have hj := step_jcc_guard h hpc1 hcf1 hzf1 ht
      exact ⟨_, CompactSteps.trans hs1 (.hop hj (.refl _)), rfl, hrax1, hst1⟩
    · intro x s hpc hrax hfalse
      obtain ⟨s1, hs1, hpc1, _, hcf1, hzf1, hst1⟩ := step_cmp_guard hcmp hpc hrax
      have ht : jccTaken (failCC g.op) (decide (x < g.bound)) (decide (x = g.bound)) = some true := by
        rw [failCC_agrees, hfalse]; rfl
      have hj := step_jcc_guard h hpc1 hcf1 hzf1 ht
      exact ⟨_, CompactSteps.trans hs1 (.hop hj (.refl _)), rfl, hst1⟩

theorem compact_guards_both_paths (bytes : List Nat) (failPc : Nat) (gs : List Guard) :
    ∀ (pc endPc : Nat), matchGuards bytes failPc gs pc = some endPc →
    (∀ x s, s.pc = pc → s.rax = some x → allGuardsHold gs x = true →
      ∃ s', CompactSteps bytes s s' ∧ s'.pc = endPc ∧ s'.rax = some x ∧ s'.stack = s.stack) ∧
    (∀ x s, s.pc = pc → s.rax = some x → allGuardsHold gs x = false →
      ∃ s', CompactSteps bytes s s' ∧ s'.pc = failPc ∧ s'.stack = s.stack) := by
  induction gs with
  | nil =>
    intro pc endPc h
    cases h
    exact ⟨fun x s hpc hrax _ => ⟨s, .refl s, hpc, hrax, rfl⟩,
           fun _ _ _ _ hfalse => by contradiction⟩
  | cons g gs ih =>
    intro pc endPc h
    unfold matchGuards at h
    cases hg : matchGuard bytes failPc g pc with
    | none => rw [hg] at h; contradiction
    | some mid =>
      rw [hg] at h; dsimp only at h
      have h1 := compact_guard_both_paths bytes failPc pc mid g hg
      have h2 := ih mid endPc h
      constructor
      · intro x s hpc hrax hall
        cases hgh : guardHolds g x with
        | false =>
          change (guardHolds g x && allGuardsHold gs x) = true at hall
          rw [hgh] at hall; contradiction
        | true =>
          change (guardHolds g x && allGuardsHold gs x) = true at hall
          rw [hgh] at hall
          obtain ⟨s1, hs1, hpc1, hrax1, hst1⟩ := h1.1 x s hpc hrax hgh
          obtain ⟨s2, hs2, hpc2, hrax2, hst2⟩ := h2.1 x s1 hpc1 hrax1 hall
          exact ⟨s2, CompactSteps.trans hs1 hs2, hpc2, hrax2, hst2.trans hst1⟩
      · intro x s hpc hrax hall
        cases hgh : guardHolds g x with
        | false => exact h1.2 x s hpc hrax hgh
        | true =>
          change (guardHolds g x && allGuardsHold gs x) = false at hall
          rw [hgh] at hall
          obtain ⟨s1, hs1, hpc1, hrax1, hst1⟩ := h1.1 x s hpc hrax hgh
          obtain ⟨s2, hs2, hpc2, hst2⟩ := h2.2 x s1 hpc1 hrax1 hall
          exact ⟨s2, CompactSteps.trans hs1 hs2, hpc2, hst2.trans hst1⟩

/-- Full compact-program lowering correspondence theorem: for every compact ELF
    satisfying `compactBytesMatch`, (1) every input passing the runtime guards
    executes from parser exit (253) to printer entry (`bytes.length - 64`) with
    `rax = some (evaluate p x).1` and preserved stack, and (2) every input
    violating any runtime guard jumps directly to the decoded `exit(2)` stub
    at offset 178 with preserved stack. -/
theorem compact_program_corresponds (bytes : List Nat) (gs : List Guard) (p : Plan)
    (hmatch : compactBytesMatch bytes gs p = true) :
    validElfHeader bytes = true ∧
    (∀ x st, allGuardsHold gs x = true →
      ∃ s', CompactSteps bytes { pc := 253, rax := some x, stack := st } s' ∧
        s'.pc = bytes.length - 64 ∧ s'.rax = some (evaluate p x).1 ∧ s'.stack = st) ∧
    (∀ x st, allGuardsHold gs x = false →
      ∃ s', CompactSteps bytes { pc := 253, rax := some x, stack := st } s' ∧
        s'.pc = 178 ∧ s'.stack = st) := by
  unfold compactBytesMatch at hmatch
  cases hv : validElfHeader bytes with
  | false => rw [hv] at hmatch; contradiction
  | true =>
    rw [hv] at hmatch
    cases hlen : decide (317 ≤ bytes.length ∧ bytes.length ≤ 512) with
    | false => rw [hlen] at hmatch; contradiction
    | true =>
      rw [hlen] at hmatch
      change (match matchGuards bytes 178 gs 253 with
        | none => false
        | some bodyStart =>
          match matchCompactBody bytes p bodyStart with
          | none => false
          | some endPc => decide (endPc = bytes.length - 64)) = true at hmatch
      cases hgs : matchGuards bytes 178 gs 253 with
      | none => rw [hgs] at hmatch; contradiction
      | some bodyStart =>
        rw [hgs] at hmatch; dsimp only at hmatch
        have hbody : matchCompactBody bytes p bodyStart = some (bytes.length - 64) := by
          cases hb : matchCompactBody bytes p bodyStart with
          | none => rw [hb] at hmatch; contradiction
          | some k =>
            rw [hb] at hmatch; dsimp only at hmatch
            have hk : k = bytes.length - 64 := of_decide_eq_true hmatch
            rw [hk]
        have hg := compact_guards_both_paths bytes 178 gs 253 bodyStart hgs
        refine ⟨rfl, ?_, fun x st hf => hg.2 x { pc := 253, rax := some x, stack := st } rfl rfl hf⟩
        intro x st ht
        obtain ⟨s1, hs1, hpc1, hrax1, hst1⟩ := hg.1 x { pc := 253, rax := some x, stack := st } rfl rfl ht
        cases p with
        | input =>
          unfold matchCompactBody at hbody; cases hbody
          exact ⟨s1, hs1, hpc1, hrax1, hst1⟩
        | literal n =>
          change matchPlan bytes (.literal n) bodyStart = some (bytes.length - 64) at hbody
          obtain ⟨s2, hs2, hpc2, hrax2, _, hst2⟩ := compact_plan_corresponds bytes (.literal n) bodyStart (bytes.length - 64) x s1 hbody hpc1 (fun hc => by contradiction)
          exact ⟨s2, CompactSteps.trans hs1 hs2, hpc2, hrax2, hst2.trans hst1⟩
        | immediate o a n =>
          unfold matchCompactBody at hbody; dsimp only at hbody
          cases hi : hasInput (.immediate o a n) with
          | false =>
            rw [hi] at hbody; dsimp only at hbody
            obtain ⟨s2, hs2, hpc2, hrax2, _, hst2⟩ := compact_plan_corresponds bytes (.immediate o a n) bodyStart (bytes.length - 64) x s1 hbody hpc1 (fun hc => by rw [hi] at hc; contradiction)
            exact ⟨s2, CompactSteps.trans hs1 hs2, hpc2, hrax2, hst2.trans hst1⟩
          | true =>
            rw [hi] at hbody; dsimp only at hbody
            cases hmov : dropPrefix [0x48, 0x89, 0xc7] (bytes.drop bodyStart) with
            | none => rw [hmov] at hbody; contradiction
            | some tmov =>
              rw [hmov] at hbody; dsimp only at hbody
              have hd : bytes.drop s1.pc = 0x48 :: 0x89 :: 0xc7 :: tmov := by
                rw [hpc1]; exact eq_of_dropPrefix _ _ _ hmov
              let s2 := cAdvance { s1 with rdi := some x } 3
              have hstepMov : compactStep bytes s1 = some s2 := by
                unfold compactStep; rw [hd]; unfold compactStepRexW; dsimp only [s2]; rw [hrax1]
              obtain ⟨s3, hs3, hpc3, hrax3, _, hst3⟩ := compact_plan_corresponds bytes (.immediate o a n) (bodyStart + 3) (bytes.length - 64) x s2 hbody (by change s1.pc + 3 = bodyStart + 3; rw [hpc1]) (fun _ => rfl)
              exact ⟨s3, CompactSteps.trans hs1 (.hop hstepMov hs3), hpc3, hrax3, hst3.trans hst1⟩
        | inputRight o a =>
          change (match dropPrefix [0x48, 0x89, 0xc7] (bytes.drop bodyStart) with
            | none => none
            | some _ => matchPlan bytes (.inputRight o a) (bodyStart + 3)) = some (bytes.length - 64) at hbody
          cases hmov : dropPrefix [0x48, 0x89, 0xc7] (bytes.drop bodyStart) with
          | none => rw [hmov] at hbody; contradiction
          | some tmov =>
            rw [hmov] at hbody; dsimp only at hbody
            have hd : bytes.drop s1.pc = 0x48 :: 0x89 :: 0xc7 :: tmov := by
              rw [hpc1]; exact eq_of_dropPrefix _ _ _ hmov
            let s2 := cAdvance { s1 with rdi := some x } 3
            have hstepMov : compactStep bytes s1 = some s2 := by
              unfold compactStep; rw [hd]; unfold compactStepRexW; dsimp only [s2]; rw [hrax1]
            obtain ⟨s3, hs3, hpc3, hrax3, _, hst3⟩ := compact_plan_corresponds bytes (.inputRight o a) (bodyStart + 3) (bytes.length - 64) x s2 hbody (by change s1.pc + 3 = bodyStart + 3; rw [hpc1]) (fun _ => rfl)
            exact ⟨s3, CompactSteps.trans hs1 (.hop hstepMov hs3), hpc3, hrax3, hst3.trans hst1⟩
        | binary o a b =>
          unfold matchCompactBody at hbody; dsimp only at hbody
          cases hi : hasInput (.binary o a b) with
          | false =>
            rw [hi] at hbody; dsimp only at hbody
            obtain ⟨s2, hs2, hpc2, hrax2, _, hst2⟩ := compact_plan_corresponds bytes (.binary o a b) bodyStart (bytes.length - 64) x s1 hbody hpc1 (fun hc => by rw [hi] at hc; contradiction)
            exact ⟨s2, CompactSteps.trans hs1 hs2, hpc2, hrax2, hst2.trans hst1⟩
          | true =>
            rw [hi] at hbody; dsimp only at hbody
            cases hmov : dropPrefix [0x48, 0x89, 0xc7] (bytes.drop bodyStart) with
            | none => rw [hmov] at hbody; contradiction
            | some tmov =>
              rw [hmov] at hbody; dsimp only at hbody
              have hd : bytes.drop s1.pc = 0x48 :: 0x89 :: 0xc7 :: tmov := by
                rw [hpc1]; exact eq_of_dropPrefix _ _ _ hmov
              let s2 := cAdvance { s1 with rdi := some x } 3
              have hstepMov : compactStep bytes s1 = some s2 := by
                unfold compactStep; rw [hd]; unfold compactStepRexW; dsimp only [s2]; rw [hrax1]
              obtain ⟨s3, hs3, hpc3, hrax3, _, hst3⟩ := compact_plan_corresponds bytes (.binary o a b) (bodyStart + 3) (bytes.length - 64) x s2 hbody (by change s1.pc + 3 = bodyStart + 3; rw [hpc1]) (fun _ => rfl)
              exact ⟨s3, CompactSteps.trans hs1 (.hop hstepMov hs3), hpc3, hrax3, hst3.trans hst1⟩

#print axioms failCC_agrees
#print axioms CompactSteps.trans
#print axioms compact_plan_corresponds
#print axioms compact_guard_both_paths
#print axioms compact_guards_both_paths
#print axioms compact_program_corresponds
end NiyamInputCompact
