-- M8.3: restricted descending while and nested inner countdown.
-- Byte patterns describe only the loop core, not ELF/admission/I/O.
namespace NiyamWhileLoop
def wordLimit : Nat := 18446744073709551616

def step (k x : Nat) : Nat := if x < k then 0 else x-k
def checkedStep (k x : Nat) : Option Nat :=
  if x < wordLimit then
    if x < k then some 0 else if k ≤ x then some (x-k) else none
  else none

theorem step_le (k x : Nat) : step k x ≤ x := by
  unfold step
  split
  · exact Nat.zero_le _
  · exact Nat.sub_le _ _

theorem step_decreases (k x : Nat) (hk : 0 < k) (hx : 0 < x) :
    step k x < x := by
  unfold step
  split
  · exact hx
  · exact Nat.sub_lt hx hk

theorem checked_step (k x : Nat) (hx : x < wordLimit) :
    checkedStep k x = some (step k x) := by
  unfold checkedStep step
  rw [if_pos hx]
  split
  · rfl
  · rename_i h
    rw [if_pos (Nat.le_of_not_gt h)]

def inner (k : Nat) : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => inner k n (step k x)

def checkedInner (k : Nat) : Nat → Nat → Option Nat
  | 0, x => some x
  | n+1, x => do
      let y ← checkedStep k x
      checkedInner k n y

theorem inner_le (k n x : Nat) : inner k n x ≤ x := by
  induction n generalizing x with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.le_trans (ih (step k x)) (step_le k x)

theorem inner_decreases (k n x : Nat) (hk : 0 < k) (hx : 0 < x) :
    inner k (n+1) x < x :=
  Nat.lt_of_le_of_lt (inner_le k n (step k x)) (step_decreases k x hk hx)

theorem inner_checked (k n x : Nat) (hx : x < wordLimit) :
    checkedInner k n x = some (inner k n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change (do let y ← checkedStep k x; checkedInner k n y) = _
    rw [checked_step k x hx]
    exact ih (step k x) (Nat.lt_of_le_of_lt (step_le k x) hx)

-- Each positive outer transition consumes at least one natural unit.
-- Fuel is a proof device; the native outer loop uses the actual guard.
def run (k batch : Nat) : Nat → Nat → Option (Nat × Nat)
  | 0, x => if x = 0 then some (0,0) else none
  | fuel+1, x => if x = 0 then some (0,0) else do
      let y ← checkedInner k batch x
      let (z,c) ← run k batch fuel y
      some (z,c+1)

theorem terminates (k b fuel x : Nat) (hk : 0 < k)
    (hx : x < wordLimit) (hf : x ≤ fuel) :
    ∃ count, run k (b+1) fuel x = some (0,count) ∧ count ≤ x := by
  induction fuel generalizing x with
  | zero =>
    have hz := Nat.eq_zero_of_le_zero hf
    subst x
    exact ⟨0,rfl,Nat.le_refl 0⟩
  | succ fuel ih =>
    by_cases hz : x = 0
    · subst x
      exact ⟨0,rfl,Nat.le_refl 0⟩
    · have hd := inner_decreases k b x hk (Nat.zero_lt_of_ne_zero hz)
      have hb := Nat.lt_of_lt_of_le hd hf
      have hw := Nat.lt_trans hd hx
      obtain ⟨c, hc, hcount⟩ := ih (inner k (b+1) x) hw (Nat.le_of_lt_succ hb)
      refine ⟨c+1, ?_, Nat.le_trans (Nat.succ_le_succ hcount) hd⟩
      change (if x = 0 then some (0,0) else do
        let y ← checkedInner k (b+1) x
        let (z,c) ← run k (b+1) fuel y
        some (z,c+1)) = _
      rw [if_neg hz, inner_checked k (b+1) x hx]
      change (do let (z,c) ← run k (b+1) fuel (inner k (b+1) x); some (z,c+1)) = _
      rw [hc]
      rfl

-- Independent exact template decoder: x86-64 TEST/JZ, immediate CMP/JB,
-- SUB/JMP or XOR, optional MOV R8D/DEC R8/JNZ, outer backward JMP.
-- Literal jump displacements fix all destinations at instruction boundaries.
-- Signed immediate operands are constrained to positive signed-32 values.
def imm (a b c d : Nat) := a + 256*b + 65536*c + 16777216*d
def decodeBody (bytes : List Nat) : Option Nat :=
  match bytes with
  | [72,61,a,b,c,d,114,8,72,45,e,f,g,h,235,2,49,192] =>
      let k := imm a b c d
      if k = imm e f g h && 0 < k && k < 2147483648 then some k else none
  | _ => none

def decode (bytes : List Nat) : Option (Nat × Nat) :=
  if bytes.take 11 == [69,49,201,72,133,192,116,23,73,255,193] && bytes.drop 29 == [235,228,76,137,200] then do
    let k ← decodeBody ((bytes.drop 11).take 18)
    some (k,1)
  else if bytes.take 13 == [69,49,201,72,133,192,116,34,73,255,193,65,184] &&
      bytes.drop 35 == [73,255,200,117,233,235,217,76,137,200] then do
    let k ← decodeBody ((bytes.drop 17).take 18)
    match (bytes.drop 13).take 4 with
    | [a,b,c,d] =>
      let batch := imm a b c d
      if 0 < batch then some (k,batch) else none
    | _ => none
  else none

def decodedRun (bytes : List Nat) (fuel x : Nat) : Option (Nat × Nat) := do
  let (k,b) ← decode bytes
  run k b fuel x

theorem decoded_terminates (bytes : List Nat) (k b fuel x : Nat)
    (hb : decode bytes = some (k,b+1)) (hk : 0 < k)
    (hx : x < wordLimit) (hf : x ≤ fuel) :
    ∃ count, decodedRun bytes fuel x = some (0,count) ∧ count ≤ x := by
  obtain ⟨c,h,hl⟩ := terminates k b fuel x hk hx hf
  exact ⟨c, by unfold decodedRun; rw [hb]; exact h, hl⟩

#print axioms step_le
#print axioms step_decreases
#print axioms checked_step
#print axioms inner_le
#print axioms inner_decreases
#print axioms inner_checked
#print axioms terminates
#print axioms decoded_terminates
end NiyamWhileLoop
