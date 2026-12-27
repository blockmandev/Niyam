-- Append after Core, Runtime, Input and Native. The model evaluates the
-- unchecked word-result instructions and records whether all eliminated
-- arithmetic fault guards would have fallen through.
namespace NiyamInputOptimize
open Niyam NiyamRuntime NiyamInput

def wordBinary (o : ArithOp) (a b : Nat) : Nat × Bool :=
  match o with
  | .add => NiyamNative.addWord a b
  | .sub => NiyamNative.subWord a b
  | .mul => let (lo, _, carry) := NiyamNative.mulWord a b; (lo, carry)

theorem word_agrees (o : ArithOp) (a b n : Fin limit)
    (h : binary (op o) (.num a) (.num b) = .ok (.num n)) :
    wordBinary o a.val b.val = (n.val, false) := by
  cases o with
  | add =>
    change checkedNat (a.val + b.val) = .ok (.num n) at h
    unfold checkedNat at h
    split at h
    next hr =>
      cases h
      exact NiyamNative.add_no_wrap a.val b.val hr
    next => contradiction
  | sub =>
    change (if b.val ≤ a.val then checkedNat (a.val - b.val) else .error .range) =
      .ok (.num n) at h
    split at h
    next hb =>
      unfold checkedNat at h
      split at h
      next hr =>
        cases h
        exact NiyamNative.sub_no_borrow a.val b.val hb
      next => contradiction
    next => contradiction
  | mul =>
    change checkedNat (a.val * b.val) = .ok (.num n) at h
    unfold checkedNat at h
    split at h
    next hr =>
      cases h
      unfold wordBinary
      rw [NiyamNative.mul_no_wrap a.val b.val hr]
    next => contradiction

-- Code is the actual structured arithmetic body passed to the emitter.
-- The Bool is an observation, not a runtime guard: true iff every removed
-- carry/borrow condition was false. Unsupported instructions reject.
def unchecked : Code → List Nat → Option (List Nat × Bool)
  | .num n, s => if n < limit then some (n :: s, true) else none
  | .load d, s => (s[d]?).map (fun n => (n :: s, true))
  | .binary .add, b :: a :: s =>
    let (v, carry) := wordBinary .add a b
    some (v :: s, !carry)
  | .binary .sub, b :: a :: s =>
    let (v, carry) := wordBinary .sub a b
    some (v :: s, !carry)
  | .binary .mul, b :: a :: s =>
    let (v, carry) := wordBinary .mul a b
    some (v :: s, !carry)
  | .seq a b, s => do
    let (s1, ok1) ← unchecked a s
    let (s2, ok2) ← unchecked b s1
    some (s2, ok1 && ok2)
  | _, _ => none

theorem nat_slot (p : List Nat) (x : Nat) : (p ++ [x])[p.length]? = some x := by
  induction p with
  | nil => rfl
  | cons a p ih => exact ih

theorem unchecked_binary (o : ArithOp) (a b n : Fin limit) (p : List Nat)
    (h : binary (op o) (.num a) (.num b) = .ok (.num n)) :
    unchecked (.binary (op o)) (b.val :: a.val :: p) = some (n.val :: p, true) := by
  have hw := word_agrees o a b n h
  cases o <;> simp only [op, unchecked] <;> rw [hw] <;> rfl

theorem unchecked_correct (t : Tree) (p : List Nat) (x n : Fin limit)
    (h : evalIn [.num x] (source t) = .ok (.num n)) :
    unchecked (compile t p.length) (p ++ [x.val]) =
      some (n.val :: p ++ [x.val], true) := by
  induction t generalizing p n with
  | input =>
    change (Except.ok (.num x) : Except Fault Value) = .ok (.num n) at h
    cases h
    change ((p ++ [x.val])[p.length]?).map (fun v => (v :: p ++ [x.val], true)) =
      some (x.val :: p ++ [x.val], true)
    rw [nat_slot]
    rfl
  | num k =>
    change checkedNat k = .ok (.num n) at h
    unfold checkedNat at h
    split at h
    next hr =>
      cases h
      change (if k < limit then some (k :: p ++ [x.val], true) else none) = _
      rw [if_pos hr]
    next => contradiction
  | binary o a b iha ihb =>
    obtain ⟨va, vb, ha, hb, hv⟩ := binary_eval o a b (.num x) (.num n) h
    cases va with
    | boolean v => cases o <;> cases vb <;> contradiction
    | num va =>
      cases vb with
      | boolean v => cases o <;> contradiction
      | num vb =>
        have h1 := iha p va ha
        have h2 := ihb (va.val :: p) vb hb
        have h3 := unchecked_binary o va vb n (p ++ [x.val]) hv
        change (do
          let (s1, ok1) ← (do
            let (s1, ok1) ← unchecked (compile a p.length) (p ++ [x.val])
            let (s2, ok2) ← unchecked (compile b (p.length + 1)) s1
            some (s2, ok1 && ok2))
          let (s2, ok2) ← unchecked (.binary (op o)) s1
          some (s2, ok1 && ok2)) = _
        rw [h1]
        change (do
          let (s2, ok2) ← (do
            let (s2, ok2) ← unchecked (compile b (va.val :: p).length) ((va.val :: p) ++ [x.val])
            some (s2, true && ok2))
          let (s3, ok3) ← unchecked (.binary (op o)) s2
          some (s3, ok2 && ok3)) = _
        rw [h2]
        change (do
          let (s3, ok3) ← unchecked (.binary (op o)) (vb.val :: va.val :: p ++ [x.val])
          some (s3, (true && true) && ok3)) = _
        change unchecked (.binary (op o)) (vb.val :: va.val :: p ++ [x.val]) = some (n.val :: p ++ [x.val], true) at h3
        rw [h3]
        rfl

#print axioms word_agrees
#print axioms nat_slot
#print axioms unchecked_binary
#print axioms unchecked_correct
end NiyamInputOptimize
