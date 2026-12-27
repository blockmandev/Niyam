-- Append after Core, Runtime, Input, Native and InputOptimize.
-- Each certificate is a composition of independently checked arithmetic rules.
-- Preservation is conditional on successful original checked evaluation.
namespace NiyamInputRewrite
open Niyam NiyamInput

def Preserves (a b : Tree) : Prop :=
  ∀ x n : Fin limit, evalIn [.num x] (source a) = .ok (.num n) →
    evalIn [.num x] (source b) = .ok (.num n)

theorem same (a : Tree) : Preserves a a := fun _ _ h => h

theorem next {a b c : Tree} (ab : Preserves a b) (bc : Preserves b c) :
    Preserves a c := fun x n h => bc x n (ab x n h)

theorem eval_pair (o : ArithOp) (a b : Tree) (x va vb : Fin limit)
    (ha : evalIn [.num x] (source a) = .ok (.num va))
    (hb : evalIn [.num x] (source b) = .ok (.num vb)) :
    evalIn [.num x] (source (.binary o a b)) = binary (op o) (.num va) (.num vb) := by
  cases o with
  | add =>
    change evalIn [.num x] (.binary .add (source a) (source b)) = _
    rw [evalIn, ha, hb]
    rfl
  | sub =>
    change evalIn [.num x] (.binary .sub (source a) (source b)) = _
    rw [evalIn, ha, hb]
    rfl
  | mul =>
    change evalIn [.num x] (.binary .mul (source a) (source b)) = _
    rw [evalIn, ha, hb]
    rfl

theorem congr (o : ArithOp) {a b c d : Tree}
    (ac : Preserves a c) (bd : Preserves b d) :
    Preserves (.binary o a b) (.binary o c d) := by
  intro x n h
  obtain ⟨va, vb, ha, hb, hv⟩ := binary_eval o a b (.num x) (.num n) h
  cases va with
  | boolean v => cases o <;> cases vb <;> contradiction
  | num va =>
    cases vb with
    | boolean v => cases o <;> contradiction
    | num vb => rw [eval_pair o c d x va vb (ac x va ha) (bd x vb hb), hv]

theorem checked_fin (x : Fin limit) : checkedNat x.val = .ok (.num x) := by
  unfold checkedNat
  rw [dif_pos x.isLt]

def zero : Fin limit := ⟨0, by decide⟩
def one : Fin limit := ⟨1, by decide⟩

theorem right_rule (o : ArithOp) (a : Tree) (k : Fin limit)
    (identity : ∀ v : Fin limit, binary (op o) (.num v) (.num k) = .ok (.num v)) :
    Preserves (.binary o a (.num k.val)) a := by
  intro x n h
  obtain ⟨va, vb, ha, hb, hv⟩ := binary_eval o a (.num k.val) (.num x) (.num n) h
  change checkedNat k.val = .ok vb at hb
  rw [checked_fin] at hb
  cases hb
  cases va with
  | boolean v => cases o <;> contradiction
  | num va =>
    rw [identity] at hv
    cases hv
    exact ha

theorem left_rule (o : ArithOp) (a : Tree) (k : Fin limit)
    (identity : ∀ v : Fin limit, binary (op o) (.num k) (.num v) = .ok (.num v)) :
    Preserves (.binary o (.num k.val) a) a := by
  intro x n h
  obtain ⟨va, vb, ha, hb, hv⟩ := binary_eval o (.num k.val) a (.num x) (.num n) h
  change checkedNat k.val = .ok va at ha
  rw [checked_fin] at ha
  cases ha
  cases vb with
  | boolean v => cases o <;> contradiction
  | num vb =>
    rw [identity] at hv
    cases hv
    exact hb

theorem add_zero (a : Tree) : Preserves (.binary .add a (.num 0)) a := by
  apply right_rule .add a zero
  intro v
  change checkedNat (v.val + 0) = .ok (.num v)
  exact checked_fin v

theorem zero_add (a : Tree) : Preserves (.binary .add (.num 0) a) a := by
  apply left_rule .add a zero
  intro v
  change checkedNat (0 + v.val) = .ok (.num v)
  rw [Nat.zero_add, checked_fin]

theorem sub_zero (a : Tree) : Preserves (.binary .sub a (.num 0)) a := by
  apply right_rule .sub a zero
  intro v
  change (if 0 ≤ v.val then checkedNat (v.val - 0) else .error .range) = .ok (.num v)
  rw [if_pos (Nat.zero_le _)]
  exact checked_fin v

theorem mul_one (a : Tree) : Preserves (.binary .mul a (.num 1)) a := by
  apply right_rule .mul a one
  intro v
  change checkedNat (v.val * 1) = .ok (.num v)
  rw [Nat.mul_one, checked_fin]

theorem one_mul (a : Tree) : Preserves (.binary .mul (.num 1) a) a := by
  apply left_rule .mul a one
  intro v
  change checkedNat (1 * v.val) = .ok (.num v)
  rw [Nat.one_mul, checked_fin]

theorem mul_zero (a : Tree) : Preserves (.binary .mul a (.num 0)) (.num 0) := by
  intro x n h
  obtain ⟨va, vb, ha, hb, hv⟩ := binary_eval .mul a (.num 0) (.num x) (.num n) h
  change checkedNat 0 = .ok vb at hb
  change (Except.ok (.num zero) : Except Fault Value) = .ok vb at hb
  cases hb
  cases va with
  | boolean v => contradiction
  | num va =>
    change checkedNat (va.val * 0) = .ok (.num n) at hv
    rw [Nat.mul_zero] at hv
    exact hv

theorem zero_mul (a : Tree) : Preserves (.binary .mul (.num 0) a) (.num 0) := by
  intro x n h
  obtain ⟨va, vb, ha, hb, hv⟩ := binary_eval .mul (.num 0) a (.num x) (.num n) h
  change checkedNat 0 = .ok va at ha
  change (Except.ok (.num zero) : Except Fault Value) = .ok va at ha
  cases ha
  cases vb with
  | boolean v => contradiction
  | num vb =>
    change checkedNat (0 * vb.val) = .ok (.num n) at hv
    rw [Nat.zero_mul] at hv
    exact hv

-- Folding uses the exact checked semantics, not unchecked host arithmetic.
theorem fold (o : ArithOp) (a b n : Nat)
    (h : evalIn [.num zero] (source (.binary o (.num a) (.num b))) = checkedNat n) :
    Preserves (.binary o (.num a) (.num b)) (.num n) := by
  intro x r hr
  change checkedNat n = .ok (.num r)
  rw [← h]
  cases o <;> exact hr

#print axioms same
#print axioms next
#print axioms eval_pair
#print axioms congr
#print axioms checked_fin
#print axioms right_rule
#print axioms left_rule
#print axioms add_zero
#print axioms zero_add
#print axioms sub_zero
#print axioms mul_one
#print axioms one_mul
#print axioms mul_zero
#print axioms zero_mul
#print axioms fold
end NiyamInputRewrite
