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
end NiyamInputCompact
