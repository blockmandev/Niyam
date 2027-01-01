-- E5 planning seeds: proof laws only, no compiler rewrite is enabled.
namespace NiyamOptimizationLaws

def reduce {α : Type} (op : α → α → α) (identity : α) : List α → α
  | [] => identity
  | x :: xs => op x (reduce op identity xs)

-- A verified associative operator with a left identity admits an ordered
-- split/reduction. Associativity is not assumed for arbitrary machine ops.
theorem reduce_append {α : Type} (op : α → α → α) (identity : α)
    (assoc : ∀ a b c, op (op a b) c = op a (op b c))
    (leftId : ∀ a, op identity a = a) (xs ys : List α) :
    reduce op identity (xs ++ ys) =
      op (reduce op identity xs) (reduce op identity ys) := by
  induction xs with
  | nil => exact (leftId _).symm
  | cons x xs ih =>
    change op x (reduce op identity (xs ++ ys)) =
      op (op x (reduce op identity xs)) (reduce op identity ys)
    rw [ih,assoc]

-- Witnessed near-base multiplication over mathematical naturals.
-- c is a - db only if db <= a. Deficits must be exact (not wrapping).
-- By expressing subtraction via witnesses we avoid any truncated-subtraction
-- premise and keep the theorem axiom-free.
theorem add_mul_exact (a b c : Nat) : (a+b)*c=a*c+b*c := by
  calc
    (a+b)*c = c*(a+b) := Nat.mul_comm _ _
    _ = c*a+c*b := Nat.mul_add _ _ _
    _ = a*c+b*c := by rw [Nat.mul_comm c a,Nat.mul_comm c b]

theorem complement_product (base a b da db c : Nat)
    (ha : a=c+db) (hb : b=c+da) (hbase : base=(c+db)+da) :
    a*b=base*c+da*db := by
  rw [ha,hb,hbase]
  calc
    (c+db)*(c+da) = (c+db)*c+(c+db)*da := Nat.mul_add _ _ _
    _ = (c+db)*c+(c*da+db*da) := by rw [add_mul_exact c db da]
    _ = (c+db)*c+(da*c+da*db) := by rw [Nat.mul_comm c da,Nat.mul_comm db da]
    _ = ((c+db)*c+da*c)+da*db := (Nat.add_assoc _ _ _).symm
    _ = ((c+db)+da)*c+da*db := by rw [add_mul_exact (c+db) da c]

example : 97*96=100*93+3*4 := by decide

#print axioms reduce_append
#print axioms add_mul_exact
#print axioms complement_product
end NiyamOptimizationLaws

-- Bounded E5 active proof-producing optimization laws and fault-preservation
-- proofs. Placed in a sibling namespace so existing CI counts on
-- `NiyamOptimizationLaws` remain exact while every new theorem is verified
-- strictly axiom-free under pinned Lean 4.19.0.
namespace NiyamActiveOptimization
open NiyamOptimizationLaws

-- Exclusive upper bound for unsigned 64-bit checked arithmetic (2^64).
-- Used by checked word operations and bounded constant folding.
-- Topic: e5 active optimization proofs
def u64Limit : Nat := 18446744073709551616

-- Maximum admitted e-graph node count for bounded E5.6 equality saturation.
-- Used by `admitRewriteBudget` and negative quota rejection theorems.
-- Topic: e5 active optimization proofs
def maxEgraphNodes : Nat := 4096

-- Maximum admitted e-graph equivalence classes for bounded E5.6 saturation.
-- Used by `admitRewriteBudget`.
-- Topic: e5 active optimization proofs
def maxEgraphClasses : Nat := 1024

-- Maximum admitted iterative rewrite steps for bounded E5 optimization passes.
-- Used by `admitRewriteBudget` and `rewriteBounded`.
-- Topic: e5 active optimization proofs
def maxRewriteSteps : Nat := 256

-- Fail-closed budget gate enforcing bounded E5 e-graph and rewrite limits.
-- Called by optimization admission models and budget-rejection theorems.
-- Topic: e5 active optimization proofs
def admitRewriteBudget (nodes classes steps : Nat) : Bool :=
  decide (nodes ≤ maxEgraphNodes ∧ classes ≤ maxEgraphClasses ∧ steps ≤ maxRewriteSteps)

-- Explicit checked-arithmetic fault categories preserved across rewrites.
-- Mirrors Niyam checked arithmetic without silent wraparound.
-- Topic: e5 active optimization proofs
inductive ArithFault where
  | overflow
  | underflow
  | divZero
  deriving DecidableEq, Repr

-- Outcome of evaluating a checked-arithmetic optimization expression.
-- Separates in-range values from ordered arithmetic faults.
-- Topic: e5 active optimization proofs
inductive ArithRes where
  | ok (val : Nat)
  | err (fault : ArithFault)
  deriving DecidableEq, Repr

-- Check that a natural value fits inside the unsigned 64-bit word domain.
-- Called by `evalOpt` and checked arithmetic operators.
-- Topic: e5 active optimization proofs
def chkVal (n : Nat) : ArithRes :=
  if n < u64Limit then .ok n else .err .overflow

-- Checked unsigned 64-bit addition failing closed on overflow.
-- Called by `evalOpt` and `complement_mul_checked_sound`.
-- Topic: e5 active optimization proofs
def chkAdd (a b : Nat) : ArithRes := chkVal (a + b)

-- Checked unsigned 64-bit subtraction failing closed on underflow.
-- Called by `evalOpt`.
-- Topic: e5 active optimization proofs
def chkSub (a b : Nat) : ArithRes :=
  if b ≤ a then chkVal (a - b) else .err .underflow

-- Checked unsigned 64-bit multiplication failing closed on overflow.
-- Called by `evalOpt` and `complement_mul_checked_sound`.
-- Topic: e5 active optimization proofs
def chkMul (a b : Nat) : ArithRes := chkVal (a * b)

-- Checked unsigned 64-bit division failing closed on zero divisor.
-- Called by `evalOpt`.
-- Topic: e5 active optimization proofs
def chkDiv (a b : Nat) : ArithRes :=
  if b = 0 then .err .divZero else chkVal (a / b)

-- Checked unsigned 64-bit remainder failing closed on zero divisor.
-- Called by `evalOpt`.
-- Topic: e5 active optimization proofs
def chkRem (a b : Nat) : ArithRes :=
  if b = 0 then .err .divZero else chkVal (a % b)

-- Eager checked-arithmetic expression tree for E5 active rewrite proofs.
-- Used by `evalOpt`, `rewriteStep`, and soundness theorems.
-- Topic: e5 active optimization proofs
inductive OptExpr where
  | lit (n : Nat)
  | var (i : Nat)
  | add (a b : OptExpr)
  | sub (a b : OptExpr)
  | mul (a b : OptExpr)
  | div (a b : OptExpr)
  | rem (a b : OptExpr)
  deriving DecidableEq, Repr

-- Left-to-right ordered binary evaluation preserving first arithmetic fault.
-- Called by `evalOpt` and checked complement multiplication proofs.
-- Topic: e5 active optimization proofs
def evalBin (f : Nat → Nat → ArithRes) (ra rb : ArithRes) : ArithRes :=
  match ra with
  | .err e => .err e
  | .ok a =>
    match rb with
    | .err e => .err e
    | .ok b => f a b

-- Reference left-to-right checked evaluator over a variable environment.
-- Defines authoritative value and fault-order semantics for `OptExpr`.
-- Topic: e5 active optimization proofs
def evalOpt (env : Nat → Nat) : OptExpr → ArithRes
  | .lit n => chkVal n
  | .var i => chkVal (env i)
  | .add a b => evalBin chkAdd (evalOpt env a) (evalOpt env b)
  | .sub a b => evalBin chkSub (evalOpt env a) (evalOpt env b)
  | .mul a b => evalBin chkMul (evalOpt env a) (evalOpt env b)
  | .div a b => evalBin chkDiv (evalOpt env a) (evalOpt env b)
  | .rem a b => evalBin chkRem (evalOpt env a) (evalOpt env b)

-- Proves any successful `chkVal` result strictly respects `u64Limit`.
-- Used by `evalOpt_bounded` and identity rewrite soundness proofs.
-- Topic: e5 active optimization proofs
theorem chkVal_lt (n v : Nat) (h : chkVal n = .ok v) : v < u64Limit := by
  unfold chkVal at h
  by_cases hn : n < u64Limit
  · rw [if_pos hn] at h
    cases h
    exact hn
  · rw [if_neg hn] at h
    cases h

-- Helper lemma extracting the `u64Limit` bound from any `evalBin` call whose
-- underlying checked operator enforces `u64Limit`.
-- Called by `evalOpt_bounded`.
-- Topic: e5 active optimization proofs
theorem evalBin_bounded (f : Nat → Nat → ArithRes) (ra rb : ArithRes) (v : Nat)
    (hf : ∀ x y w, f x y = .ok w → w < u64Limit)
    (h : evalBin f ra rb = .ok v) : v < u64Limit := by
  cases ra with
  | err _ => cases h
  | ok x =>
    cases rb with
    | err _ => cases h
    | ok y => exact hf x y v h

-- Proves every successful `evalOpt` result lies strictly below `u64Limit`.
-- Used to prove identity rewrites cannot mask overflow or alter values.
-- Topic: e5 active optimization proofs
theorem evalOpt_bounded (env : Nat → Nat) (e : OptExpr) (v : Nat)
    (h : evalOpt env e = .ok v) : v < u64Limit := by
  cases e with
  | lit n => exact chkVal_lt n v h
  | var i => exact chkVal_lt (env i) v h
  | add a b =>
    exact evalBin_bounded chkAdd _ _ v (fun x y w hw => chkVal_lt (x + y) w hw) h
  | sub a b =>
    refine evalBin_bounded chkSub _ _ v (fun x y w hw => ?_) h
    unfold chkSub at hw
    by_cases hy : y ≤ x
    · rw [if_pos hy] at hw
      exact chkVal_lt (x - y) w hw
    · rw [if_neg hy] at hw
      cases hw
  | mul a b =>
    exact evalBin_bounded chkMul _ _ v (fun x y w hw => chkVal_lt (x * y) w hw) h
  | div a b =>
    refine evalBin_bounded chkDiv _ _ v (fun x y w hw => ?_) h
    unfold chkDiv at hw
    by_cases hy : y = 0
    · rw [if_pos hy] at hw
      cases hw
    · rw [if_neg hy] at hw
      exact chkVal_lt (x / y) w hw
  | rem a b =>
    refine evalBin_bounded chkRem _ _ v (fun x y w hw => ?_) h
    unfold chkRem at hw
    by_cases hy : y = 0
    · rw [if_pos hy] at hw
      cases hw
    · rw [if_neg hy] at hw
      exact chkVal_lt (x % y) w hw

-- Proves `Nat.div.go` with divisor 1 returns its dividend directly without axioms.
-- Called by `nat_div_one`.
-- Topic: e5 active optimization proofs
theorem div_go_one (fuel x : Nat) (h : x < fuel) :
    Nat.div.go 1 (by decide) fuel x h = x := by
  induction fuel generalizing x with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ fuel ih =>
    cases x with
    | zero => rfl
    | succ x =>
      change (if h1 : 1 ≤ x + 1 then Nat.div.go 1 (by decide) fuel (x + 1 - 1) _ + 1 else 0) = x + 1
      rw [dif_pos (Nat.succ_le_succ (Nat.zero_le x))]
      exact congrArg (· + 1) (ih x (Nat.lt_of_succ_lt_succ h))

-- Axiom-free proof that natural division by 1 is the identity.
-- Called by `div_one_right_sound` to avoid `Nat.div_one`'s `propext` dependency.
-- Topic: e5 active optimization proofs
theorem nat_div_one (x : Nat) : x / 1 = x := by
  change Nat.div x 1 = x
  rw [Nat.div, dif_pos (by decide : 0 < 1)]
  exact div_go_one (x + 1) x (Nat.lt_succ_self x)

-- Proves `e + 0 -> e` preserves both values and ordered arithmetic faults.
-- Called by `simplifyAdd_sound`.
-- Topic: e5 active optimization proofs
theorem add_zero_right_sound (env : Nat → Nat) (e : OptExpr) :
    evalOpt env (.add e (.lit 0)) = evalOpt env e := by
  change evalBin chkAdd (evalOpt env e) (chkVal 0) = evalOpt env e
  cases he : evalOpt env e with
  | err f => rfl
  | ok v =>
    have hv : v < u64Limit := evalOpt_bounded env e v he
    have h0 : chkVal 0 = .ok 0 := rfl
    change evalBin chkAdd (.ok v) (chkVal 0) = .ok v
    rw [h0]
    change chkVal (v + 0) = .ok v
    rw [Nat.add_zero]
    unfold chkVal
    rw [if_pos hv]

-- Proves `0 + e -> e` preserves both values and ordered arithmetic faults.
-- Called by `simplifyAdd_sound`.
-- Topic: e5 active optimization proofs
theorem add_zero_left_sound (env : Nat → Nat) (e : OptExpr) :
    evalOpt env (.add (.lit 0) e) = evalOpt env e := by
  change evalBin chkAdd (chkVal 0) (evalOpt env e) = evalOpt env e
  have h0 : chkVal 0 = .ok 0 := rfl
  rw [h0]
  cases he : evalOpt env e with
  | err f => rfl
  | ok v =>
    have hv : v < u64Limit := evalOpt_bounded env e v he
    change chkVal (0 + v) = .ok v
    rw [Nat.zero_add]
    unfold chkVal
    rw [if_pos hv]

-- Proves `e - 0 -> e` preserves both values and ordered arithmetic faults.
-- Called by `simplifySub_sound`.
-- Topic: e5 active optimization proofs
theorem sub_zero_right_sound (env : Nat → Nat) (e : OptExpr) :
    evalOpt env (.sub e (.lit 0)) = evalOpt env e := by
  change evalBin chkSub (evalOpt env e) (chkVal 0) = evalOpt env e
  cases he : evalOpt env e with
  | err f => rfl
  | ok v =>
    have hv : v < u64Limit := evalOpt_bounded env e v he
    have h0 : chkVal 0 = .ok 0 := rfl
    change evalBin chkSub (.ok v) (chkVal 0) = .ok v
    rw [h0]
    change (if 0 ≤ v then chkVal (v - 0) else .err .underflow) = .ok v
    rw [if_pos (Nat.zero_le v), Nat.sub_zero]
    unfold chkVal
    rw [if_pos hv]

-- Proves `e * 1 -> e` preserves both values and ordered arithmetic faults.
-- Called by `simplifyMul_sound`.
-- Topic: e5 active optimization proofs
theorem mul_one_right_sound (env : Nat → Nat) (e : OptExpr) :
    evalOpt env (.mul e (.lit 1)) = evalOpt env e := by
  change evalBin chkMul (evalOpt env e) (chkVal 1) = evalOpt env e
  cases he : evalOpt env e with
  | err f => rfl
  | ok v =>
    have hv : v < u64Limit := evalOpt_bounded env e v he
    have h1 : chkVal 1 = .ok 1 := rfl
    change evalBin chkMul (.ok v) (chkVal 1) = .ok v
    rw [h1]
    change chkVal (v * 1) = .ok v
    rw [Nat.mul_one]
    unfold chkVal
    rw [if_pos hv]

-- Proves `1 * e -> e` preserves both values and ordered arithmetic faults.
-- Called by `simplifyMul_sound`.
-- Topic: e5 active optimization proofs
theorem mul_one_left_sound (env : Nat → Nat) (e : OptExpr) :
    evalOpt env (.mul (.lit 1) e) = evalOpt env e := by
  change evalBin chkMul (chkVal 1) (evalOpt env e) = evalOpt env e
  have h1 : chkVal 1 = .ok 1 := rfl
  rw [h1]
  cases he : evalOpt env e with
  | err f => rfl
  | ok v =>
    have hv : v < u64Limit := evalOpt_bounded env e v he
    change chkVal (1 * v) = .ok v
    rw [Nat.one_mul]
    unfold chkVal
    rw [if_pos hv]

-- Proves `e / 1 -> e` preserves both values and ordered arithmetic faults.
-- Called by `simplifyDiv_sound`.
-- Topic: e5 active optimization proofs
theorem div_one_right_sound (env : Nat → Nat) (e : OptExpr) :
    evalOpt env (.div e (.lit 1)) = evalOpt env e := by
  change evalBin chkDiv (evalOpt env e) (chkVal 1) = evalOpt env e
  cases he : evalOpt env e with
  | err f => rfl
  | ok v =>
    have hv : v < u64Limit := evalOpt_bounded env e v he
    have h1 : chkVal 1 = .ok 1 := rfl
    change evalBin chkDiv (.ok v) (chkVal 1) = .ok v
    rw [h1]
    change (if 1 = 0 then .err .divZero else chkVal (v / 1)) = .ok v
    have hne : (1 : Nat) ≠ 0 := by decide
    rw [if_neg hne, nat_div_one]
    unfold chkVal
    rw [if_pos hv]

-- Proves checked constant folding for addition preserves both values and overflow faults.
-- Called by `simplifyAdd_sound`.
-- Topic: e5 active optimization proofs
theorem const_fold_add_sound (env : Nat → Nat) (a b : Nat)
    (ha : a < u64Limit) (hb : b < u64Limit) :
    evalOpt env (.add (.lit a) (.lit b)) = evalOpt env (.lit (a + b)) := by
  change evalBin chkAdd (chkVal a) (chkVal b) = chkVal (a + b)
  unfold chkVal
  rw [if_pos ha, if_pos hb]
  rfl

-- Proves checked constant folding for multiplication preserves both values and overflow faults.
-- Called by `simplifyMul_sound`.
-- Topic: e5 active optimization proofs
theorem const_fold_mul_sound (env : Nat → Nat) (a b : Nat)
    (ha : a < u64Limit) (hb : b < u64Limit) :
    evalOpt env (.mul (.lit a) (.lit b)) = evalOpt env (.lit (a * b)) := by
  change evalBin chkMul (chkVal a) (chkVal b) = chkVal (a * b)
  unfold chkVal
  rw [if_pos ha, if_pos hb]
  rfl

-- Lifts witnessed near-base complement multiplication into checked U64 arithmetic
-- when both intermediate products fit within `u64Limit`.
-- Topic: e5 active optimization proofs
theorem complement_mul_checked_sound (base a b da db c : Nat)
    (ha : a = c + db) (hb : b = c + da) (hbase : base = (c + db) + da)
    (hbc : base * c < u64Limit) (hd : da * db < u64Limit) :
    chkMul a b = evalBin chkAdd (chkMul base c) (chkMul da db) := by
  unfold evalBin chkMul chkAdd chkVal
  rw [if_pos hbc, if_pos hd, complement_product base a b da db c ha hb hbase]

-- Sound local simplification for checked addition nodes.
-- Called by `rewriteOnce`.
-- Topic: e5 active optimization proofs
def simplifyAdd (a b : OptExpr) : OptExpr :=
  match b with
  | .lit 0 => a
  | .lit nb =>
    match a with
    | .lit 0 => .lit nb
    | .lit na => if na < u64Limit ∧ nb < u64Limit then .lit (na + nb) else .add (.lit na) (.lit nb)
    | _ => .add a (.lit nb)
  | _ =>
    match a with
    | .lit 0 => b
    | _ => .add a b

-- Sound local simplification for checked subtraction nodes.
-- Called by `rewriteOnce`.
-- Topic: e5 active optimization proofs
def simplifySub (a b : OptExpr) : OptExpr :=
  match b with
  | .lit 0 => a
  | _ => .sub a b

-- Sound local simplification for checked multiplication nodes.
-- Never folds `0 * e -> 0` because `e` may fault.
-- Called by `rewriteOnce`.
-- Topic: e5 active optimization proofs
def simplifyMul (a b : OptExpr) : OptExpr :=
  match b with
  | .lit 1 => a
  | .lit nb =>
    match a with
    | .lit 1 => .lit nb
    | .lit na => if na < u64Limit ∧ nb < u64Limit then .lit (na * nb) else .mul (.lit na) (.lit nb)
    | _ => .mul a (.lit nb)
  | _ =>
    match a with
    | .lit 1 => b
    | _ => .mul a b

-- Sound local simplification for checked division nodes.
-- Called by `rewriteOnce`.
-- Topic: e5 active optimization proofs
def simplifyDiv (a b : OptExpr) : OptExpr :=
  match b with
  | .lit 1 => a
  | _ => .div a b

-- Bottom-up single-step active rewrite pass over an expression tree.
-- Called by `rewriteBounded`.
-- Topic: e5 active optimization proofs
def rewriteOnce : OptExpr → OptExpr
  | .lit n => .lit n
  | .var i => .var i
  | .add a b => simplifyAdd (rewriteOnce a) (rewriteOnce b)
  | .sub a b => simplifySub (rewriteOnce a) (rewriteOnce b)
  | .mul a b => simplifyMul (rewriteOnce a) (rewriteOnce b)
  | .div a b => simplifyDiv (rewriteOnce a) (rewriteOnce b)
  | .rem a b => .rem (rewriteOnce a) (rewriteOnce b)

-- Bounded iterated active rewrite pass capped by explicit fuel steps.
-- Mirrors bounded E5 optimization execution without unbounded fixpoints.
-- Topic: e5 active optimization proofs
def rewriteBounded : Nat → OptExpr → OptExpr
  | 0, e => e
  | fuel + 1, e => rewriteBounded fuel (rewriteOnce e)

-- Proves `simplifyAdd` preserves exact values and ordered arithmetic faults.
-- Called by `rewriteOnce_sound`.
-- Topic: e5 active optimization proofs
theorem simplifyAdd_sound (env : Nat → Nat) (a b : OptExpr) :
    evalOpt env (simplifyAdd a b) = evalOpt env (.add a b) := by
  cases b with
  | lit nb =>
    cases nb with
    | zero => exact (add_zero_right_sound env a).symm
    | succ kb =>
      cases a with
      | lit na =>
        cases na with
        | zero => exact (add_zero_left_sound env (.lit (kb + 1))).symm
        | succ ka =>
          change evalOpt env (if ka + 1 < u64Limit ∧ kb + 1 < u64Limit
            then .lit ((ka + 1) + (kb + 1)) else .add (.lit (ka + 1)) (.lit (kb + 1))) = _
          by_cases h : ka + 1 < u64Limit ∧ kb + 1 < u64Limit
          · rw [if_pos h]
            exact (const_fold_add_sound env (ka + 1) (kb + 1) h.1 h.2).symm
          · rw [if_neg h]
      | var _ | add _ _ | sub _ _ | mul _ _ | div _ _ | rem _ _ => rfl
  | var _ | add _ _ | sub _ _ | mul _ _ | div _ _ | rem _ _ =>
    cases a with
    | lit na =>
      cases na with
      | zero => exact (add_zero_left_sound env _).symm
      | succ _ => rfl
    | var _ | add _ _ | sub _ _ | mul _ _ | div _ _ | rem _ _ => rfl

-- Proves `simplifySub` preserves exact values and ordered arithmetic faults.
-- Called by `rewriteOnce_sound`.
-- Topic: e5 active optimization proofs
theorem simplifySub_sound (env : Nat → Nat) (a b : OptExpr) :
    evalOpt env (simplifySub a b) = evalOpt env (.sub a b) := by
  cases b with
  | lit nb =>
    cases nb with
    | zero => exact (sub_zero_right_sound env a).symm
    | succ _ => rfl
  | var _ | add _ _ | sub _ _ | mul _ _ | div _ _ | rem _ _ => rfl

-- Proves `simplifyMul` preserves exact values and ordered arithmetic faults.
-- Called by `rewriteOnce_sound`.
-- Topic: e5 active optimization proofs
theorem simplifyMul_sound (env : Nat → Nat) (a b : OptExpr) :
    evalOpt env (simplifyMul a b) = evalOpt env (.mul a b) := by
  cases b with
  | lit nb =>
    cases nb with
    | zero =>
      cases a with
      | lit na =>
        cases na with
        | zero =>
          change evalOpt env (if 0 < u64Limit ∧ 0 < u64Limit
            then .lit (0 * 0) else .mul (.lit 0) (.lit 0)) = _
          by_cases h : 0 < u64Limit ∧ 0 < u64Limit
          · rw [if_pos h]
            exact (const_fold_mul_sound env 0 0 h.1 h.2).symm
          · rw [if_neg h]
        | succ ka =>
          cases ka with
          | zero => exact (mul_one_left_sound env (.lit 0)).symm
          | succ ka' =>
            change evalOpt env (if ka' + 1 + 1 < u64Limit ∧ 0 < u64Limit
              then .lit ((ka' + 1 + 1) * 0) else .mul (.lit (ka' + 1 + 1)) (.lit 0)) = _
            by_cases h : ka' + 1 + 1 < u64Limit ∧ 0 < u64Limit
            · rw [if_pos h]
              exact (const_fold_mul_sound env (ka' + 1 + 1) 0 h.1 h.2).symm
            · rw [if_neg h]
      | var _ | add _ _ | sub _ _ | mul _ _ | div _ _ | rem _ _ => rfl
    | succ kb =>
      cases kb with
      | zero => exact (mul_one_right_sound env a).symm
      | succ kb' =>
        cases a with
        | lit na =>
          cases na with
          | zero =>
            change evalOpt env (if 0 < u64Limit ∧ kb' + 1 + 1 < u64Limit
              then .lit (0 * (kb' + 1 + 1)) else .mul (.lit 0) (.lit (kb' + 1 + 1))) = _
            by_cases h : 0 < u64Limit ∧ kb' + 1 + 1 < u64Limit
            · rw [if_pos h]
              exact (const_fold_mul_sound env 0 (kb' + 1 + 1) h.1 h.2).symm
            · rw [if_neg h]
          | succ ka =>
            cases ka with
            | zero => exact (mul_one_left_sound env (.lit (kb' + 1 + 1))).symm
            | succ ka' =>
              change evalOpt env (if ka' + 1 + 1 < u64Limit ∧ kb' + 1 + 1 < u64Limit
                then .lit ((ka' + 1 + 1) * (kb' + 1 + 1)) else .mul (.lit (ka' + 1 + 1)) (.lit (kb' + 1 + 1))) = _
              by_cases h : ka' + 1 + 1 < u64Limit ∧ kb' + 1 + 1 < u64Limit
              · rw [if_pos h]
                exact (const_fold_mul_sound env (ka' + 1 + 1) (kb' + 1 + 1) h.1 h.2).symm
              · rw [if_neg h]
        | var _ | add _ _ | sub _ _ | mul _ _ | div _ _ | rem _ _ => rfl
  | var _ | add _ _ | sub _ _ | mul _ _ | div _ _ | rem _ _ =>
    cases a with
    | lit na =>
      cases na with
      | zero => rfl
      | succ ka =>
        cases ka with
        | zero => exact (mul_one_left_sound env _).symm
        | succ _ => rfl
    | var _ | add _ _ | sub _ _ | mul _ _ | div _ _ | rem _ _ => rfl

-- Proves `simplifyDiv` preserves exact values and ordered arithmetic faults.
-- Called by `rewriteOnce_sound`.
-- Topic: e5 active optimization proofs
theorem simplifyDiv_sound (env : Nat → Nat) (a b : OptExpr) :
    evalOpt env (simplifyDiv a b) = evalOpt env (.div a b) := by
  cases b with
  | lit nb =>
    cases nb with
    | zero => rfl
    | succ kb =>
      cases kb with
      | zero => exact (div_one_right_sound env a).symm
      | succ _ => rfl
  | var _ | add _ _ | sub _ _ | mul _ _ | div _ _ | rem _ _ => rfl

-- Proves a complete bottom-up rewrite pass preserves exact value and fault order.
-- Called by `rewriteBounded_sound`.
-- Topic: e5 active optimization proofs
theorem rewriteOnce_sound (env : Nat → Nat) (e : OptExpr) :
    evalOpt env (rewriteOnce e) = evalOpt env e := by
  induction e with
  | lit _ => rfl
  | var _ => rfl
  | add a b iha ihb =>
    unfold rewriteOnce
    rw [simplifyAdd_sound]
    change evalBin chkAdd (evalOpt env (rewriteOnce a)) (evalOpt env (rewriteOnce b)) =
      evalBin chkAdd (evalOpt env a) (evalOpt env b)
    rw [iha, ihb]
  | sub a b iha ihb =>
    unfold rewriteOnce
    rw [simplifySub_sound]
    change evalBin chkSub (evalOpt env (rewriteOnce a)) (evalOpt env (rewriteOnce b)) =
      evalBin chkSub (evalOpt env a) (evalOpt env b)
    rw [iha, ihb]
  | mul a b iha ihb =>
    unfold rewriteOnce
    rw [simplifyMul_sound]
    change evalBin chkMul (evalOpt env (rewriteOnce a)) (evalOpt env (rewriteOnce b)) =
      evalBin chkMul (evalOpt env a) (evalOpt env b)
    rw [iha, ihb]
  | div a b iha ihb =>
    unfold rewriteOnce
    rw [simplifyDiv_sound]
    change evalBin chkDiv (evalOpt env (rewriteOnce a)) (evalOpt env (rewriteOnce b)) =
      evalBin chkDiv (evalOpt env a) (evalOpt env b)
    rw [iha, ihb]
  | rem a b iha ihb =>
    unfold rewriteOnce
    change evalBin chkRem (evalOpt env (rewriteOnce a)) (evalOpt env (rewriteOnce b)) =
      evalBin chkRem (evalOpt env a) (evalOpt env b)
    rw [iha, ihb]

-- Proves bounded iterated active rewriting preserves exact semantics and ordered faults.
-- Establishes soundness across up to `fuel` bounded E5 rewrite passes.
-- Topic: e5 active optimization proofs
theorem rewriteBounded_sound (env : Nat → Nat) (fuel : Nat) (e : OptExpr) :
    evalOpt env (rewriteBounded fuel e) = evalOpt env e := by
  induction fuel generalizing e with
  | zero => rfl
  | succ fuel ih =>
    unfold rewriteBounded
    rw [ih (rewriteOnce e), rewriteOnce_sound]

-- Binary reduction tree modeling arbitrary parallel/distributed chunk groupings.
-- Used by E5.1 and E6 tree-shape-independence theorems.
-- Topic: e5 active optimization proofs
inductive RedTree (α : Type) where
  | leaf (xs : List α)
  | branch (left right : RedTree α)

-- Flatten a reduction tree left-to-right into its ordered element sequence.
-- Used by `reduceTree_eq_seq`.
-- Topic: e5 active optimization proofs
def flatten {α : Type} : RedTree α → List α
  | .leaf xs => xs
  | .branch l r => flatten l ++ flatten r

-- Reduce a tree of chunks using an associative operator and left identity.
-- Models parallel/distributed balanced reduction trees.
-- Topic: e5 active optimization proofs
def reduceTree {α : Type} (op : α → α → α) (identity : α) : RedTree α → α
  | .leaf xs => reduce op identity xs
  | .branch l r => op (reduceTree op identity l) (reduceTree op identity r)

-- Proves any balanced or unbalanced reduction tree over an associative monoid
-- matches the exact sequential reduction of its flattened sequence.
-- Topic: e5 active optimization proofs
theorem reduceTree_eq_seq {α : Type} (op : α → α → α) (identity : α)
    (assoc : ∀ a b c, op (op a b) c = op a (op b c))
    (leftId : ∀ a, op identity a = a) (t : RedTree α) :
    reduceTree op identity t = reduce op identity (flatten t) := by
  induction t with
  | leaf xs => rfl
  | branch l r ihl ihr =>
    unfold reduceTree flatten
    rw [ihl, ihr, reduce_append op identity assoc leftId]

-- Proves two different parallel/distributed chunk partitionings with identical
-- ordered element sequences yield identical reduction outputs.
-- Topic: e5 active optimization proofs
theorem reduceTree_shape_independent {α : Type} (op : α → α → α) (identity : α)
    (assoc : ∀ a b c, op (op a b) c = op a (op b c))
    (leftId : ∀ a, op identity a = a) (t1 t2 : RedTree α)
    (hflat : flatten t1 = flatten t2) :
    reduceTree op identity t1 = reduceTree op identity t2 := by
  rw [reduceTree_eq_seq op identity assoc leftId t1,
      reduceTree_eq_seq op identity assoc leftId t2, hflat]

-- Negative counterexample: rewriting `0 * (1 / 0)` to `0` masks `divZero` and
-- is therefore rejected without a totality proof on the right operand.
-- Topic: e5 active optimization proofs
theorem unsafe_mul_zero_masks_fault (env : Nat → Nat) :
    evalOpt env (.mul (.lit 0) (.div (.lit 1) (.lit 0))) ≠ evalOpt env (.lit 0) := by
  intro h
  have h1 : evalOpt env (.mul (.lit 0) (.div (.lit 1) (.lit 0))) = .err .divZero := rfl
  have h2 : evalOpt env (.lit 0) = .ok 0 := rfl
  rw [h1, h2] at h
  cases h

-- Negative counterexample: unchecked reassociation of `(u64Max + 1) - 1` vs
-- `u64Max + (1 - 1)` changes overflow behavior and is rejected without range proofs.
-- Topic: e5 active optimization proofs
theorem unsafe_reassoc_changes_overflow (env : Nat → Nat) :
    evalOpt env (.add (.lit (u64Limit - 1)) (.sub (.lit 1) (.lit 1))) ≠
    evalOpt env (.sub (.add (.lit (u64Limit - 1)) (.lit 1)) (.lit 1)) := by
  intro h
  have h1 : evalOpt env (.add (.lit (u64Limit - 1)) (.sub (.lit 1) (.lit 1))) = .ok (u64Limit - 1) := rfl
  have h2 : evalOpt env (.sub (.add (.lit (u64Limit - 1)) (.lit 1)) (.lit 1)) = .err .overflow := rfl
  rw [h1, h2] at h
  cases h

-- Negative rejection theorem: e-graph node count exceeding `maxEgraphNodes` fails closed.
-- Topic: e5 active optimization proofs
theorem rejects_rewrite_budget_nodes (nodes classes steps : Nat)
    (h : maxEgraphNodes < nodes) :
    admitRewriteBudget nodes classes steps = false := by
  unfold admitRewriteBudget
  exact decide_eq_false (fun hc => Nat.not_le_of_gt h hc.1)

-- Negative rejection theorem: rewrite step count exceeding `maxRewriteSteps` fails closed.
-- Topic: e5 active optimization proofs
theorem rejects_rewrite_budget_steps (nodes classes steps : Nat)
    (h : maxRewriteSteps < steps) :
    admitRewriteBudget nodes classes steps = false := by
  unfold admitRewriteBudget
  exact decide_eq_false (fun hc => Nat.not_le_of_gt h hc.2.2)

#print axioms chkVal_lt
#print axioms evalBin_bounded
#print axioms evalOpt_bounded
#print axioms div_go_one
#print axioms nat_div_one
#print axioms add_zero_right_sound
#print axioms add_zero_left_sound
#print axioms sub_zero_right_sound
#print axioms mul_one_right_sound
#print axioms mul_one_left_sound
#print axioms div_one_right_sound
#print axioms const_fold_add_sound
#print axioms const_fold_mul_sound
#print axioms complement_mul_checked_sound
#print axioms simplifyAdd_sound
#print axioms simplifySub_sound
#print axioms simplifyMul_sound
#print axioms simplifyDiv_sound
#print axioms rewriteOnce_sound
#print axioms rewriteBounded_sound
#print axioms reduceTree_eq_seq
#print axioms reduceTree_shape_independent
#print axioms unsafe_mul_zero_masks_fault
#print axioms unsafe_reassoc_changes_overflow
#print axioms rejects_rewrite_budget_nodes
#print axioms rejects_rewrite_budget_steps
end NiyamActiveOptimization
