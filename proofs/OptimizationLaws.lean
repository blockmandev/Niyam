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
