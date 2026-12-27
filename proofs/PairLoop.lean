-- M8.2 conservative two-state loops: simultaneous state transitions and
-- a relational invariant x+y=total. Native instructions remain trusted.
namespace NiyamPairLoop

def wordLimit : Nat := 18446744073709551616

inductive Action where
  | hold
  | swap
  | moveLR (k : Nat)
  | moveRL (k : Nat)
  | reset (a b : Nat)

def math : Action → Nat → Nat → Nat × Nat
  | .hold, x, y => (x,y)
  | .swap, x, y => (y,x)
  | .moveLR k, x, y => (x-k,y+k)
  | .moveRL k, x, y => (x+k,y-k)
  | .reset a b, _, _ => (a,b)

def checkedPair (x y : Nat) : Option (Nat × Nat) :=
  if x < wordLimit then
    if y < wordLimit then some (x,y) else none
  else none

def eval : Action → Nat → Nat → Option (Nat × Nat)
  | .hold, x, y => checkedPair x y
  | .swap, x, y => checkedPair y x
  | .moveLR k, x, y => if k ≤ x then checkedPair (x-k) (y+k) else none
  | .moveRL k, x, y => if k ≤ y then checkedPair (x+k) (y-k) else none
  | .reset a b, _, _ => checkedPair a b

def Safe (a : Action) (total x y : Nat) : Prop :=
  match a with
  | .hold | .swap => True
  | .moveLR k => k ≤ x
  | .moveRL k => k ≤ y
  | .reset a b => a+b=total

-- Avoid the axiom dependencies of the library's generic subtraction lemma.
theorem sub_add_exact (a k : Nat) (h : k ≤ a) : a-k+k=a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    cases a with
    | zero => contradiction
    | succ a =>
      have hk : k ≤ a := Nat.le_of_succ_le_succ h
      rw [Nat.succ_sub_succ_eq_sub, Nat.add_succ, ih a hk]

theorem transfer_sum (a b k : Nat) (h : k ≤ a) : (a-k)+(b+k)=a+b := by
  calc
    (a-k)+(b+k) = (a-k)+(k+b) := congrArg (fun n => (a-k)+n) (Nat.add_comm b k)
    _ = ((a-k)+k)+b := (Nat.add_assoc (a-k) k b).symm
    _ = a+b := congrArg (fun n => n+b) (sub_add_exact a k h)

theorem pair_checked (a b total : Nat) (h : a+b=total) (ht : total < wordLimit) :
    checkedPair a b = some (a,b) := by
  have ha : a ≤ total := h ▸ Nat.le_add_right a b
  have hb : b ≤ total := h ▸ Nat.le_add_left b a
  unfold checkedPair
  rw [if_pos (Nat.lt_of_le_of_lt ha ht), if_pos (Nat.lt_of_le_of_lt hb ht)]

theorem action_ok (a : Action) (total x y : Nat)
    (h : x+y=total) (ht : total < wordLimit) (hs : Safe a total x y) :
    (math a x y).1 + (math a x y).2 = total ∧ eval a x y = some (math a x y) := by
  cases a with
  | hold => exact ⟨h, pair_checked x y total h ht⟩
  | swap =>
    have hh : y+x=total := (Nat.add_comm y x).trans h
    exact ⟨hh, pair_checked y x total hh ht⟩
  | moveLR k =>
    have hk : k ≤ x := hs
    have hh := (transfer_sum x y k hk).trans h
    refine ⟨hh, ?_⟩
    change (if k ≤ x then checkedPair (x-k) (y+k) else none) = _
    rw [if_pos hk]
    exact pair_checked (x-k) (y+k) total hh ht
  | moveRL k =>
    have hk : k ≤ y := hs
    have hh : (x+k)+(y-k)=total :=
      (Nat.add_comm (x+k) (y-k)).trans ((transfer_sum y x k hk).trans ((Nat.add_comm y x).trans h))
    refine ⟨hh, ?_⟩
    change (if k ≤ y then checkedPair (x+k) (y-k) else none) = _
    rw [if_pos hk]
    exact pair_checked (x+k) (y-k) total hh ht
  | reset a b => exact ⟨hs, pair_checked a b total hs ht⟩

theorem cancel_right_le (a b k : Nat) (h : a+k≤b+k) : a≤b := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Nat.add_succ, Nat.add_succ] at h
    exact ih (Nat.le_of_succ_le_succ h)

-- Relational branch reasoning: if the other state is bounded above,
-- conservation yields a lower bound for the donor.
theorem complement_ge (a b k upper total : Nat)
    (h : a+b=total) (hb : b≤upper) (hk : k+upper≤total) : k≤a := by
  have z : k+b≤a+b := h.symm ▸ Nat.le_trans (Nat.add_le_add_left hb k) hk
  exact cancel_right_le k a b z

inductive Side where
  | left
  | right

def value : Side → Nat → Nat → Nat
  | .left, x, _ => x
  | .right, _, y => y

inductive Step where
  | plain (a : Action)
  | choose (side : Side) (pivot : Nat) (a b : Action)

def select : Step → Nat → Nat → Action
  | .plain a, _, _ => a
  | .choose s p a b, x, y => if value s x y < p then a else b

def next (s : Step) (x y : Nat) := math (select s x y) x y
def checkedStep (s : Step) (x y : Nat) := eval (select s x y) x y

def Preserves (s : Step) (total : Nat) : Prop :=
  ∀ x y, x+y=total → Safe (select s x y) total x y

theorem preserves_plain {a : Action} {total : Nat}
    (h : ∀ x y, x+y=total → Safe a total x y) : Preserves (.plain a) total :=
  h

theorem preserves_choose {s : Side} {p total : Nat} {a b : Action}
    (ha : ∀ x y, x+y=total → value s x y < p → Safe a total x y)
    (hb : ∀ x y, x+y=total → p ≤ value s x y → Safe b total x y) :
    Preserves (.choose s p a b) total := by
  intro x y h
  change Safe (if value s x y < p then a else b) total x y
  by_cases g : value s x y < p
  · rw [if_pos g]
    exact ha x y h g
  · rw [if_neg g]
    exact hb x y h (Nat.le_of_not_gt g)

def source (s : Step) : Nat → (Nat × Nat) → Nat × Nat
  | 0, z => z
  | n+1, z => source s n (next s z.1 z.2)

def run (s : Step) : Nat → (Nat × Nat) → Option ((Nat × Nat) × Nat)
  | 0, z => some (z,0)
  | n+1, z => do
      let v ← checkedStep s z.1 z.2
      let (w,k) ← run s n v
      some (w,k+1)

theorem loop_ok {s : Step} {total : Nat}
    (h : Preserves s total) (ht : total < wordLimit) (n : Nat) (z : Nat × Nat)
    (hz : z.1+z.2=total) :
    (source s n z).1+(source s n z).2=total ∧
      run s n z = some (source s n z,n) := by
  induction n generalizing z with
  | zero => exact ⟨hz,rfl⟩
  | succ n ih =>
    have hs := action_ok (select s z.1 z.2) total z.1 z.2 hz ht (h z.1 z.2 hz)
    change (next s z.1 z.2).1+(next s z.1 z.2).2=total ∧
      checkedStep s z.1 z.2=some (next s z.1 z.2) at hs
    obtain ⟨hr,he⟩ := ih (next s z.1 z.2) hs.1
    refine ⟨hr,?_⟩
    change (do let v ← checkedStep s z.1 z.2; let (w,k) ← run s n v; some (w,k+1)) = _
    rw [hs.2]
    change (do let (w,k) ← run s n (next s z.1 z.2); some (w,k+1)) = _
    rw [he]
    rfl

theorem projection_bound (s : Side) (a b total : Nat) (h : a+b=total) :
    value s a b ≤ total := by
  cases s with
  | left => exact h ▸ Nat.le_add_right a b
  | right => exact h ▸ Nat.le_add_left b a

#print axioms sub_add_exact
#print axioms transfer_sum
#print axioms pair_checked
#print axioms action_ok
#print axioms cancel_right_le
#print axioms complement_ge
#print axioms preserves_plain
#print axioms preserves_choose
#print axioms loop_ok
#print axioms projection_bound
end NiyamPairLoop
