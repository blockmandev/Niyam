-- M8.1 one-state bounded loops. Independent Nat semantics, checked U64
-- evaluation, compositional range witnesses, and induction on runtime fuel.
namespace NiyamCustomLoop

def limit : Nat := 18446744073709551616

inductive Tree where
  | state
  | lit (n : Nat)
  | add (a b : Tree)
  | mul (a b : Tree)
  | sub (a : Tree) (n : Nat)

def math : Tree → Nat → Nat
  | .state, x => x
  | .lit n, _ => n
  | .add a b, x => math a x + math b x
  | .mul a b, x => math a x * math b x
  | .sub a n, x => math a x - n

def checked (v : Nat) : Option Nat := if v < limit then some v else none

def eval : Tree → Nat → Option Nat
  | .state, x => checked x
  | .lit n, _ => checked n
  | .add a b, x => do
      let u ← eval a x
      let v ← eval b x
      checked (u + v)
  | .mul a b, x => do
      let u ← eval a x
      let v ← eval b x
      checked (u * v)
  | .sub a n, x => do
      let u ← eval a x
      if n ≤ u then checked (u - n) else none

def Range (t : Tree) (lo hi a b : Nat) : Prop :=
  ∀ x, lo ≤ x → x ≤ hi →
    a ≤ math t x ∧ math t x ≤ b ∧ eval t x = some (math t x)

theorem range_state (lo hi : Nat) (h : hi < limit) :
    Range .state lo hi lo hi := by
  intro x hl hh
  refine ⟨hl, hh, ?_⟩
  change checked x = some x
  unfold checked
  rw [if_pos (Nat.lt_of_le_of_lt hh h)]

theorem range_lit (lo hi n : Nat) (h : n < limit) :
    Range (.lit n) lo hi n n := by
  intro x hl hh
  refine ⟨Nat.le_refl n, Nat.le_refl n, ?_⟩
  change checked n = some n
  unfold checked
  rw [if_pos h]

theorem range_add {a b : Tree} {lo hi al ah bl bh : Nat}
    (ha : Range a lo hi al ah) (hb : Range b lo hi bl bh)
    (h : ah + bh < limit) : Range (.add a b) lo hi (al+bl) (ah+bh) := by
  intro x hl hh
  obtain ⟨la, ua, ea⟩ := ha x hl hh
  obtain ⟨lb, ub, eb⟩ := hb x hl hh
  have upper := Nat.add_le_add ua ub
  refine ⟨Nat.add_le_add la lb, upper, ?_⟩
  change (do let u ← eval a x; let v ← eval b x; checked (u+v)) = _
  rw [ea, eb]
  change checked (math a x + math b x) = _
  unfold checked
  rw [if_pos (Nat.lt_of_le_of_lt upper h)]
  rfl

theorem range_mul {a b : Tree} {lo hi al ah bl bh : Nat}
    (ha : Range a lo hi al ah) (hb : Range b lo hi bl bh)
    (h : ah * bh < limit) : Range (.mul a b) lo hi (al*bl) (ah*bh) := by
  intro x hl hh
  obtain ⟨la, ua, ea⟩ := ha x hl hh
  obtain ⟨lb, ub, eb⟩ := hb x hl hh
  have upper := Nat.mul_le_mul ua ub
  refine ⟨Nat.mul_le_mul la lb, upper, ?_⟩
  change (do let u ← eval a x; let v ← eval b x; checked (u*v)) = _
  rw [ea, eb]
  change checked (math a x * math b x) = _
  unfold checked
  rw [if_pos (Nat.lt_of_le_of_lt upper h)]
  rfl

theorem range_sub {a : Tree} {lo hi al ah n : Nat}
    (ha : Range a lo hi al ah) (hn : n ≤ al) (h : ah - n < limit) :
    Range (.sub a n) lo hi (al-n) (ah-n) := by
  intro x hl hh
  obtain ⟨la, ua, ea⟩ := ha x hl hh
  have upper := Nat.sub_le_sub_right ua n
  refine ⟨Nat.sub_le_sub_right la n, upper, ?_⟩
  change (do let u ← eval a x; if n ≤ u then checked (u-n) else none) = _
  rw [ea]
  change (if n ≤ math a x then checked (math a x-n) else none) = _
  rw [if_pos (Nat.le_trans hn la)]
  unfold checked
  rw [if_pos (Nat.lt_of_le_of_lt upper h)]
  rfl

inductive Step where
  | assign (a : Tree)
  | choose (pivot : Nat) (a b : Tree)

def next : Step → Nat → Nat
  | .assign a, x => math a x
  | .choose p a b, x => if x < p then math a x else math b x

def checkedStep : Step → Nat → Option Nat
  | .assign a, x => eval a x
  | .choose p a b, x => if x < p then eval a x else eval b x

def Preserves (s : Step) (lo hi : Nat) : Prop :=
  ∀ x, lo ≤ x → x ≤ hi →
    lo ≤ next s x ∧ next s x ≤ hi ∧ checkedStep s x = some (next s x)

theorem preserves_assign {a : Tree} {lo hi al ah : Nat}
    (h : Range a lo hi al ah) (hl : lo ≤ al) (hh : ah ≤ hi) :
    Preserves (.assign a) lo hi := by
  intro x xl xh
  obtain ⟨l, u, e⟩ := h x xl xh
  exact ⟨Nat.le_trans hl l, Nat.le_trans u hh, e⟩

theorem preserves_choose {a b : Tree} {lo hi p al ah bl bh : Nat}
    (hp : 0 < p) (ha : Range a lo (p-1) al ah) (hb : Range b p hi bl bh)
    (lal : lo ≤ al) (uah : ah ≤ hi) (lbl : lo ≤ bl) (ubh : bh ≤ hi) :
    Preserves (.choose p a b) lo hi := by
  intro x xl xh
  change lo ≤ (if x < p then math a x else math b x) ∧
    (if x < p then math a x else math b x) ≤ hi ∧
    (if x < p then eval a x else eval b x) = some (if x < p then math a x else math b x)
  by_cases h : x < p
  · rw [if_pos h, if_pos h]
    have hu : x ≤ p-1 := by
      cases p with
      | zero => contradiction
      | succ q => exact Nat.le_of_lt_succ h
    obtain ⟨l, u, e⟩ := ha x xl hu
    exact ⟨Nat.le_trans lal l, Nat.le_trans u uah, e⟩
  · rw [if_neg h, if_neg h]
    obtain ⟨l, u, e⟩ := hb x (Nat.le_of_not_gt h) xh
    exact ⟨Nat.le_trans lbl l, Nat.le_trans u ubh, e⟩

def source (s : Step) : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => source s n (next s x)

def run (s : Step) : Nat → Nat → Option (Nat × Nat)
  | 0, x => some (x, 0)
  | n+1, x => do
      let y ← checkedStep s x
      let (z, k) ← run s n y
      some (z, k+1)

theorem loop_ok {s : Step} {lo hi : Nat} (h : Preserves s lo hi)
    (n x : Nat) (hl : lo ≤ x) (hh : x ≤ hi) :
    lo ≤ source s n x ∧ source s n x ≤ hi ∧
      run s n x = some (source s n x, n) := by
  induction n generalizing x with
  | zero => exact ⟨hl, hh, rfl⟩
  | succ n ih =>
    obtain ⟨l, u, e⟩ := h x hl hh
    obtain ⟨rl, ru, re⟩ := ih (next s x) l u
    refine ⟨rl, ru, ?_⟩
    change (do let y ← checkedStep s x; let (z,k) ← run s n y; some (z,k+1)) = _
    rw [e]
    change (do let (z,k) ← run s n (next s x); some (z,k+1)) = _
    rw [re]
    rfl

#print axioms range_state
#print axioms range_lit
#print axioms range_add
#print axioms range_mul
#print axioms range_sub
#print axioms preserves_assign
#print axioms preserves_choose
#print axioms loop_ok
end NiyamCustomLoop
