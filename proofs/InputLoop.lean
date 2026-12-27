-- M7.9 bounded conditional recurrence; mathematical source and abstract
-- unsigned word operations/countdown. No native opcode theorem.
namespace NiyamInputLoop

def wordLimit : Nat := 18446744073709551616

def step (pivot inc dec x : Nat) : Nat :=
  if x < pivot then x + inc else x - dec

def wordStep (pivot inc dec x : Nat) : Nat × Bool :=
  if x < pivot then
    if x + inc < wordLimit then (x + inc, true)
    else ((x + inc) % wordLimit, false)
  else
    if dec ≤ x then (x - dec, true)
    else (wordLimit + x - dec, false)

-- Structural recursion decreases remaining iterations, with a threaded
-- accumulator. The selected plan also tracks iterations and all safe steps.
def source (pivot inc dec : Nat) : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => source pivot inc dec n (step pivot inc dec x)

def selected (pivot inc dec : Nat) : Nat → Nat → Nat × Nat × Bool
  | 0, x => (x, 0, true)
  | n+1, x =>
      let (y, ok) := wordStep pivot inc dec x
      let (z, k, rest) := selected pivot inc dec n y
      (z, k+1, ok && rest)

theorem safe_step (pivot inc dec bound x : Nat)
    (ha : pivot + inc ≤ bound) (hd : dec ≤ pivot)
    (hb : bound ≤ wordLimit) (hx : x < bound) :
    step pivot inc dec x < bound ∧
    wordStep pivot inc dec x = (step pivot inc dec x, true) := by
  unfold step wordStep
  split
  next h =>
    have hs : x + inc < bound := Nat.lt_of_lt_of_le (Nat.add_lt_add_right h inc) ha
    rw [if_pos (Nat.lt_of_lt_of_le hs hb)]
    exact ⟨hs, rfl⟩
  next h =>
    have hs : dec ≤ x := Nat.le_trans hd (Nat.le_of_not_gt h)
    rw [if_pos hs]
    exact ⟨Nat.lt_of_le_of_lt (Nat.sub_le x dec) hx, rfl⟩

-- Universal output-range, no-wrap/no-borrow, exact iteration count and
-- source/word-plan agreement, not sampling or evaluation at a fixed n.
theorem loop_ok (pivot inc dec bound n x : Nat)
    (ha : pivot + inc ≤ bound) (hd : dec ≤ pivot)
    (hb : bound ≤ wordLimit) (hx : x < bound) :
    selected pivot inc dec n x =
      (source pivot inc dec n x, n, true) ∧
    source pivot inc dec n x < bound := by
  induction n generalizing x with
  | zero => exact ⟨rfl, hx⟩
  | succ n ih =>
    obtain ⟨hr, heq⟩ := safe_step pivot inc dec bound x ha hd hb hx
    obtain ⟨hsel, hbound⟩ := ih (step pivot inc dec x) hr
    constructor
    · change (let (y, ok) := wordStep pivot inc dec x
              let (z, k, rest) := selected pivot inc dec n y
              (z, k+1, ok && rest)) = (source pivot inc dec n (step pivot inc dec x), n+1, true)
      rw [heq]
      change (let (z, k, rest) := selected pivot inc dec n (step pivot inc dec x)
              (z, k+1, true && rest)) = _
      rw [hsel]
      rfl
    · exact hbound

#print axioms safe_step
#print axioms loop_ok
end NiyamInputLoop
