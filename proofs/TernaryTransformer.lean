import Std

namespace TernaryTransformer

-- An append-only cache stores each token in [p*d,(p+1)*d).
-- Nat arithmetic models payload offsets, not actual pointers or FP kernels.
def offset (p d : Nat) : Nat := p*d

theorem next_within_capacity (p cap d : Nat) (h : p < cap) :
    offset (p+1) d ≤ offset cap d :=
  Nat.mul_le_mul_right d (Nat.succ_le_of_lt h)

theorem previous_before_append (t p d i : Nat) (ht : t < p) (hi : i < d) :
    offset t d + i < offset p d := by
  have h : offset t d + i < offset (t+1) d := by
    unfold offset
    rw [Nat.succ_mul]
    exact Nat.add_lt_add_left hi _
  exact Nat.lt_of_lt_of_le h (next_within_capacity t p d ht)

theorem current_index_bounded (p cap d i : Nat) (hp : p < cap) (hi : i < d) :
    offset p d + i < offset cap d :=
  previous_before_append p cap d i hp hi

def append (p d : Nat) (old row : Nat → Int) (i : Nat) : Int :=
  if offset p d ≤ i ∧ i < offset (p+1) d then row (i-offset p d) else old i

theorem append_preserves_prefix (t p d i : Nat) (ht : t < p) (hi : i < d)
    (old row : Nat → Int) :
    append p d old row (offset t d + i) = old (offset t d + i) := by
  have h := previous_before_append t p d i ht hi
  have hn : ¬ (offset p d ≤ offset t d + i ∧ offset t d + i < offset (p+1) d) :=
    fun h' => Nat.not_le_of_lt h h'.1
  simp [append, hn]

theorem append_reads_current (p d i : Nat) (hi : i < d) (old row : Nat → Int) :
    append p d old row (offset p d+i) = row i := by
  have hlo : offset p d ≤ offset p d+i := Nat.le_add_right _ _
  have hhi : offset p d+i < offset (p+1) d := by
    unfold offset
    rw [Nat.succ_mul]
    exact Nat.add_lt_add_left hi _
  simp [append, hlo, hhi, Nat.add_sub_cancel_left]

-- A deterministic fold over the visible prefix cannot consult future entries.
def prefixFold (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => prefixFold f n + f n

theorem causal_prefix (f g : Nat → Int) (n : Nat)
    (h : ∀ i, i < n → f i = g i) : prefixFold f n = prefixFold g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prefixFold, prefixFold, ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n))), h n (Nat.lt_succ_self n)]

-- Two f32 cache planes, each cap*d entries of four bytes.
theorem kv_payload_bound (cap d : Nat) (hc : cap ≤ 256) (hd : d ≤ 1024) :
    8 * (cap*d) ≤ 2097152 :=
  Nat.mul_le_mul_left 8 (Nat.mul_le_mul hc hd)

#print axioms next_within_capacity
#print axioms previous_before_append
#print axioms current_index_bounded
#print axioms append_preserves_prefix
#print axioms append_reads_current
#print axioms causal_prefix
#print axioms kv_payload_bound
end TernaryTransformer
