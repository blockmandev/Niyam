import Std

namespace TernaryModel

-- Logical payload accounting only; Rust allocations and f32 arithmetic
-- are outside this abstract model.
def floatKV (d ctx layers : Nat) : Nat := layers * ctx * (8*d)
def int8KV (d ctx layers : Nat) : Nat := layers * ctx * (2*d+8)

theorem quantized_smaller (d ctx layers : Nat) (hd : 8 ≤ d) :
    int8KV d ctx layers ≤ floatKV d ctx layers := by
  unfold int8KV floatKV
  apply Nat.mul_le_mul_left
  omega

theorem quantized_threefold (d ctx layers : Nat) (hd : 12 ≤ d) :
    3 * int8KV d ctx layers ≤ floatKV d ctx layers := by
  have h : (2*d+8)*3 ≤ 8*d := by omega
  unfold int8KV floatKV
  rw [Nat.mul_comm 3, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ h

theorem quantized_payload_bound (d ctx layers : Nat)
    (hd : d ≤ 1024) (hc : ctx ≤ 256) (hl : layers ≤ 8) :
    int8KV d ctx layers ≤ 4210688 := by
  unfold int8KV
  exact Nat.mul_le_mul (Nat.mul_le_mul hl hc)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hd) 8)

-- Token ID mapping for a literal byte vocabulary, plus BOS=256 EOS=257.
theorem byte_id_valid (b : Nat) (hb : b < 256) : b < 258 :=
  Nat.lt_trans hb (by decide)

theorem special_distinct : (256 : Nat) ≠ 257 := by decide

-- BOS plus prompt plus all but the final generated token are processed.
theorem generation_bound (prompt count ctx i : Nat)
    (h : prompt+count ≤ ctx) (hi : i < count) :
    1+prompt+i ≤ ctx := by omega

-- Exact sequential section consumption: every successful read of size n
-- stays inside the declared payload. Reaching the end excludes extra bytes.
theorem section_bound (off n total : Nat) (h : off+n ≤ total) (i : Nat)
    (hi : i < n) : off+i < total :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi off) h

theorem no_trailing (off expected actual : Nat)
    (h : off = expected) (eof : off = actual) : actual = expected :=
  eof.symm.trans h

-- A successful multi-layer step advances every layer once. On a failed
-- step the coordinator is not eligible for another invocation.
def aligned (p : Nat) (positions : List Nat) : Prop :=
  ∀ x, x ∈ positions → x = p

theorem advance_aligned (p : Nat) (xs : List Nat) (h : aligned p xs) :
    aligned (p+1) (xs.map (·+1)) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  rw [h y hy]

def mayStep (poisoned : Bool) (pos ctx : Nat) : Prop := poisoned = false ∧ pos < ctx

theorem poisoned_rejected (pos ctx : Nat) : ¬ mayStep true pos ctx :=
  fun h => Bool.noConfusion h.1

#print axioms quantized_smaller
#print axioms quantized_threefold
#print axioms quantized_payload_bound
#print axioms byte_id_valid
#print axioms special_distinct
#print axioms generation_bound
#print axioms section_bound
#print axioms no_trailing
#print axioms advance_aligned
#print axioms poisoned_rejected
end TernaryModel
