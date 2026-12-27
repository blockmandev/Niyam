-- AI3 arithmetic model; not a proof of the Rust code or x86 instruction bytes.
namespace Pack5SIMD

def digit (b p : Nat) : Nat := b / p % 3

def reflected (b : Nat) : Nat := if b ≤ 122 then b else 242 - b

theorem code_range (b : Nat) (h : b < 243) : reflected b < 128 := by
  unfold reflected
  split <;> omega

theorem reflection (b : Nat) (h : b < 243) :
    digit (242-b) 1 + digit b 1 = 2 ∧
    digit (242-b) 3 + digit b 3 = 2 ∧
    digit (242-b) 9 + digit b 9 = 2 ∧
    digit (242-b) 27 + digit b 27 = 2 ∧
    digit (242-b) 81 + digit b 81 = 2 := by
  unfold digit
  omega

theorem fifth_threshold (b : Nat) (h : b < 243) :
    digit b 81 = (if 80 < b then 1 else 0) + (if 161 < b then 1 else 0) := by
  unfold digit
  split <;> split <;> omega

theorem pack5_inverse (b : Nat) (h : b < 243) :
    digit b 1 + 3 * digit b 3 + 9 * digit b 9 +
    27 * digit b 27 + 81 * digit b 81 = b := by
  unfold digit
  omega

theorem four_code_bytes (b : Nat) :
    digit b 1 + 256*digit b 3 + 65536*digit b 9 + 16777216*digit b 27 < 2147483648 := by
  unfold digit
  omega

def raw (c : Nat) (x : Int) : Int := Int.ofNat c * x

theorem raw_bound (c : Nat) (x : Int) (hc : c ≤ 2)
    (lo : -128 ≤ x) (hi : x ≤ 127) : -256 ≤ raw c x ∧ raw c x ≤ 254 := by
  have h : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  rcases h with h|h|h <;> subst c <;> simp [raw] <;> omega

theorem correction (c d e f g : Nat) (a b x y z : Int) :
    (raw c a + raw d b + raw e x + raw f y + raw g z) - (a+b+x+y+z) =
    (Int.ofNat c-1)*a + (Int.ofNat d-1)*b + (Int.ofNat e-1)*x +
    (Int.ofNat f-1)*y + (Int.ofNat g-1)*z := by
  simp [raw, Int.sub_mul]
  omega

theorem padded_row_bound (n : Nat) (h : n ≤ 8192) :
    256 * (5 * ((n+4)/5)) + 128*n < 2147483648 := by omega

theorem tail_mask_width (n : Nat) (h : n < 64) : n + 1 ≤ 64 := by omega

-- Independent closed finite-domain check; kernel reduction, not native_decide.
def finiteCheck (b : Nat) : Bool :=
  decide (reflected b < 128) &&
  decide (digit b 1 + 3*digit b 3 + 9*digit b 9 + 27*digit b 27 + 81*digit b 81 = b) &&
  decide (digit b 81 = (if 80 < b then 1 else 0) + (if 161 < b then 1 else 0)) &&
  [1,3,9,27,81].all (fun p => decide (digit (242-b) p + digit b p = 2))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem full_code_domain : (List.range 243).all finiteCheck = true := by decide

#print axioms full_code_domain

#print axioms code_range
#print axioms reflection
#print axioms fifth_threshold
#print axioms pack5_inverse
#print axioms four_code_bytes
#print axioms raw_bound
#print axioms correction
#print axioms padded_row_bound
#print axioms tail_mask_width
end Pack5SIMD
