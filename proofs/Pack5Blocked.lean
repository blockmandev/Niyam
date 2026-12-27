-- AI4 abstract arithmetic and scheduling identities, not an ISA simulation.
namespace Pack5Blocked

def trit (b p : Nat) := b / p % 3
def pack4 (b : Nat) := trit b 1 + 4*trit b 3 + 16*trit b 9 + 64*trit b 27

theorem split_range (b : Nat) (h : b < 243) :
    b % 9 < 9 ∧ b / 9 < 27 ∧ b % 9 + 9*(b/9) = b := by omega

theorem split_digits (b : Nat) :
    trit (b%9) 1 = trit b 1 ∧ trit (b%9) 3 = trit b 3 ∧
    trit (b/9) 1 = trit b 9 ∧ trit (b/9) 3 = trit b 27 ∧
    trit (b/9) 9 = trit b 81 := by
  unfold trit
  omega

theorem packed_range (b : Nat) : pack4 b ≤ 170 := by
  unfold pack4 trit
  omega

theorem packed_reflection (b : Nat) (h : b < 243) :
    pack4 (242-b) + pack4 b = 170 := by
  unfold pack4 trit
  omega

theorem extract_digits (a b c d : Nat) (ha : a < 3) (hb : b < 3)
    (hc : c < 3) (hd : d < 3) :
    (a+4*b+16*c+64*d)%4 = a ∧ (a+4*b+16*c+64*d)/4%4 = b ∧
    (a+4*b+16*c+64*d)/16%4 = c ∧ (a+4*b+16*c+64*d)/64%4 = d := by omega

theorem extract_packed (b : Nat) :
    pack4 b % 4 = trit b 1 ∧ pack4 b / 4 % 4 = trit b 3 ∧
    pack4 b / 16 % 4 = trit b 9 ∧ pack4 b / 64 % 4 = trit b 27 := by
  unfold pack4
  exact extract_digits _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))

-- Full-row blocks of four followed by an exact nonoverlapping tail.
theorem partition4 (r : Nat) : 4*(r/4) ≤ r ∧
    r - 4*(r/4) < 4 ∧ 4*(r/4) + r%4 = r := by omega

theorem row_in_bounds (r block lane : Nat) (hb : block < r/4)
    (hl : lane < 4) : 4*block+lane < r := by omega

-- Masking after a 16-bit shift removes any bits from the next byte.
theorem shifted_byte (a b : Nat) :
    (a+256*b)/4%4 = a/4%4 ∧ (a+256*b)/16%4 = a/16%4 ∧
    (a+256*b)/64%4 = a/64%4 := by omega

def check (b : Nat) : Bool :=
  decide (b%9 + 9*(b/9) = b ∧ b/9 < 27) &&
  decide (pack4 (242-b) + pack4 b = 170) &&
  decide (pack4 b % 4 = trit b 1 ∧ pack4 b / 4 % 4 = trit b 3 ∧
    pack4 b / 16 % 4 = trit b 9 ∧ pack4 b / 64 % 4 = trit b 27) &&
  decide (trit (b%9) 1 = trit b 1 ∧ trit (b%9) 3 = trit b 3 ∧
    trit (b/9) 1 = trit b 9 ∧ trit (b/9) 3 = trit b 27 ∧
    trit (b/9) 9 = trit b 81)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem all_codes : (List.range 243).all check = true := by decide

#print axioms split_range
#print axioms split_digits
#print axioms packed_range
#print axioms packed_reflection
#print axioms extract_digits
#print axioms extract_packed
#print axioms partition4
#print axioms row_in_bounds
#print axioms shifted_byte
#print axioms all_codes
end Pack5Blocked
