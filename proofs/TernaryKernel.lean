-- AI1 abstract packed ternary arithmetic model, not an ISA simulation.
namespace NiyamTernary

def contribution (code : Nat) (x : Int) : Int :=
  (Int.ofNat code - 1) * x

def dot : List (Nat × Int) → Int
  | [] => 0
  | (code,x)::xs => contribution code x + dot xs

def admitted : List (Nat × Int) → Prop
  | [] => True
  | (code,x)::xs => code ≤ 2 ∧ -128 ≤ x ∧ x ≤ 127 ∧ admitted xs

theorem contribution_bound (c : Nat) (x : Int) (hc : c ≤ 2)
    (lo : -128 ≤ x) (hi : x ≤ 127) :
    -128 ≤ contribution c x ∧ contribution c x ≤ 128 := by
  have h : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  rcases h with h|h|h <;> subst c <;> simp [contribution] <;> omega

theorem dot_bound (xs : List (Nat × Int)) (h : admitted xs) :
    -(128 * (↑xs.length : Int)) ≤ dot xs ∧ dot xs ≤ 128 * (↑xs.length : Int) := by
  induction xs with
  | nil => simp [dot]
  | cons p xs ih =>
    rcases p with ⟨c,x⟩
    rcases h with ⟨hc,lo,hi,rest⟩
    have b := contribution_bound c x hc lo hi
    have r := ih rest
    simp [dot]
    omega

theorem dot_append (xs ys : List (Nat × Int)) : dot (xs ++ ys) = dot xs + dot ys := by
  induction xs with
  | nil => simp [dot]
  | cons p xs ih =>
    rcases p with ⟨c,x⟩
    simp [dot, ih, Int.add_assoc]

-- PMADDUBSW receives codes 0..2 and signed i8 values. Its uncorrected
-- two-product sum stays far within the signed 16-bit saturation range.
theorem pair_safe (c d : Nat) (x y : Int) (hc : c ≤ 2) (hd : d ≤ 2)
    (lx : -128 ≤ x) (hx : x ≤ 127) (ly : -128 ≤ y) (hy : y ≤ 127) :
    -512 ≤ Int.ofNat c*x + Int.ofNat d*y ∧
    Int.ofNat c*x + Int.ofNat d*y ≤ 508 := by
  have h1 : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  have h2 : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases h1 with h|h|h <;> subst c <;>
    rcases h2 with h|h|h <;> subst d <;> simp <;> omega

theorem pair_correction (c d : Nat) (x y : Int) :
    Int.ofNat c*x + Int.ofNat d*y - (x+y) =
    contribution c x + contribution d y := by
  simp [contribution, Int.sub_mul]
  omega

theorem corrected_pair_bound (c d : Nat) (x y : Int) (hc : c ≤ 2) (hd : d ≤ 2)
    (lx : -128 ≤ x) (hx : x ≤ 127) (ly : -128 ≤ y) (hy : y ≤ 127) :
    -256 ≤ contribution c x + contribution d y ∧ contribution c x + contribution d y ≤ 256 := by
  have a := contribution_bound c x hc lx hx
  have b := contribution_bound d y hd ly hy
  omega

theorem row_word_safe (xs : List (Nat × Int)) (h : admitted xs) (n : xs.length ≤ 8192) :
    -2147483648 ≤ dot xs ∧ dot xs ≤ 2147483647 := by
  have a := dot_bound xs h
  omega

-- Four planes in a 128-column tile have a unique in-range column.
theorem tiled_column (p j : Nat) (hp : p < 4) (hj : j < 32) :
    p*32+j < 128 := by omega

#print axioms contribution_bound
#print axioms dot_bound
#print axioms dot_append
#print axioms pair_safe
#print axioms pair_correction
#print axioms corrected_pair_bound
#print axioms row_word_safe
#print axioms tiled_column
end NiyamTernary
