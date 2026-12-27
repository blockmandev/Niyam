-- AI5 abstract sparse-format and arithmetic laws, not x86 semantics.
namespace SparseTernary

def occupancy (base : Nat) : List Nat → List Bool
  | [] => []
  | b::bs => (if b = base then false else true) :: occupancy base bs

def payload (base : Nat) : List Nat → List Nat
  | [] => []
  | b::bs => if b = base then payload base bs else b::payload base bs

def expand (base : Nat) : List Bool → List Nat → Option (List Nat)
  | [], [] => some []
  | [], _::_ => none
  | false::ms, ps => (expand base ms ps).map (base::·)
  | true::_, [] => none
  | true::ms, p::ps => (expand base ms ps).map (p::·)

theorem group_roundtrip (base : Nat) (xs : List Nat) :
    expand base (occupancy base xs) (payload base xs) = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x = base
    · subst x
      simp [occupancy, payload, expand, ih]
    · simp [occupancy, payload, expand, h, ih]

def raw (c : Nat) (x : Int) : Int := (Int.ofNat c - 1) * x

def dot : List (Nat × Int) → Int
  | [] => 0
  | (c,x)::xs => raw c x + dot xs

def skipZero : List (Nat × Int) → List (Nat × Int)
  | [] => []
  | (c,x)::xs => if c = 1 then skipZero xs else (c,x)::skipZero xs

theorem zero_term (x : Int) : raw 1 x = 0 := by
  simp [raw]

theorem skip_preserves_dot (xs : List (Nat × Int)) :
    dot (skipZero xs) = dot xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rcases a with ⟨c,x⟩
    by_cases h : c = 1
    · subst c; simp [skipZero, dot, zero_term, ih]
    · simp [skipZero, dot, h, ih]

def signCode (s : Nat) := if s = 0 then 0 else 2

def signs : List Nat → List Nat
  | [] => []
  | c::cs => if c=1 then signs cs else (if c=0 then 0 else 1)::signs cs

def expandSigns : List Bool → List Nat → Option (List Nat)
  | [], [] => some []
  | [], _::_ => none
  | false::ms, ss => (expandSigns ms ss).map (1::·)
  | true::_, [] => none
  | true::ms, s::ss => (expandSigns ms ss).map (signCode s::·)

def valid : List Nat → Prop
  | [] => True
  | c::cs => c ≤ 2 ∧ valid cs

theorem sign_roundtrip (xs : List Nat) (h : valid xs) :
    expandSigns (occupancy 1 xs) (signs xs) = some xs := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    rcases h with ⟨hc, hcs⟩
    have tail := ih hcs
    have cases : c=0 ∨ c=1 ∨ c=2 := by omega
    rcases cases with h|h|h <;> subst c <;> simp [occupancy,signs,expandSigns,signCode,tail]

theorem positive_negative (c : Nat) (x : Int) (hc : c ≤ 2) :
    (if c=2 then x else 0) - (if c=0 then x else 0) = raw c x := by
  have cases : c=0 ∨ c=1 ∨ c=2 := by omega
  rcases cases with h|h|h <;> subst c <;> simp [raw] <;> omega

theorem group_payload_bound (n : Nat) (h : n ≤ 64) : 8+n ≤ 72 := by omega
theorem sign_payload_bound (n : Nat) (h : n ≤ 64) : 8+(n+7)/8 ≤ 16 := by omega
theorem zero_code : 1+3+9+27+81=121 := by decide

def zeroCheck (b : Nat) : Bool :=
  decide ((b = 121) ↔
    b%3=1 ∧ b/3%3=1 ∧ b/9%3=1 ∧ b/27%3=1 ∧ b/81%3=1)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem zero_code_unique : (List.range 243).all zeroCheck = true := by decide

#print axioms zero_code_unique
#print axioms group_roundtrip
#print axioms zero_term
#print axioms skip_preserves_dot
#print axioms sign_roundtrip
#print axioms positive_negative
#print axioms group_payload_bound
#print axioms sign_payload_bound
#print axioms zero_code
end SparseTernary
