import Lean

namespace NiyamExecutionGraph

-- Independent rank certificate: every dependency must strictly increase rank.
-- The Rust implementation additionally checks a full permutation of nodes.
def Ranked (rank : Nat → Nat) (edge : Nat → Nat → Prop) : Prop :=
  ∀ a b, edge a b → rank a < rank b

inductive Path (edge : Nat → Nat → Prop) : Nat → Nat → Prop where
  | single : edge a b → Path edge a b
  | extend : Path edge a b → edge b c → Path edge a c

theorem path_increases (rank : Nat → Nat) (edge : Nat → Nat → Prop)
    (h : Ranked rank edge) (a b : Nat) (p : Path edge a b) :
    rank a < rank b := by
  induction p with
  | single e => exact h _ _ e
  | extend _ e ih => exact Nat.lt_trans ih (h _ _ e)

theorem ranked_acyclic (rank : Nat → Nat) (edge : Nat → Nat → Prop)
    (h : Ranked rank edge) (a : Nat) : ¬ Path edge a a := by
  intro p
  exact Nat.lt_irrefl _ (path_increases rank edge h a a p)

-- A completed prefix is represented by a rank cut; such a cut cannot
-- contain a dependent node without also containing its predecessor.
theorem prefix_dependency (rank : Nat → Nat) (edge : Nat → Nat → Prop)
    (h : Ranked rank edge) (cut a b : Nat) (e : edge a b)
    (hb : rank b < cut) : rank a < cut :=
  Nat.lt_trans (h a b e) hb

-- Half-open static partitions mirror the integer arithmetic in Rust.
def boundary (lo count workers i : Nat) := lo + count*i/workers

theorem boundary_start (lo count workers : Nat) :
    boundary lo count workers 0 = lo := by simp [boundary]

theorem boundary_end (lo count workers : Nat) (hw : 0 < workers) :
    boundary lo count workers workers = lo+count := by
  unfold boundary
  rw [Nat.mul_comm count workers, Nat.mul_div_cancel_left count hw]

theorem boundary_monotone (lo count workers i j : Nat)
    (hw : 0 < workers) (h : i ≤ j) :
    boundary lo count workers i ≤ boundary lo count workers j := by
  unfold boundary
  apply Nat.add_le_add_left
  have hb := (Nat.div_lt_iff_lt_mul hw).1 (Nat.lt_succ_self (count*j/workers))
  have hh := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left count h) hb
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hw).2 hh)

theorem partition_disjoint (lo count workers i j x : Nat)
    (hw : 0 < workers) (hij : i < j)
    (hx : x < boundary lo count workers (i+1)) :
    x < boundary lo count workers j :=
  Nat.lt_of_lt_of_le hx
    (boundary_monotone lo count workers (i+1) j hw hij)

theorem partition_in_bounds (lo count workers i x : Nat)
    (hw : 0 < workers) (hi : i < workers)
    (h1 : boundary lo count workers i ≤ x)
    (h2 : x < boundary lo count workers (i+1)) :
    lo ≤ x ∧ x < lo+count := by
  constructor
  · rw [← boundary_start lo count workers]
    exact Nat.le_trans (boundary_monotone lo count workers 0 i hw (Nat.zero_le i)) h1
  · rw [← boundary_end lo count workers hw]
    exact partition_disjoint lo count workers i workers x hw hi h2

-- Every root belongs to an interval; no holes and no overlaps.
theorem prefix_cover (lo count workers k x : Nat)
    (hl : lo ≤ x) (hx : x < boundary lo count workers k) :
    ∃ i, i < k ∧ boundary lo count workers i ≤ x ∧
      x < boundary lo count workers (i+1) := by
  induction k with
  | zero =>
    rw [boundary_start] at hx
    exact False.elim (Nat.not_lt_of_ge hl hx)
  | succ k ih =>
    by_cases h : x < boundary lo count workers k
    · obtain ⟨i,hi,ha,hb⟩ := ih h
      exact ⟨i,Nat.lt_succ_of_lt hi,ha,hb⟩
    · exact ⟨k,Nat.lt_succ_self k,Nat.le_of_not_gt h,hx⟩

theorem partition_cover (lo count workers x : Nat) (hw : 0 < workers)
    (hl : lo ≤ x) (hx : x < lo+count) :
    ∃ i, i < workers ∧ boundary lo count workers i ≤ x ∧
      x < boundary lo count workers (i+1) := by
  apply prefix_cover lo count workers workers x hl
  rw [boundary_end lo count workers hw]
  exact hx

-- Minimum reduction is independent of grouping/order. UINT64_MAX is the
-- sentinel and is outside the admitted root domain.
theorem reduce_comm (a b : Nat) : min a b = min b a := Nat.min_comm a b
theorem reduce_assoc (a b c : Nat) :
    min (min a b) c = min a (min b c) := Nat.min_assoc a b c

def Least (p : Nat → Prop) (n : Nat) : Prop :=
  p n ∧ ∀ x, p x → n ≤ x

theorem least_unique (p : Nat → Prop) (a b : Nat)
    (ha : Least p a) (hb : Least p b) : a=b :=
  Nat.le_antisymm (ha.2 b hb.1) (hb.2 a ha.1)

theorem merge_least (p q : Nat → Prop) (a b : Nat)
    (ha : Least p a) (hb : Least q b) :
    Least (fun x => p x ∨ q x) (min a b) := by
  by_cases h : a ≤ b
  · rw [Nat.min_eq_left h]
    refine ⟨Or.inl ha.1,?_⟩
    intro x hx
    cases hx with
    | inl hp => exact ha.2 x hp
    | inr hq => exact Nat.le_trans h (hb.2 x hq)
  · have h' := Nat.le_of_lt (Nat.lt_of_not_ge h)
    rw [Nat.min_eq_right h']
    refine ⟨Or.inr hb.1,?_⟩
    intro x hx
    cases hx with
    | inl hp => exact Nat.le_trans h' (ha.2 x hp)
    | inr hq => exact hb.2 x hq

-- The modeled fixed per-worker state bound is independent of item count.
theorem worker_slots_bound (workers slot : Nat) (h : workers ≤ 64) :
    workers*slot ≤ 64*slot := Nat.mul_le_mul_right slot h

-- When the shared minimum is a true witness, pruning larger candidates
-- cannot drop a candidate that would beat it.
theorem prune_safe (best candidate : Nat) (h : best ≤ candidate) :
    ¬ candidate < best := Nat.not_lt_of_ge h

theorem square_fits (n : Nat) (h : n ≤ 4294967295) :
    n*n < 18446744073709551616 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul h h) (by decide)

-- Small finite certificates checked by kernel reduction, then lifted to
-- every Nat using modular reduction and the LCM of the three factors.
theorem residue9 (r : Fin 9) :
    (r.val*r.val)%9=0 → r.val%3=0 := by
  have h : ∀ x : Fin 9, (x.val*x.val)%9=0 → x.val%3=0 := by decide
  exact h r

theorem residue11 (r : Fin 11) :
    (r.val*r.val)%11=0 → r.val=0 := by
  have h : ∀ x : Fin 11, (x.val*x.val)%11=0 → x.val=0 := by decide
  exact h r

theorem residue101 (r : Fin 101) :
    (r.val*r.val)%101=0 → r.val=0 := by
  have h : ∀ x : Fin 101, (x.val*x.val)%101=0 → x.val=0 := by decide
  exact h r

theorem square_divisibility_9999 (n : Nat) :
    (n*n)%9999=0 ↔ n%3333=0 := by
  constructor
  · intro h
    have hd := Nat.dvd_iff_mod_eq_zero.mpr h
    have h9 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (show 9 ∣ 9999 by decide) hd)
    have h11 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (show 11 ∣ 9999 by decide) hd)
    have h101 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (show 101 ∣ 9999 by decide) hd)
    rw [Nat.mul_mod] at h9 h11 h101
    have r9 := residue9 ⟨n%9,Nat.mod_lt n (by decide)⟩ h9
    change (n%9)%3=0 at r9
    rw [Nat.mod_mod_of_dvd n (show 3 ∣ 9 by decide)] at r9
    have r11 := residue11 ⟨n%11,Nat.mod_lt n (by decide)⟩ h11
    have r101 := residue101 ⟨n%101,Nat.mod_lt n (by decide)⟩ h101
    have hl := Nat.lcm_dvd (Nat.lcm_dvd (Nat.dvd_iff_mod_eq_zero.mpr r9)
      (Nat.dvd_iff_mod_eq_zero.mpr r11)) (Nat.dvd_iff_mod_eq_zero.mpr r101)
    have he : Nat.lcm (Nat.lcm 3 11) 101 = 3333 := by decide
    rw [he] at hl
    exact Nat.mod_eq_zero_of_dvd hl
  · intro h
    have hd := Nat.dvd_iff_mod_eq_zero.mpr h
    exact Nat.mod_eq_zero_of_dvd
      (Nat.dvd_trans (show 9999 ∣ 3333*3333 by decide) (Nat.mul_dvd_mul hd hd))

-- ceil(lo/3333)*3333 expressed without overflowing the admitted domain.
def firstMultiple (lo : Nat) := (lo+3332)/3333*3333

theorem first_multiple_ge (lo : Nat) : lo ≤ firstMultiple lo := by
  unfold firstMultiple
  let q := (lo+3332)/3333
  change lo ≤ q*3333
  by_cases h : lo ≤ q*3333
  · exact h
  · have hlt := Nat.lt_of_not_ge h
    have he : (q+1)*3333 = q*3333+3333 := Nat.succ_mul q 3333
    have hb : (q+1)*3333 ≤ lo+3332 := by
      rw [he]
      have hh := Nat.add_le_add_right hlt 3332
      exact hh
    have hc := (Nat.le_div_iff_mul_le (by decide : 0 < 3333)).2 hb
    exact False.elim (Nat.not_succ_le_self _ hc)

theorem first_multiple_valid (lo : Nat) : firstMultiple lo %3333=0 :=
  Nat.mul_mod_left _ _

theorem first_multiple_minimal (lo n : Nat) (hlo : lo ≤ n)
    (hn : n%3333=0) : firstMultiple lo ≤ n := by
  unfold firstMultiple
  have he : n/3333*3333=n := Nat.div_mul_cancel (Nat.dvd_iff_mod_eq_zero.mpr hn)
  have hlt : lo+3332 < (n/3333+1)*3333 := by
    rw [Nat.succ_mul,he]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right hlo 3332)
      (Nat.add_lt_add_left (by decide : 3332 < 3333) n)
  have hb := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by decide : 0 < 3333)).2 hlt)
  exact he ▸ Nat.mul_le_mul_right 3333 hb

theorem symbolic_first (lo hi : Nat) (h : firstMultiple lo ≤ hi) :
    lo ≤ firstMultiple lo ∧ firstMultiple lo ≤ hi ∧
    (firstMultiple lo * firstMultiple lo)%9999=0 ∧
    ∀ n, lo ≤ n → (n*n)%9999=0 → firstMultiple lo ≤ n := by
  refine ⟨first_multiple_ge lo,h,(square_divisibility_9999 _).2 (first_multiple_valid lo),?_⟩
  intro n hn hm
  exact first_multiple_minimal lo n hn ((square_divisibility_9999 n).1 hm)

theorem symbolic_none (lo hi : Nat) (h : hi < firstMultiple lo) :
    ∀ n, lo ≤ n → n ≤ hi → (n*n)%9999 ≠ 0 := by
  intro n hlo hhi hmatch
  have hm := first_multiple_minimal lo n hlo ((square_divisibility_9999 n).1 hmatch)
  exact Nat.not_le_of_gt h (Nat.le_trans hm hhi)

#print axioms path_increases
#print axioms ranked_acyclic
#print axioms prefix_dependency
#print axioms boundary_start
#print axioms boundary_end
#print axioms boundary_monotone
#print axioms partition_disjoint
#print axioms partition_in_bounds
#print axioms prefix_cover
#print axioms partition_cover
#print axioms reduce_comm
#print axioms reduce_assoc
#print axioms least_unique
#print axioms merge_least
#print axioms worker_slots_bound
#print axioms prune_safe
#print axioms square_fits
#print axioms residue9
#print axioms residue11
#print axioms residue101
#print axioms square_divisibility_9999
#print axioms first_multiple_ge
#print axioms first_multiple_valid
#print axioms first_multiple_minimal
#print axioms symbolic_first
#print axioms symbolic_none
end NiyamExecutionGraph
