-- E1/E4/E6 mathematical execution graph, partition-merge, and bounded streaming model.
-- Uses only Lean 4's built-in Init prelude (no heavy `import Lean`).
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

-- Bounded E4 parallel scheduling, E6 distributed partition-merge replay, O(P)
-- auxiliary state bounds, and negative rejection theorems. Placed in a sibling
-- namespace so existing CI counts on `NiyamExecutionGraph` (26) and
-- `TernaryParallel` (5 propext, 4 axiom-free) remain exact.
namespace NiyamScalableExecution
open NiyamExecutionGraph

-- Maximum admitted graph nodes in bounded host/parallel `.nydag` plans.
-- Mirrors `MAX_NODES = 100_000` in `EXECUTION_GRAPH.md`.
-- Topic: e1 e4 e6 execution graph proofs
def maxNodes : Nat := 100000

-- Maximum admitted directed dependency edges in bounded `.nydag` plans.
-- Mirrors `MAX_EDGES = 500_000` in `EXECUTION_GRAPH.md`.
-- Topic: e1 e4 e6 execution graph proofs
def maxEdges : Nat := 500000

-- Maximum admitted concurrent workers P for bounded E4 parallel execution.
-- Mirrors `MAX_WORKERS = 64` in `EXECUTION_GRAPH.md`.
-- Topic: e1 e4 e6 execution graph proofs
def maxWorkers : Nat := 64

-- Maximum ready-queue node descriptors per worker in E4 parallel scheduling.
-- Topic: e1 e4 e6 execution graph proofs
def maxWorkerQueue : Nat := 1024

-- Maximum bounded backpressure channel depth per worker or peer.
-- Topic: e1 e4 e6 execution graph proofs
def maxChannelDepth : Nat := 64

-- Maximum admitted distributed partitions K in E6 partition-merge batches.
-- Topic: e1 e4 e6 execution graph proofs
def maxPartitions : Nat := 64

-- Maximum payload bytes per distributed partition frame (1 MiB).
-- Topic: e1 e4 e6 execution graph proofs
def maxPartitionPayloadBytes : Nat := 1048576

-- Maximum total in-flight payload bytes across all distributed partitions (64 MiB).
-- Topic: e1 e4 e6 execution graph proofs
def maxTotalPayloadBytes : Nat := maxPartitions * maxPartitionPayloadBytes

-- Maximum idempotent retry attempts per distributed partition before failing closed.
-- Topic: e1 e4 e6 execution graph proofs
def maxRetries : Nat := 3

-- Fixed per-worker auxiliary streaming state budget in bytes.
-- Used by `auxStateBytes` to model O(P) auxiliary state independent of N.
-- Topic: e1 e4 e6 execution graph proofs
def auxSlotBytes : Nat := 64

-- Fixed shared coordination state budget in bytes (atomic minimum and counters).
-- Used by `auxStateBytes`.
-- Topic: e1 e4 e6 execution graph proofs
def auxSharedBytes : Nat := 64

-- Resource envelope configuration checked before admitting an E4/E6 execution plan.
-- Topic: e1 e4 e6 execution graph proofs
structure ExecBounds where
  nodes : Nat
  edges : Nat
  workers : Nat
  queueCap : Nat
  chanDepth : Nat
  partitions : Nat
  payloadBytes : Nat
  retries : Nat

-- Fail-closed resource admission gate enforcing all declared E4/E6 bounds.
-- Called by negative quota-rejection theorems.
-- Topic: e1 e4 e6 execution graph proofs
def admitExecBounds (cfg : ExecBounds) : Bool :=
  decide (0 < cfg.nodes ∧ cfg.nodes ≤ maxNodes ∧
    cfg.edges ≤ maxEdges ∧
    0 < cfg.workers ∧ cfg.workers ≤ maxWorkers ∧
    0 < cfg.queueCap ∧ cfg.queueCap ≤ maxWorkerQueue ∧
    0 < cfg.chanDepth ∧ cfg.chanDepth ≤ maxChannelDepth ∧
    0 < cfg.partitions ∧ cfg.partitions ≤ maxPartitions ∧
    cfg.payloadBytes ≤ maxPartitionPayloadBytes ∧
    cfg.retries ≤ maxRetries)

-- Auxiliary streaming algorithm state in bytes for `workers` workers (O(P), not zero total RSS).
-- Topic: e1 e4 e6 execution graph proofs
def auxStateBytes (workers : Nat) : Nat :=
  workers * auxSlotBytes + auxSharedBytes

-- Proves auxiliary streaming state is strictly bounded by O(P) independent of item count N.
-- Topic: e1 e4 e6 execution graph proofs
theorem auxStateBytes_bounded (workers : Nat) (hw : workers ≤ maxWorkers) :
    auxStateBytes workers ≤ maxWorkers * auxSlotBytes + auxSharedBytes :=
  Nat.add_le_add_right (Nat.mul_le_mul_right auxSlotBytes hw) auxSharedBytes

-- Proves aggregate per-worker ready-queue capacity is strictly bounded.
-- Topic: e1 e4 e6 execution graph proofs
theorem queueCapacity_bounded (workers queueCap : Nat)
    (hw : workers ≤ maxWorkers) (hq : queueCap ≤ maxWorkerQueue) :
    workers * queueCap ≤ maxWorkers * maxWorkerQueue :=
  Nat.mul_le_mul hw hq

-- Proves aggregate in-flight distributed partition payload respects the 64 MiB envelope.
-- Topic: e1 e4 e6 execution graph proofs
theorem partitionPayload_bounded (partitions payloadBytes : Nat)
    (hp : partitions ≤ maxPartitions) (hb : payloadBytes ≤ maxPartitionPayloadBytes) :
    partitions * payloadBytes ≤ maxTotalPayloadBytes :=
  Nat.mul_le_mul hp hb

-- Associative, commutative, idempotent least-witness combinator for Option Nat results.
-- Used by worker-count independence and distributed partition-merge proofs.
-- Topic: e1 e4 e6 execution graph proofs
def optMin (a b : Option Nat) : Option Nat :=
  match a with
  | none => b
  | some x =>
    match b with
    | none => some x
    | some y => some (if x ≤ y then x else y)

-- Proves `none` is a left identity for `optMin`.
-- Topic: e1 e4 e6 execution graph proofs
theorem optMin_none_left (a : Option Nat) : optMin none a = a := rfl

-- Proves `none` is a right identity for `optMin`.
-- Topic: e1 e4 e6 execution graph proofs
theorem optMin_none_right (a : Option Nat) : optMin a none = a := by
  cases a with
  | none => rfl
  | some _ => rfl

-- Proves `optMin` is commutative so worker completion order cannot alter the least witness.
-- Topic: e1 e4 e6 execution graph proofs
theorem optMin_comm (a b : Option Nat) : optMin a b = optMin b a := by
  cases a with
  | none => exact (optMin_none_right b).symm
  | some x =>
    cases b with
    | none => rfl
    | some y =>
      change some (if x ≤ y then x else y) = some (if y ≤ x then y else x)
      by_cases hxy : x ≤ y
      · rw [if_pos hxy]
        by_cases hyx : y ≤ x
        · rw [if_pos hyx]
          exact congrArg some (Nat.le_antisymm hxy hyx)
        · rw [if_neg hyx]
      · have hyx : y ≤ x := Nat.le_of_lt (Nat.lt_of_not_ge hxy)
        rw [if_neg hxy, if_pos hyx]

-- Proves `optMin` is associative so reduction grouping cannot alter the least witness.
-- Topic: e1 e4 e6 execution graph proofs
theorem optMin_assoc (a b c : Option Nat) :
    optMin (optMin a b) c = optMin a (optMin b c) := by
  cases a with
  | none => rfl
  | some x =>
    cases b with
    | none => rfl
    | some y =>
      cases c with
      | none => rfl
      | some z =>
        change some (if (if x ≤ y then x else y) ≤ z then (if x ≤ y then x else y) else z) =
               some (if x ≤ (if y ≤ z then y else z) then x else (if y ≤ z then y else z))
        by_cases hxy : x ≤ y
        · rw [if_pos hxy]
          by_cases hyz : y ≤ z
          · have hxz : x ≤ z := Nat.le_trans hxy hyz
            rw [if_pos hxz, if_pos hyz, if_pos hxy]
          · rw [if_neg hyz]
        · rw [if_neg hxy]
          by_cases hyz : y ≤ z
          · rw [if_pos hyz, if_neg hxy]
          · have hzy : z ≤ y := Nat.le_of_lt (Nat.lt_of_not_ge hyz)
            have hzx : ¬ x ≤ z := fun hxz => hxy (Nat.le_trans hxz hzy)
            rw [if_neg hyz, if_neg hzx]

-- Proves `optMin` is idempotent so duplicate partition replay leaves results unchanged.
-- Topic: e1 e4 e6 execution graph proofs
theorem optMin_idem (a : Option Nat) : optMin a a = a := by
  cases a with
  | none => rfl
  | some x =>
    change some (if x ≤ x then x else x) = some x
    rw [if_pos (Nat.le_refl x)]

-- Sequential first-match scan over `[lo, lo + count)` for an arbitrary decidable predicate `p`.
-- Serves as the deterministic sequential reference oracle.
-- Topic: e1 e4 e6 execution graph proofs
def firstInRange (p : Nat → Bool) (lo : Nat) : Nat → Option Nat
  | 0 => none
  | n + 1 => if p lo then some lo else firstInRange p (lo + 1) n

-- Proves any match returned by `firstInRange p lo count` satisfies `lo <= r`.
-- Called by `firstInRange_split`.
-- Topic: e1 e4 e6 execution graph proofs
theorem firstInRange_ge (p : Nat → Bool) (lo count r : Nat)
    (h : firstInRange p lo count = some r) : lo ≤ r := by
  induction count generalizing lo with
  | zero => cases h
  | succ n ih =>
    unfold firstInRange at h
    by_cases hp : p lo = true
    · rw [if_pos hp] at h
      cases h
      exact Nat.le_refl _
    · rw [if_neg hp] at h
      exact Nat.le_trans (Nat.le_succ lo) (ih (lo + 1) h)

-- Proves splitting `[lo, lo + a + b)` into two adjacent ranges preserves exact first-match output.
-- Called by `evalPartitionedPrefix_eq_seq`.
-- Topic: e1 e4 e6 execution graph proofs
theorem firstInRange_split (p : Nat → Bool) (lo a b : Nat) :
    firstInRange p lo (a + b) =
      optMin (firstInRange p lo a) (firstInRange p (lo + a) b) := by
  induction a generalizing lo with
  | zero =>
    rw [Nat.zero_add, Nat.add_zero]
    rfl
  | succ a ih =>
    rw [Nat.succ_add]
    change (if p lo = true then some lo else firstInRange p (lo + 1) (a + b)) =
      optMin (if p lo = true then some lo else firstInRange p (lo + 1) a)
        (firstInRange p (lo + (a + 1)) b)
    by_cases hp : p lo = true
    · rw [if_pos hp, if_pos hp]
      cases hr : firstInRange p (lo + (a + 1)) b with
      | none => rfl
      | some r =>
        have hge : lo + (a + 1) ≤ r := firstInRange_ge p (lo + (a + 1)) b r hr
        have hle : lo ≤ r := Nat.le_trans (Nat.le_add_right lo (a + 1)) hge
        change some lo = some (if lo ≤ r then lo else r)
        rw [if_pos hle]
    · rw [if_neg hp, if_neg hp, ih (lo + 1)]
      have hshift : lo + (a + 1) = (lo + 1) + a := by
        rw [Nat.add_assoc, Nat.add_comm 1 a]
      rw [hshift]

-- Evaluate one half-open range `[lo, hi)` using `firstInRange`.
-- Called by `evalPartitionedPrefix`.
-- Topic: e1 e4 e6 execution graph proofs
def evalRange (p : Nat → Bool) (lo hi : Nat) : Option Nat :=
  firstInRange p lo (hi - lo)

-- Prefix fold combining the first `k` contiguous worker partitions from `NiyamExecutionGraph.boundary`.
-- Called by `evalPartitioned`.
-- Topic: e1 e4 e6 execution graph proofs
def evalPartitionedPrefix (p : Nat → Bool) (lo count workers : Nat) : Nat → Option Nat
  | 0 => none
  | k + 1 =>
    optMin
      (evalPartitionedPrefix p lo count workers k)
      (evalRange p (boundary lo count workers k) (boundary lo count workers (k + 1)))

-- Full `workers`-way partitioned first-match search over `[lo, lo + count)`.
-- Models deterministic parallel E4 and partitioned E6 search.
-- Topic: e1 e4 e6 execution graph proofs
def evalPartitioned (p : Nat → Bool) (lo count workers : Nat) : Option Nat :=
  evalPartitionedPrefix p lo count workers workers

-- Subtraction split identity for ordered boundaries `a <= b <= c`.
-- Called by `evalPartitionedPrefix_eq_seq`.
-- Topic: e1 e4 e6 execution graph proofs
theorem ordered_sub_split (a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) :
    (b - a) + (c - b) = c - a := by
  have h1 : a + (b - a) = b := Nat.add_sub_of_le hab
  have h2 : b + (c - b) = c := Nat.add_sub_of_le hbc
  have h3 : a + ((b - a) + (c - b)) = c := by
    rw [← Nat.add_assoc, h1, h2]
  have h4 : a + ((b - a) + (c - b)) - a = c - a := congrArg (· - a) h3
  rw [Nat.add_sub_cancel_left] at h4
  exact h4

-- Proves the first `k` worker partitions cover `[lo, boundary lo count workers k)` identically.
-- Called by `evalPartitioned_eq_seq`.
-- Topic: e1 e4 e6 execution graph proofs
theorem evalPartitionedPrefix_eq_seq (p : Nat → Bool) (lo count workers k : Nat)
    (hw : 0 < workers) :
    evalPartitionedPrefix p lo count workers k =
      evalRange p lo (boundary lo count workers k) := by
  induction k with
  | zero =>
    unfold evalPartitionedPrefix evalRange
    rw [boundary_start lo count workers, Nat.sub_self]
    rfl
  | succ k ih =>
    unfold evalPartitionedPrefix
    rw [ih]
    unfold evalRange
    have h0k : lo ≤ boundary lo count workers k := by
      have hmono := boundary_monotone lo count workers 0 k hw (Nat.zero_le k)
      rw [boundary_start lo count workers] at hmono
      exact hmono
    have hkk1 : boundary lo count workers k ≤ boundary lo count workers (k + 1) :=
      boundary_monotone lo count workers k (k + 1) hw (Nat.le_succ k)
    have hsplit := ordered_sub_split lo
      (boundary lo count workers k)
      (boundary lo count workers (k + 1)) h0k hkk1
    rw [← hsplit, firstInRange_split, Nat.add_sub_of_le h0k]

-- Proves `workers`-way partitioned first-match matches the exact sequential reference `firstInRange`.
-- Topic: e1 e4 e6 execution graph proofs
theorem evalPartitioned_eq_seq (p : Nat → Bool) (lo count workers : Nat)
    (hw : 0 < workers) :
    evalPartitioned p lo count workers = firstInRange p lo count := by
  unfold evalPartitioned
  rw [evalPartitionedPrefix_eq_seq p lo count workers workers hw]
  unfold evalRange
  rw [boundary_end lo count workers hw, Nat.add_sub_cancel_left]

-- Proves worker-count independence: any two positive worker counts `w1` and `w2`
-- yield identical first-match results.
-- Topic: e1 e4 e6 execution graph proofs
theorem evalPartitioned_worker_independent (p : Nat → Bool) (lo count w1 w2 : Nat)
    (hw1 : 0 < w1) (hw2 : 0 < w2) :
    evalPartitioned p lo count w1 = evalPartitioned p lo count w2 := by
  rw [evalPartitioned_eq_seq p lo count w1 hw1, evalPartitioned_eq_seq p lo count w2 hw2]

-- Inductive permutation relation over partition result lists for schedule-order invariance.
-- Topic: e1 e4 e6 execution graph proofs
inductive MergePerm : List (Option Nat) → List (Option Nat) → Prop where
  | nil : MergePerm [] []
  | skip (x : Option Nat) {xs ys : List (Option Nat)} : MergePerm xs ys → MergePerm (x :: xs) (x :: ys)
  | swap (x y : Option Nat) (xs : List (Option Nat)) : MergePerm (x :: y :: xs) (y :: x :: xs)
  | trans {xs ys zs : List (Option Nat)} : MergePerm xs ys → MergePerm ys zs → MergePerm xs zs

-- Fold `optMin` over partition results in arbitrary arrival order.
-- Topic: e1 e4 e6 execution graph proofs
def foldOptMin : List (Option Nat) → Option Nat
  | [] => none
  | x :: xs => optMin x (foldOptMin xs)

-- Proves merging partition results in any arrival permutation yields identical output.
-- Topic: e1 e4 e6 execution graph proofs
theorem foldOptMin_perm {xs ys : List (Option Nat)} (h : MergePerm xs ys) :
    foldOptMin xs = foldOptMin ys := by
  induction h with
  | nil => rfl
  | skip x _ ih =>
    unfold foldOptMin
    rw [ih]
  | swap x y rest =>
    change optMin x (optMin y (foldOptMin rest)) = optMin y (optMin x (foldOptMin rest))
    rw [← optMin_assoc, optMin_comm x y, optMin_assoc]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

-- Proves distributed sub-batch merges compose identically to merging all partitions together.
-- Topic: e1 e4 e6 execution graph proofs
theorem foldOptMin_append (xs ys : List (Option Nat)) :
    foldOptMin (xs ++ ys) = optMin (foldOptMin xs) (foldOptMin ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change optMin x (foldOptMin (xs ++ ys)) = optMin (optMin x (foldOptMin xs)) (foldOptMin ys)
    rw [ih, optMin_assoc]

-- Distributed partition receipt binding a partition ID, first-match result, and digest.
-- Used by E6 deterministic replay and conflict/tamper detection theorems.
-- Topic: e1 e4 e6 execution graph proofs
structure PartitionReceipt where
  partId : Nat
  result : Option Nat
  digest : Nat
  deriving DecidableEq

-- Digest check verifying a received partition receipt matches its expected digest.
-- Topic: e1 e4 e6 execution graph proofs
def receiptDigestMatch (expected : Nat → Nat) (r : PartitionReceipt) : Bool :=
  decide (r.digest = expected r.partId)

-- Conflict detector rejecting duplicate partition receipts with differing results or digests.
-- Topic: e1 e4 e6 execution graph proofs
def hasConflict (r1 r2 : PartitionReceipt) : Bool :=
  decide (r1.partId = r2.partId ∧ (r1.result ≠ r2.result ∨ r1.digest ≠ r2.digest))

-- Proves idempotent duplicate replay of an identical distributed receipt preserves the merge.
-- Topic: e1 e4 e6 execution graph proofs
theorem distributed_duplicate_replay_idempotent (r : PartitionReceipt) (acc : Option Nat) :
    optMin r.result (optMin r.result acc) = optMin r.result acc := by
  rw [← optMin_assoc, optMin_idem]

-- Negative rejection theorem: conflicting duplicate partition results are detected fail-closed.
-- Topic: e1 e4 e6 execution graph proofs
theorem distributed_conflict_detected (id d1 d2 : Nat) (r1 r2 : Option Nat) (h : r1 ≠ r2) :
    hasConflict ⟨id, r1, d1⟩ ⟨id, r2, d2⟩ = true := by
  unfold hasConflict
  exact decide_eq_true ⟨rfl, Or.inl h⟩

-- Negative rejection theorem: a forged partition digest is rejected fail-closed.
-- Topic: e1 e4 e6 execution graph proofs
theorem distributed_forged_digest_rejected (expected : Nat → Nat) (r : PartitionReceipt)
    (h : r.digest ≠ expected r.partId) :
    receiptDigestMatch expected r = false := by
  unfold receiptDigestMatch
  exact decide_eq_false h

-- Concrete 2-node directed cycle (`0 -> 1 -> 0`) for negative acyclicity rejection.
-- Topic: e1 e4 e6 execution graph proofs
def cycle2Edge (a b : Nat) : Prop :=
  (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)

-- Negative rejection theorem: no strict rank certificate can exist for a cyclic graph.
-- Topic: e1 e4 e6 execution graph proofs
theorem rejects_cyclic_graph : ¬ ∃ rank, Ranked rank cycle2Edge := by
  intro ⟨rank, hrank⟩
  have p : Path cycle2Edge 0 0 :=
    Path.extend (Path.single (Or.inl ⟨rfl, rfl⟩)) (Or.inr ⟨rfl, rfl⟩)
  exact ranked_acyclic rank cycle2Edge hrank 0 p

-- Concrete single-edge DAG (`0 -> 1`) paired with an inverted forged rank.
-- Topic: e1 e4 e6 execution graph proofs
def simpleEdge (a b : Nat) : Prop := a = 0 ∧ b = 1

-- Forged rank assigning `rank 0 = 1` and `rank 1 = 0`, violating `0 -> 1`.
-- Topic: e1 e4 e6 execution graph proofs
def forgedRank (n : Nat) : Nat := if n = 0 then 1 else 0

-- Negative rejection theorem: forged non-increasing rank certificates fail `Ranked`.
-- Topic: e1 e4 e6 execution graph proofs
theorem rejects_forged_rank : ¬ Ranked forgedRank simpleEdge := by
  intro hrank
  have hlt : forgedRank 0 < forgedRank 1 := hrank 0 1 ⟨rfl, rfl⟩
  exact Nat.not_lt_zero 1 hlt

-- Negative rejection theorem: node counts exceeding `maxNodes` fail closed.
-- Topic: e1 e4 e6 execution graph proofs
theorem rejects_quota_nodes (cfg : ExecBounds) (h : maxNodes < cfg.nodes) :
    admitExecBounds cfg = false := by
  unfold admitExecBounds
  exact decide_eq_false (fun hc => Nat.not_le_of_gt h hc.2.1)

-- Negative rejection theorem: edge counts exceeding `maxEdges` fail closed.
-- Topic: e1 e4 e6 execution graph proofs
theorem rejects_quota_edges (cfg : ExecBounds) (h : maxEdges < cfg.edges) :
    admitExecBounds cfg = false := by
  unfold admitExecBounds
  exact decide_eq_false (fun hc => Nat.not_le_of_gt h hc.2.2.1)

-- Negative rejection theorem: worker counts exceeding `maxWorkers` fail closed.
-- Topic: e1 e4 e6 execution graph proofs
theorem rejects_quota_workers (cfg : ExecBounds) (h : maxWorkers < cfg.workers) :
    admitExecBounds cfg = false := by
  unfold admitExecBounds
  exact decide_eq_false (fun hc => Nat.not_le_of_gt h hc.2.2.2.2.1)

-- Negative rejection theorem: per-worker queue capacity exceeding `maxWorkerQueue` fails closed.
-- Topic: e1 e4 e6 execution graph proofs
theorem rejects_quota_queue (cfg : ExecBounds) (h : maxWorkerQueue < cfg.queueCap) :
    admitExecBounds cfg = false := by
  unfold admitExecBounds
  exact decide_eq_false (fun hc => Nat.not_le_of_gt h hc.2.2.2.2.2.2.1)

-- Negative rejection theorem: partition payload exceeding `maxPartitionPayloadBytes` fails closed.
-- Topic: e1 e4 e6 execution graph proofs
theorem rejects_quota_payload (cfg : ExecBounds) (h : maxPartitionPayloadBytes < cfg.payloadBytes) :
    admitExecBounds cfg = false := by
  unfold admitExecBounds
  exact decide_eq_false (fun hc => Nat.not_le_of_gt h hc.2.2.2.2.2.2.2.2.2.2.2.1)

-- Negative rejection theorem: retry count exceeding `maxRetries` fails closed.
-- Topic: e1 e4 e6 execution graph proofs
theorem rejects_quota_retries (cfg : ExecBounds) (h : maxRetries < cfg.retries) :
    admitExecBounds cfg = false := by
  unfold admitExecBounds
  exact decide_eq_false (fun hc => Nat.not_le_of_gt h hc.2.2.2.2.2.2.2.2.2.2.2.2)

#print axioms auxStateBytes_bounded
#print axioms queueCapacity_bounded
#print axioms partitionPayload_bounded
#print axioms optMin_none_left
#print axioms optMin_none_right
#print axioms optMin_comm
#print axioms optMin_assoc
#print axioms optMin_idem
#print axioms firstInRange_ge
#print axioms firstInRange_split
#print axioms ordered_sub_split
#print axioms evalPartitionedPrefix_eq_seq
#print axioms evalPartitioned_eq_seq
#print axioms evalPartitioned_worker_independent
#print axioms foldOptMin_perm
#print axioms foldOptMin_append
#print axioms distributed_duplicate_replay_idempotent
#print axioms distributed_conflict_detected
#print axioms distributed_forged_digest_rejected
#print axioms rejects_cyclic_graph
#print axioms rejects_forged_rank
#print axioms rejects_quota_nodes
#print axioms rejects_quota_edges
#print axioms rejects_quota_workers
#print axioms rejects_quota_queue
#print axioms rejects_quota_payload
#print axioms rejects_quota_retries
end NiyamScalableExecution
