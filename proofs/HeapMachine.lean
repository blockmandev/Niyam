-- M8.7: a single dynamic Linux mmap lease, one initialized U64 word,
-- matched munmap and explicit error exits. The kernel/CPU ABI is trusted.
namespace NiyamHeapMachine
def wordLimit : Nat := 18446744073709551616
def errorFloor : Nat := 18446744073709547521
def maxWords : Nat := 1048576
def words (n : Nat) := n+1
def bytes (n : Nat) := 8*words n
def offset (n : Nat) := 8*n

structure Region where
  base : Nat
  count : Nat
  owner : Nat
  last : Option Nat
  deriving Repr
abbrev Heap := Option Region

inductive Outcome where
  | success (value : Nat)
  | allocError
  | releaseError
  deriving Repr, DecidableEq

-- A successful mmap provides an aligned, exclusive mapping of at least
-- the requested extent. Raw Linux negative errno words are never pointers.
def Mapping (n base : Nat) : Prop :=
  n < maxWords ∧ base < errorFloor ∧ base%8=0 ∧ base+bytes n<wordLimit
instance (n base : Nat) : Decidable (Mapping n base) := by unfold Mapping; infer_instance

def allocate (n raw : Nat) : Option Heap :=
  if errorFloor≤raw then some none else
  if Mapping n raw then some (some ⟨raw,words n,0,none⟩) else none

def transfer (h : Heap) (old fresh : Nat) : Option Heap :=
  match h with
  | none => none
  | some r => if r.owner=old ∧ old≠fresh then some (some {r with owner:=fresh}) else none

def valid (r : Region) (i : Nat) : Prop :=
  i+1=r.count ∧ r.base%8=0 ∧ r.base+8*r.count<wordLimit
instance (r : Region) (i : Nat) : Decidable (valid r i) := by unfold valid; infer_instance

def write (h : Heap) (old fresh i value : Nat) : Option Heap :=
  match h with
  | none => none
  | some r => if r.owner=old ∧ old≠fresh ∧ valid r i ∧ value<wordLimit then
      some (some {r with owner:=fresh,last:=some value}) else none

def read (h : Heap) (owner i : Nat) : Option Nat :=
  match h with
  | none => none
  | some r => if r.owner=owner ∧ valid r i then do
      let v ← r.last
      if v<wordLimit then some v else none
    else none

-- A failed munmap is conservatively modeled as retaining the live
-- lease. Process exit is a trusted OS boundary, not a proven free.
def release (h : Heap) (owner raw : Nat) : Option (Bool × Heap) :=
  match h with
  | none => none
  | some r => if r.owner=owner then
      if raw=0 then some (true,none) else some (false,some r)
    else none

def run (n k mmapRaw munmapRaw : Nat) : Option (Outcome × Heap) := do
  let h ← allocate n mmapRaw
  match h with
  | none => some (Outcome.allocError,none)
  | some _ => do
    let h₁ ← transfer h 0 1
    let h₂ ← write h₁ 1 2 n (n+k)
    let v ← read h₂ 2 n
    let (ok,final) ← release h₂ 2 munmapRaw
    if ok then some (Outcome.success v,final) else some (Outcome.releaseError,final)

theorem size_ok (n : Nat) (h : n<maxWords) :
    8≤bytes n ∧ bytes n≤8388608 := by
  constructor
  · exact Nat.mul_le_mul_left 8 (Nat.succ_le_succ (Nat.zero_le n))
  · exact Nat.mul_le_mul_left 8 h

theorem last_bounds (n base : Nat) (h : Mapping n base) :
    base≤base+offset n ∧ base+offset n+8=base+bytes n ∧
    base+offset n+8<wordLimit := by
  have he : base+offset n+8=base+bytes n := by
    unfold offset bytes words
    rw [Nat.mul_succ,Nat.add_assoc]
  exact ⟨Nat.le_add_right _ _,he,he.symm ▸ h.2.2.2⟩

theorem valid_last (n base owner : Nat) (v : Option Nat) (h : Mapping n base) :
    valid ⟨base,words n,owner,v⟩ n := ⟨rfl,h.2.2.1,h.2.2.2⟩

theorem access_bounds (r : Region) (i : Nat) (h : valid r i) :
    r.base≤r.base+8*i ∧ r.base+8*i+8≤r.base+8*r.count ∧
    r.base+8*i+8<wordLimit ∧ r.base%8=0 := by
  have he : r.base+8*i+8=r.base+8*r.count := by
    rw [← h.1,Nat.mul_succ,Nat.add_assoc]
  exact ⟨Nat.le_add_right _ _,he ▸ Nat.le_refl _,he.symm ▸ h.2.2,h.2.1⟩

theorem allocation_error (n k m u : Nat) (h : errorFloor≤m) :
    run n k m u=some (Outcome.allocError,none) := by
  unfold run allocate
  rw [if_pos h]
  rfl

theorem allocation_ok (n base : Nat) (h : Mapping n base) :
    allocate n base=some (some ⟨base,words n,0,none⟩) := by
  unfold allocate
  rw [if_neg (Nat.not_le_of_gt h.2.1),if_pos h]

theorem transfer_ok (r : Region) (old fresh : Nat) (ho : r.owner=old) (hf : old≠fresh) :
    transfer (some r) old fresh=some (some {r with owner:=fresh}) := by
  change (if r.owner=old ∧ old≠fresh then some (some {r with owner:=fresh}) else none)=_
  rw [if_pos ⟨ho,hf⟩]

theorem transfer_revokes (r : Region) (old fresh : Nat) (hf : old≠fresh) :
    transfer (some {r with owner:=fresh}) old (fresh+1)=none := by
  change (if fresh=old ∧ old≠fresh+1 then some _ else none)=_
  rw [if_neg (fun h => hf h.1.symm)]

theorem write_ok (n k base : Nat) (h : Mapping n base) (hw : n+k<wordLimit) :
    write (some ⟨base,words n,1,none⟩) 1 2 n (n+k)=
      some (some ⟨base,words n,2,some (n+k)⟩) := by
  change (if 1=1 ∧ 1≠2 ∧ valid ⟨base,words n,1,none⟩ n ∧ n+k<wordLimit then some _ else none)=_
  rw [if_pos ⟨rfl,by decide,valid_last n base 1 none h,hw⟩]

theorem read_ok (n k base : Nat) (h : Mapping n base) (hw : n+k<wordLimit) :
    read (some ⟨base,words n,2,some (n+k)⟩) 2 n=some (n+k) := by
  change (if 2=2 ∧ valid ⟨base,words n,2,some (n+k)⟩ n then
    if n+k<wordLimit then some (n+k) else none else none)=_
  rw [if_pos ⟨rfl,valid_last n base 2 (some (n+k)) h⟩,if_pos hw]

theorem write_safe (r : Region) (old fresh i v : Nat) (out : Heap)
    (h : write (some r) old fresh i v=some out) :
    r.owner=old ∧ old≠fresh ∧ valid r i ∧ v<wordLimit ∧
    r.base+8*i+8≤r.base+8*r.count := by
  change (if r.owner=old ∧ old≠fresh ∧ valid r i ∧ v<wordLimit then some _ else none)=_ at h
  by_cases hh : r.owner=old ∧ old≠fresh ∧ valid r i ∧ v<wordLimit
  · exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2,(access_bounds r i hh.2.2.1).2.1⟩
  · rw [if_neg hh] at h; contradiction

theorem read_safe (r : Region) (owner i v : Nat) (h : read (some r) owner i=some v) :
    r.owner=owner ∧ valid r i ∧ r.last=some v ∧ v<wordLimit ∧
    r.base+8*i+8≤r.base+8*r.count := by
  change (if r.owner=owner ∧ valid r i then do
    let x ← r.last
    if x<wordLimit then some x else none else none)=_ at h
  by_cases hg : r.owner=owner ∧ valid r i
  · rw [if_pos hg] at h
    cases hi : r.last with
    | none => rw [hi] at h; contradiction
    | some x =>
      rw [hi] at h
      change (if x<wordLimit then some x else none)=_ at h
      by_cases hw : x<wordLimit
      · rw [if_pos hw] at h; cases h
        exact ⟨hg.1,hg.2,rfl,hw,(access_bounds r i hg.2).2.1⟩
      · rw [if_neg hw] at h; contradiction
  · rw [if_neg hg] at h; contradiction

theorem run_allocated (n k base raw : Nat) (h : Mapping n base) (hw : n+k<wordLimit) :
    run n k base raw =
      if raw=0 then some (Outcome.success (n+k),none)
      else some (Outcome.releaseError,some ⟨base,words n,2,some (n+k)⟩) := by
  unfold run
  rw [allocation_ok n base h]
  change (do
    let h₁ ← transfer (some ⟨base,words n,0,none⟩) 0 1
    let h₂ ← write h₁ 1 2 n (n+k)
    let v ← read h₂ 2 n
    let (ok,final) ← release h₂ 2 raw
    if ok then some (Outcome.success v,final) else some (Outcome.releaseError,final)) = _
  rw [transfer_ok _ 0 1 rfl (by decide)]
  change (do
    let h₂ ← write (some ⟨base,words n,1,none⟩) 1 2 n (n+k)
    let v ← read h₂ 2 n
    let (ok,final) ← release h₂ 2 raw
    if ok then some (Outcome.success v,final) else some (Outcome.releaseError,final)) = _
  rw [write_ok n k base h hw]
  change (do
    let v ← read (some ⟨base,words n,2,some (n+k)⟩) 2 n
    let (ok,final) ← release (some ⟨base,words n,2,some (n+k)⟩) 2 raw
    if ok then some (Outcome.success v,final) else some (Outcome.releaseError,final)) = _
  rw [read_ok n k base h hw]
  by_cases hr : raw=0
  · rw [if_pos hr]
    subst raw
    rfl
  · rw [if_neg hr]
    change (do
      let (ok,final) ← (if 2=2 then if raw=0 then some (true,none)
      else some (false,some (Region.mk base (words n) 2 (some (n+k)))) else none)
      if ok then some (Outcome.success (n+k),final) else some (Outcome.releaseError,final)) = _
    rw [if_pos rfl,if_neg hr]
    rfl

theorem success_cleanup (n k base : Nat) (h : Mapping n base) (hw : n+k<wordLimit) :
    run n k base 0=some (Outcome.success (n+k),none) :=
  run_allocated n k base 0 h hw

theorem release_failure (n k base raw : Nat) (h : Mapping n base) (hw : n+k<wordLimit) (hr : raw≠0) :
    run n k base raw=some (Outcome.releaseError,some ⟨base,words n,2,some (n+k)⟩) := by
  rw [run_allocated n k base raw h hw,if_neg hr]

-- Exact independent byte template for the ABI blocks, including actual
-- register operands, syscall numbers, prot/flags, error compare, signed
-- branch displacements and exit statuses. This checks only this template,
-- not general x86 instruction semantics.
def corePrefix : List Nat := [73,137,196,77,137,229,73,255,197,73,193,229,3,49,255,76,137,238,186,3,0,0,0,65,186,34,0,0,0,73,199,192,255,255,255,255,69,49,201,184,9,0,0,0,15,5,72,61,1,240,255,255,115,51,73,137,198,77,137,231,73,193,231,3,77,1,247,76,137,224,72,5]
def coreSuffix : List Nat := [73,137,7,77,139,39,76,137,247,76,137,238,184,11,0,0,0,15,5,72,133,192,117,13,76,137,224,235,16,106,3,95,106,60,88,15,5,106,4,95,106,60,88,15,5]
def decodeCore (bs : List Nat) : Option Nat :=
  if bs.take 72 == corePrefix && bs.drop 76 == coreSuffix then
    match (bs.drop 72).take 4 with
    | [a,b,c,d] =>
      let k := a+256*b+65536*c+16777216*d
      if k<2147483648 then some k else none
    | _ => none
  else none

def decodedRun (bs : List Nat) (n m u : Nat) : Option (Outcome × Heap) := do
  let k ← decodeCore bs
  run n k m u

theorem decoded_success (bs : List Nat) (n k base : Nat)
    (hd : decodeCore bs=some k) (hm : Mapping n base) (hw : n+k<wordLimit) :
    decodedRun bs n base 0=some (Outcome.success (n+k),none) ∧
    base+offset n+8=base+bytes n ∧ base+offset n+8<wordLimit := by
  refine ⟨?_,(last_bounds n base hm).2⟩
  unfold decodedRun
  rw [hd]
  exact success_cleanup n k base hm hw

theorem decoded_alloc_error (bs : List Nat) (n k raw u : Nat)
    (hd : decodeCore bs=some k) (he : errorFloor≤raw) :
    decodedRun bs n raw u=some (Outcome.allocError,none) := by
  unfold decodedRun
  rw [hd]
  exact allocation_error n k raw u he

theorem decoded_release_error (bs : List Nat) (n k base raw : Nat)
    (hd : decodeCore bs=some k) (hm : Mapping n base) (hw : n+k<wordLimit) (hr : raw≠0) :
    decodedRun bs n base raw=some (Outcome.releaseError,some ⟨base,words n,2,some (n+k)⟩) := by
  unfold decodedRun
  rw [hd]
  exact release_failure n k base raw hm hw hr

#print axioms decoded_success
#print axioms decoded_alloc_error
#print axioms decoded_release_error

-- Negative checks: no read before init, stale owners, OOB, double free.
example : read (some ⟨4096,2,1,none⟩) 1 1 = none := rfl
example : read (some ⟨4096,2,2,some 7⟩) 1 1 = none := rfl
example : write (some ⟨4096,2,1,none⟩) 1 2 2 7 = none := rfl
example : release none 2 0 = none := rfl
example : read none 2 1 = none := rfl

#print axioms size_ok
#print axioms last_bounds
#print axioms valid_last
#print axioms access_bounds
#print axioms allocation_error
#print axioms allocation_ok
#print axioms transfer_ok
#print axioms transfer_revokes
#print axioms write_ok
#print axioms read_ok
#print axioms write_safe
#print axioms read_safe
#print axioms run_allocated
#print axioms success_cleanup
#print axioms release_failure

-- ============================================================================
-- M8.8: multiple dynamic mappings, arbitrary bounds-checked indexing, M2
-- borrow/ownership enforcement, conditional branching cleanup, bounded loop
-- indexing/cleanup, and exact independent machine-core decoders.
-- ============================================================================

/-- Active borrowing permission state for a dynamically mapped native region,
mirroring `NiyamMemory.BorrowMode` (`.free`, `.shared ids`, `.exclusive id`).

Topic: heap-machine model -/
inductive HeapBorrow where
  | free
  | shared (ids : List Nat)
  | exclusive (id : Nat)
  deriving DecidableEq, Repr

/-- Read permission predicate for `token` against a live mapped region owned by
`owner` under active `HeapBorrow` state.

Topic: heap-machine model -/
def heapCanRead (owner token : Nat) : HeapBorrow → Bool
  | .free => owner == token
  | .shared ids => owner == token || ids.contains token
  | .exclusive id => id == token

/-- Write permission predicate for `token` against a live mapped region owned by
`owner` under active `HeapBorrow` state. Shared borrows never permit writes.

Topic: heap-machine model -/
def heapCanWrite (owner token : Nat) : HeapBorrow → Bool
  | .free => owner == token
  | .shared _ => false
  | .exclusive id => id == token

/-- One dynamically mapped region in a multi-mapping heap.
Released mappings remain permanent tombstones (`live = false`) so mapping IDs
and stale owner tokens can never be revived.

Topic: heap-machine model -/
structure MultiRegion where
  base : Nat
  count : Nat
  owner : Nat
  borrow : HeapBorrow
  mem : Nat → Option Nat
  live : Bool

/-- Multi-mapping heap ledger holding append-only `MultiRegion` entries and a
strictly monotonic fresh token counter.

Topic: heap-machine model -/
structure MultiHeap where
  regions : List MultiRegion
  nextToken : Nat

/-- Empty initial multi-mapping heap with no regions and `nextToken = 0`.

Topic: heap-machine model -/
def emptyMultiHeap : MultiHeap := ⟨[], 0⟩

/-- Total word capacity across all currently live regions in `regions`.

Topic: heap-machine model -/
def liveWords : List MultiRegion → Nat
  | [] => 0
  | r :: rs => (if r.live then r.count else 0) + liveWords rs

/-- True iff every region in `regions` has been released (`live = false`).

Topic: heap-machine model -/
def allClean : List MultiRegion → Bool
  | [] => true
  | r :: rs => !r.live && allClean rs

/-- Constructive reflexivity of `Nat` Boolean equality (zero axioms).

Topic: heap-machine model -/
theorem nat_beq_self (a : Nat) : (a == a) = true :=
  decide_eq_true rfl

/-- Constructive non-equality of `Nat` Boolean equality (zero axioms).

Topic: heap-machine model -/
theorem nat_beq_false_of_ne {a b : Nat} (h : a ≠ b) : (a == b) = false :=
  decide_eq_false h

/-- A clean multi-mapping ledger holds exactly zero live words.

Topic: heap-machine model -/
theorem allClean_liveWords_zero (rs : List MultiRegion) (h : allClean rs = true) :
    liveWords rs = 0 := by
  induction rs with
  | nil => rfl
  | cons r tail ih =>
    unfold allClean at h
    unfold liveWords
    cases hl : r.live with
    | true =>
      rw [hl] at h
      contradiction
    | false =>
      rw [hl] at h
      have ht : allClean tail = true := h
      change 0 + liveWords tail = 0
      rw [Nat.zero_add]
      exact ih ht

/-- Disjointness of two 64-bit word-aligned virtual address extents
`[b1, b1 + 8 * c1)` and `[b2, b2 + 8 * c2)`.

Topic: heap-machine model -/
def rangesDisjoint (b1 c1 b2 c2 : Nat) : Prop :=
  b1 + 8 * c1 ≤ b2 ∨ b2 + 8 * c2 ≤ b1

/-- Decidability of `rangesDisjoint` for executable admission checks.

Topic: heap-machine model -/
instance (b1 c1 b2 c2 : Nat) : Decidable (rangesDisjoint b1 c1 b2 c2) := by
  unfold rangesDisjoint; infer_instance

/-- Proposition asserting `[base, base + 8 * count)` does not overlap any
currently live region in `regions`.

Topic: heap-machine model -/
def disjointFromLive (base count : Nat) : List MultiRegion → Prop
  | [] => True
  | r :: rs =>
    (if r.live then rangesDisjoint base count r.base r.count else True) ∧
      disjointFromLive base count rs

/-- Recursive decidability builder for `disjointFromLive`.

Topic: heap-machine model -/
def decDisjointFromLive (base count : Nat) : (rs : List MultiRegion) → Decidable (disjointFromLive base count rs)
  | [] => isTrue trivial
  | r :: rs => by
    unfold disjointFromLive
    haveI := decDisjointFromLive base count rs
    infer_instance

/-- Decidability instance of `disjointFromLive` across finite region lists.

Topic: heap-machine model -/
instance (base count : Nat) (rs : List MultiRegion) : Decidable (disjointFromLive base count rs) :=
  decDisjointFromLive base count rs

/-- Contract for a single valid dynamic `mmap` extent of `count` 64-bit words:
positive bounded size, aligned non-errno base, and non-wrapping byte extent.

Topic: heap-machine model -/
def ValidMapping (count base : Nat) : Prop :=
  0 < count ∧ count ≤ maxWords ∧ base < errorFloor ∧ base % 8 = 0 ∧ base + 8 * count < wordLimit

/-- Decidability of `ValidMapping`.

Topic: heap-machine model -/
instance (count base : Nat) : Decidable (ValidMapping count base) := by
  unfold ValidMapping; infer_instance

/-- Arbitrary bounds-checked word index predicate `i < r.count` on an aligned
non-wrapping mapped region.

Topic: heap-machine model -/
def validIndex (r : MultiRegion) (i : Nat) : Prop :=
  i < r.count ∧ r.base % 8 = 0 ∧ r.base + 8 * r.count < wordLimit

/-- Decidability of `validIndex`.

Topic: heap-machine model -/
instance (r : MultiRegion) (i : Nat) : Decidable (validIndex r i) := by
  unfold validIndex; infer_instance

/-- Arithmetic helper proving `8 * i + 8 ≤ 8 * count` whenever `i < count`.

Topic: heap-machine model -/
theorem mul8_succ_le_of_lt (i count : Nat) (h : i < count) :
    8 * i + 8 ≤ 8 * count := by
  have hs : i + 1 ≤ count := h
  have hm := Nat.mul_le_mul_left 8 hs
  rw [Nat.mul_succ] at hm
  exact hm

/-- General bounds soundness for arbitrary word indexing `validIndex r i`:
the accessed 8-byte word `[base + 8*i, base + 8*i + 8)` lies completely inside
`[base, base + 8*count)` without 64-bit address wraparound.

Topic: heap-machine model -/
theorem multi_index_bounds_sound (r : MultiRegion) (i : Nat) (h : validIndex r i) :
    r.base ≤ r.base + 8 * i ∧
    r.base + 8 * i + 8 ≤ r.base + 8 * r.count ∧
    r.base + 8 * i + 8 < wordLimit ∧
    r.base % 8 = 0 := by
  have hle : 8 * i + 8 ≤ 8 * r.count := mul8_succ_le_of_lt i r.count h.1
  have hadd : r.base + 8 * i + 8 ≤ r.base + 8 * r.count := by
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left hle r.base
  exact ⟨Nat.le_add_right _ _, hadd, Nat.lt_of_le_of_lt hadd h.2.2, h.2.1⟩

/-- Outcome of an attempted dynamic mapping allocation (`allocRegion`).

Topic: heap-machine model -/
inductive AllocStatus where
  | ok (mid token : Nat)
  | failed
  deriving DecidableEq, Repr

/-- Allocate a new dynamic region of `count` words with raw `mmap` return `raw`.
Fails closed on zero size, aggregate capacity overflow (`> maxWords`), invalid
alignment/wraparound, or overlapping virtual address ranges.

Topic: heap-machine model -/
def allocRegion (h : MultiHeap) (count raw : Nat) : Option (AllocStatus × MultiHeap) :=
  if count = 0 ∨ liveWords h.regions + count > maxWords then none
  else if errorFloor ≤ raw then some (.failed, h)
  else if ValidMapping count raw ∧ disjointFromLive raw count h.regions then
    let mid := h.regions.length
    let tok := h.nextToken
    let reg : MultiRegion := ⟨raw, count, tok, .free, fun _ => none, true⟩
    some (.ok mid tok, ⟨h.regions ++ [reg], tok + 1⟩)
  else none

/-- Linear ownership transfer for mapping `mid`: requires a live, unborrowed
region owned by `old`, issues fresh `h.nextToken`, and revokes `old`.

Topic: heap-machine model -/
def transferRegion (h : MultiHeap) (mid old : Nat) : Option (Nat × MultiHeap) := do
  let r ← h.regions[mid]?
  if r.live && r.owner == old && r.borrow == .free then
    let fresh := h.nextToken
    let r' := { r with owner := fresh }
    some (fresh, ⟨h.regions.set mid r', fresh + 1⟩)
  else none

/-- Acquire a shared read borrow on live mapping `mid`; rejected while an
exclusive borrow is active or if `owner` is not the live owner.

Topic: heap-machine model -/
def borrowSharedRegion (h : MultiHeap) (mid owner : Nat) : Option (Nat × MultiHeap) := do
  let r ← h.regions[mid]?
  if r.live && r.owner == owner then
    match r.borrow with
    | .free =>
      let b := h.nextToken
      some (b, ⟨h.regions.set mid { r with borrow := .shared [b] }, b + 1⟩)
    | .shared ids =>
      let b := h.nextToken
      some (b, ⟨h.regions.set mid { r with borrow := .shared (b :: ids) }, b + 1⟩)
    | .exclusive _ => none
  else none

/-- Acquire an exclusive mutable borrow on live mapping `mid`; requires
unborrowed live ownership.

Topic: heap-machine model -/
def borrowMutRegion (h : MultiHeap) (mid owner : Nat) : Option (Nat × MultiHeap) := do
  let r ← h.regions[mid]?
  if r.live && r.owner == owner && r.borrow == .free then
    let b := h.nextToken
    some (b, ⟨h.regions.set mid { r with borrow := .exclusive b }, b + 1⟩)
  else none

/-- End an active shared or exclusive borrow `token` on live mapping `mid`;
rejects unknown tokens and double termination.

Topic: heap-machine model -/
def endBorrowRegion (h : MultiHeap) (mid token : Nat) : Option MultiHeap := do
  let r ← h.regions[mid]?
  if r.live then
    match r.borrow with
    | .free => none
    | .exclusive id =>
      if id == token then some ⟨h.regions.set mid { r with borrow := .free }, h.nextToken⟩
      else none
    | .shared ids =>
      if ids.contains token then
        let rest := ids.filter (fun x => x != token)
        let mode' := if rest.isEmpty then HeapBorrow.free else HeapBorrow.shared rest
        some ⟨h.regions.set mid { r with borrow := mode' }, h.nextToken⟩
      else none
  else none

/-- Bounds-checked word write at arbitrary index `idx < r.count` on mapping `mid`.
Unborrowed owner writes advance the linear owner token; exclusive borrow writes
keep the borrow token active. Shared borrows and stale tokens are rejected.

Topic: heap-machine model -/
def writeAt (h : MultiHeap) (mid token idx val : Nat) : Option (Nat × MultiHeap) := do
  let r ← h.regions[mid]?
  if r.live && heapCanWrite r.owner token r.borrow && decide (validIndex r idx) && val < wordLimit then
    let mem' := fun j => if j = idx then some val else r.mem j
    match r.borrow with
    | .free =>
      let fresh := h.nextToken
      some (fresh, ⟨h.regions.set mid { r with owner := fresh, mem := mem' }, fresh + 1⟩)
    | .exclusive _ =>
      some (token, ⟨h.regions.set mid { r with mem := mem' }, h.nextToken⟩)
    | .shared _ => none
  else none

/-- Bounds-checked initialized word read at arbitrary index `idx < r.count` on
mapping `mid`. Rejects uninitialized indices, out-of-bounds indices, dead
mappings, invalid mapping IDs, and owner reads during an exclusive borrow.

Topic: heap-machine model -/
def readAt (h : MultiHeap) (mid token idx : Nat) : Option Nat := do
  let r ← h.regions[mid]?
  if r.live && heapCanRead r.owner token r.borrow && decide (validIndex r idx) then
    match r.mem idx with
    | some v => if v < wordLimit then some v else none
    | none => none
  else none

/-- Release mapping `mid` using unborrowed live owner `owner` and raw `munmap`
result `raw`. Successful release (`raw = 0`) writes a permanent tombstone;
failed release conservatively retains `live = true`.

Topic: heap-machine model -/
def releaseRegion (h : MultiHeap) (mid owner raw : Nat) : Option (Bool × MultiHeap) := do
  let r ← h.regions[mid]?
  if r.live && r.owner == owner && r.borrow == .free then
    if raw = 0 then
      some (true, ⟨h.regions.set mid { r with live := false }, h.nextToken⟩)
    else
      some (false, h)
  else none

/-- List lookup helper: any out-of-range mapping index yields `none`.

Topic: heap-machine model -/
theorem regions_getElem?_none_of_ge (rs : List MultiRegion) (i : Nat) (h : rs.length ≤ i) :
    rs[i]? = none := by
  induction rs generalizing i with
  | nil => rfl
  | cons _ tail ih =>
    cases i with
    | zero => exact False.elim (Nat.not_le_of_gt (Nat.zero_lt_succ _) h)
    | succ k => exact ih k (Nat.le_of_succ_le_succ h)

/-- Invalid mapping ID rejection: any `mid ≥ h.regions.length` fails closed
across `readAt`, `writeAt`, `transferRegion`, and `releaseRegion`.

Topic: heap-machine model -/
theorem multi_invalid_id_rejected (h : MultiHeap) (mid tok idx val raw : Nat)
    (hge : h.regions.length ≤ mid) :
    readAt h mid tok idx = none ∧
    writeAt h mid tok idx val = none ∧
    transferRegion h mid tok = none ∧
    releaseRegion h mid tok raw = none := by
  have hnone : h.regions[mid]? = none := regions_getElem?_none_of_ge h.regions mid hge
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold readAt; rw [hnone]; rfl
  · unfold writeAt; rw [hnone]; rfl
  · unfold transferRegion; rw [hnone]; rfl
  · unfold releaseRegion; rw [hnone]; rfl

/-- Out-of-bounds write rejection: writing at `idx ≥ r.count` always yields `none`.

Topic: heap-machine model -/
theorem multi_oob_write_rejected (h : MultiHeap) (mid tok idx val : Nat) (r : MultiRegion)
    (hget : h.regions[mid]? = some r) (hoob : r.count ≤ idx) :
    writeAt h mid tok idx val = none := by
  unfold writeAt
  rw [hget]
  have hnv : ¬ validIndex r idx := fun hv => Nat.not_le_of_gt hv.1 hoob
  have hdec : decide (validIndex r idx) = false := decide_eq_false hnv
  change (if (r.live && heapCanWrite r.owner tok r.borrow && decide (validIndex r idx) && decide (val < wordLimit)) = true
    then _ else none) = none
  rw [hdec]
  simp only [Bool.and_false, Bool.false_and]
  rfl

/-- Out-of-bounds read rejection: reading at `idx ≥ r.count` always yields `none`.

Topic: heap-machine model -/
theorem multi_oob_read_rejected (h : MultiHeap) (mid tok idx : Nat) (r : MultiRegion)
    (hget : h.regions[mid]? = some r) (hoob : r.count ≤ idx) :
    readAt h mid tok idx = none := by
  unfold readAt
  rw [hget]
  have hnv : ¬ validIndex r idx := fun hv => Nat.not_le_of_gt hv.1 hoob
  have hdec : decide (validIndex r idx) = false := decide_eq_false hnv
  change (if (r.live && heapCanRead r.owner tok r.borrow && decide (validIndex r idx)) = true
    then _ else none) = none
  rw [hdec]
  simp only [Bool.and_false]
  rfl

/-- Aliased/overlapping mapping rejection: if a candidate mapping overlaps any
live region, `allocRegion` fails closed with `none`.

Topic: heap-machine model -/
theorem multi_aliased_alloc_rejected (h : MultiHeap) (count raw : Nat)
    (hnoerr : raw < errorFloor) (hoverlap : ¬ disjointFromLive raw count h.regions) :
    allocRegion h count raw = none := by
  unfold allocRegion
  by_cases hcap : count = 0 ∨ liveWords h.regions + count > maxWords
  · rw [if_pos hcap]
  · rw [if_neg hcap, if_neg (Nat.not_le_of_gt hnoerr)]
    have hnot : ¬ (ValidMapping count raw ∧ disjointFromLive raw count h.regions) :=
      fun hvalid => hoverlap hvalid.2
    rw [if_neg hnot]

/-- Dead-region tombstone permanence: once a mapping has `live = false`, every
read, write, transfer, and release on that mapping fails closed.

Topic: heap-machine model -/
theorem multi_dead_region_rejected (h : MultiHeap) (mid tok idx val raw : Nat) (r : MultiRegion)
    (hget : h.regions[mid]? = some r) (hdead : r.live = false) :
    readAt h mid tok idx = none ∧
    writeAt h mid tok idx val = none ∧
    transferRegion h mid tok = none ∧
    releaseRegion h mid tok raw = none := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold readAt; rw [hget]; dsimp only [bind, Option.bind]; rw [hdead]; rfl
  · unfold writeAt; rw [hget]; dsimp only [bind, Option.bind]; rw [hdead]; rfl
  · unfold transferRegion; rw [hget]; dsimp only [bind, Option.bind]; rw [hdead]; rfl
  · unfold releaseRegion; rw [hget]; dsimp only [bind, Option.bind]; rw [hdead]; rfl

/-- Uninitialized-word read rejection: reading an index whose slot is `none`
always returns `none`.

Topic: heap-machine model -/
theorem multi_uninit_read_rejected (h : MultiHeap) (mid tok idx : Nat) (r : MultiRegion)
    (hget : h.regions[mid]? = some r) (huninit : r.mem idx = none) :
    readAt h mid tok idx = none := by
  unfold readAt
  rw [hget]
  dsimp only [bind, Option.bind]
  by_cases hg : (r.live && heapCanRead r.owner tok r.borrow && decide (validIndex r idx)) = true
  · rw [if_pos hg, huninit]
  · rw [if_neg hg]

/-- Shared borrows forbid both writes and release on a live region.

Topic: heap-machine model -/
theorem multi_shared_blocks_write_and_release (h : MultiHeap) (mid tok idx val raw : Nat)
    (r : MultiRegion) (ids : List Nat)
    (hget : h.regions[mid]? = some r) (hsh : r.borrow = .shared ids) :
    writeAt h mid tok idx val = none ∧ releaseRegion h mid tok raw = none := by
  constructor
  · unfold writeAt
    rw [hget]
    dsimp only [bind, Option.bind]
    rw [hsh]
    change (if (r.live && false && decide (validIndex r idx) && decide (val < wordLimit)) = true
      then _ else none) = none
    cases r.live <;> rfl
  · unfold releaseRegion
    rw [hget]
    dsimp only [bind, Option.bind]
    rw [hsh]
    change (if (r.live && (r.owner == tok) && false) = true then _ else none) = none
    cases r.live <;> cases (r.owner == tok) <;> rfl

/-- Exclusive borrows suspend owner reads, owner writes, and release whenever
the exclusive borrow token differs from the owner token.

Topic: heap-machine model -/
theorem multi_exclusive_blocks_owner (h : MultiHeap) (mid idx val raw b : Nat)
    (r : MultiRegion) (hget : h.regions[mid]? = some r)
    (hex : r.borrow = .exclusive b) (hne : b ≠ r.owner) :
    readAt h mid r.owner idx = none ∧
    writeAt h mid r.owner idx val = none ∧
    releaseRegion h mid r.owner raw = none := by
  have hbeq : (b == r.owner) = false := nat_beq_false_of_ne hne
  refine ⟨?_, ?_, ?_⟩
  · unfold readAt
    rw [hget]
    dsimp only [bind, Option.bind]
    rw [hex]
    change (if (r.live && (b == r.owner) && decide (validIndex r idx)) = true
      then _ else none) = none
    rw [hbeq]
    cases r.live <;> rfl
  · unfold writeAt
    rw [hget]
    dsimp only [bind, Option.bind]
    rw [hex]
    change (if (r.live && (b == r.owner) && decide (validIndex r idx) && decide (val < wordLimit)) = true
      then _ else none) = none
    rw [hbeq]
    cases r.live <;> rfl
  · unfold releaseRegion
    rw [hget]
    dsimp only [bind, Option.bind]
    rw [hex]
    change (if (r.live && (r.owner == r.owner) && false) = true then _ else none) = none
    cases r.live <;> cases (r.owner == r.owner) <;> rfl

-- ----------------------------------------------------------------------------
-- M8.8 Structured Multi-Mapping Conditional Branching & Bounded Loop Plans
-- ----------------------------------------------------------------------------

/-- Bounds-checked word index expression for multi-mapping native programs:
either constant word index `c` or runtime-dependent `n + c`.

Topic: heap-machine model -/
inductive HeapIdx where
  | const (c : Nat)
  | inputPlus (c : Nat)
  deriving DecidableEq, Repr

/-- Evaluate a `HeapIdx` at runtime input `n`.

Topic: heap-machine model -/
def evalIdx (n : Nat) : HeapIdx → Nat
  | .const c => c
  | .inputPlus c => n + c

/-- Extract the constant offset component of a `HeapIdx`.

Topic: heap-machine model -/
def idxOffset : HeapIdx → Nat
  | .const c => c
  | .inputPlus c => c

/-- Any `HeapIdx` with offset `< pad` evaluates strictly below `n + pad` for
every runtime input `n`.

Topic: heap-machine model -/
theorem evalIdx_lt (n pad : Nat) (idx : HeapIdx) (h : idxOffset idx < pad) :
    evalIdx n idx < n + pad := by
  cases idx with
  | const c =>
    change c < n + pad
    exact Nat.lt_of_lt_of_le h (Nat.le_add_left pad n)
  | inputPlus c =>
    change n + c < n + pad
    exact Nat.add_lt_add_left h n

/-- One arm of a conditional two-mapping heap branch: indices and additive
increments for mapping 0 and mapping 1.

Topic: heap-machine model -/
structure BranchArm where
  idx0 : HeapIdx
  k0 : Nat
  idx1 : HeapIdx
  k1 : Nat
  deriving DecidableEq, Repr

/-- Verified two-mapping conditional branching plan (`if n < pivot { thenArm }
else { elseArm }`) with deterministic LIFO cleanup and partial-alloc unwind.

Topic: heap-machine model -/
structure MultiBranchPlan where
  pad0 : Nat
  pad1 : Nat
  pivot : Nat
  thenArm : BranchArm
  elseArm : BranchArm
  deriving DecidableEq, Repr

/-- Extract both conjuncts from a Boolean conjunction equal to `true`.

Topic: heap-machine model -/
theorem bool_and_split {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | false => contradiction
  | true => exact ⟨rfl, h⟩

/-- Structured admissibility invariants for `MultiBranchPlan`, avoiding deep
nested `Decidable` conjunctions.

Topic: heap-machine model -/
structure MultiBranchOk (p : MultiBranchPlan) : Prop where
  pad0Pos : 1 ≤ p.pad0
  pad0Max : p.pad0 ≤ 127
  pad1Pos : 1 ≤ p.pad1
  pad1Max : p.pad1 ≤ 127
  pivotPos : 1 ≤ p.pivot
  pivotMax : p.pivot < 2147483648
  thenIdx0 : idxOffset p.thenArm.idx0 < p.pad0
  thenIdx0Max : idxOffset p.thenArm.idx0 ≤ 15
  thenIdx1 : idxOffset p.thenArm.idx1 < p.pad1
  thenIdx1Max : idxOffset p.thenArm.idx1 ≤ 15
  elseIdx0 : idxOffset p.elseArm.idx0 < p.pad0
  elseIdx0Max : idxOffset p.elseArm.idx0 ≤ 15
  elseIdx1 : idxOffset p.elseArm.idx1 < p.pad1
  elseIdx1Max : idxOffset p.elseArm.idx1 ≤ 15
  thenK0 : p.thenArm.k0 ≤ 127
  thenK1 : p.thenArm.k1 ≤ 127
  elseK0 : p.elseArm.k0 ≤ 127
  elseK1 : p.elseArm.k1 ≤ 127

/-- Static admissibility predicate for `MultiBranchPlan`: positive padded
extents, signed8 offsets/immediates, and guaranteed in-bounds indices for both
branches.

Topic: heap-machine model -/
def multiBranchValid (p : MultiBranchPlan) : Bool :=
  decide (1 ≤ p.pad0) && decide (p.pad0 ≤ 127) &&
  decide (1 ≤ p.pad1) && decide (p.pad1 ≤ 127) &&
  decide (1 ≤ p.pivot) && decide (p.pivot < 2147483648) &&
  decide (idxOffset p.thenArm.idx0 < p.pad0) && decide (idxOffset p.thenArm.idx0 ≤ 15) &&
  decide (idxOffset p.thenArm.idx1 < p.pad1) && decide (idxOffset p.thenArm.idx1 ≤ 15) &&
  decide (idxOffset p.elseArm.idx0 < p.pad0) && decide (idxOffset p.elseArm.idx0 ≤ 15) &&
  decide (idxOffset p.elseArm.idx1 < p.pad1) && decide (idxOffset p.elseArm.idx1 ≤ 15) &&
  decide (p.thenArm.k0 ≤ 127) && decide (p.thenArm.k1 ≤ 127) &&
  decide (p.elseArm.k0 ≤ 127) && decide (p.elseArm.k1 ≤ 127)

/-- Soundness of `multiBranchValid`: extracts all `MultiBranchOk` obligations
in linear time with zero axioms.

Topic: heap-machine model -/
theorem multiBranchValid_sound (p : MultiBranchPlan) (hv : multiBranchValid p = true) :
    MultiBranchOk p := by
  unfold multiBranchValid at hv
  have ⟨h17, h18⟩ := bool_and_split hv
  have ⟨h16, h17b⟩ := bool_and_split h17
  have ⟨h15, h16b⟩ := bool_and_split h16
  have ⟨h14, h15b⟩ := bool_and_split h15
  have ⟨h13, h14b⟩ := bool_and_split h14
  have ⟨h12, h13b⟩ := bool_and_split h13
  have ⟨h11, h12b⟩ := bool_and_split h12
  have ⟨h10, h11b⟩ := bool_and_split h11
  have ⟨h9, h10b⟩ := bool_and_split h10
  have ⟨h8, h9b⟩ := bool_and_split h9
  have ⟨h7, h8b⟩ := bool_and_split h8
  have ⟨h6, h7b⟩ := bool_and_split h7
  have ⟨h5, h6b⟩ := bool_and_split h6
  have ⟨h4, h5b⟩ := bool_and_split h5
  have ⟨h3, h4b⟩ := bool_and_split h4
  have ⟨h2, h3b⟩ := bool_and_split h3
  have ⟨h1, h2b⟩ := bool_and_split h2
  exact ⟨of_decide_eq_true h1, of_decide_eq_true h2b, of_decide_eq_true h3b,
    of_decide_eq_true h4b, of_decide_eq_true h5b, of_decide_eq_true h6b,
    of_decide_eq_true h7b, of_decide_eq_true h8b, of_decide_eq_true h9b,
    of_decide_eq_true h10b, of_decide_eq_true h11b, of_decide_eq_true h12b,
    of_decide_eq_true h13b, of_decide_eq_true h14b, of_decide_eq_true h15b,
    of_decide_eq_true h16b, of_decide_eq_true h17b, of_decide_eq_true h18⟩

/-- Exact mathematical scalar result of `MultiBranchPlan` at input `n`.

Topic: heap-machine model -/
def branchExpected (p : MultiBranchPlan) (n : Nat) : Nat :=
  let arm := if n < p.pivot then p.thenArm else p.elseArm
  (n + arm.k0) + (n + arm.k1)

/-- Abstract execution of `MultiBranchPlan` over `MultiHeap`: allocates both
disjoint mappings (unwinding mapping 0 if mapping 1 fails), transfers linear
owners, performs bounds-checked writes and reads on the selected branch, and
releases mapping 1 then mapping 0 before returning the scalar sum.

Topic: heap-machine model -/
def runMultiBranch (p : MultiBranchPlan) (n raw0 raw1 u1 u0 : Nat) :
    Option (Outcome × MultiHeap) :=
  match allocRegion emptyMultiHeap (n + p.pad0) raw0 with
  | none => none
  | some (.failed, h0) => some (.allocError, h0)
  | some (.ok m0 t0, h0) =>
    match allocRegion h0 (n + p.pad1) raw1 with
    | none => none
    | some (.failed, _) =>
      match releaseRegion h0 m0 t0 u0 with
      | none => none
      | some (ok0, hUnw) =>
        if ok0 then some (.allocError, hUnw) else some (.releaseError, hUnw)
    | some (.ok m1 t1, h1) =>
      match transferRegion h1 m0 t0 with
      | none => none
      | some (t0', h2) =>
        match transferRegion h2 m1 t1 with
        | none => none
        | some (t1', h3) =>
          let arm := if n < p.pivot then p.thenArm else p.elseArm
          let i0 := evalIdx n arm.idx0
          let i1 := evalIdx n arm.idx1
          match writeAt h3 m0 t0' i0 (n + arm.k0) with
          | none => none
          | some (t0'', h4) =>
            match writeAt h4 m1 t1' i1 (n + arm.k1) with
            | none => none
            | some (t1'', h5) =>
              match readAt h5 m0 t0'' i0 with
              | none => none
              | some v0 =>
                match readAt h5 m1 t1'' i1 with
                | none => none
                | some v1 =>
                  if v0 + v1 < wordLimit then
                    match releaseRegion h5 m1 t1'' u1 with
                    | none => none
                    | some (ok1, h6) =>
                      if ok1 then
                        match releaseRegion h6 m0 t0'' u0 with
                        | none => none
                        | some (ok0, h7) =>
                          if ok0 then some (.success (v0 + v1), h7) else some (.releaseError, h7)
                      else some (.releaseError, h6)
                  else none

/-- First-allocation failure on `runMultiBranch` exits cleanly with zero live
mappings (`allClean = true`).

Topic: heap-machine model -/
theorem multi_branch_alloc0_error_clean (p : MultiBranchPlan) (n raw0 raw1 u1 u0 : Nat)
    (hpos : 0 < n + p.pad0) (hcap : n + p.pad0 ≤ maxWords) (herr : errorFloor ≤ raw0) :
    runMultiBranch p n raw0 raw1 u1 u0 = some (.allocError, emptyMultiHeap) ∧
    allClean emptyMultiHeap.regions = true := by
  have hnot : ¬ (n + p.pad0 = 0 ∨ liveWords emptyMultiHeap.regions + (n + p.pad0) > maxWords) := by
    intro hc
    cases hc with
    | inl hz => exact Nat.ne_of_gt hpos hz
    | inr hgt =>
      change 0 + (n + p.pad0) > maxWords at hgt
      rw [Nat.zero_add] at hgt
      exact Nat.not_le_of_gt hgt hcap
  have ha0 : allocRegion emptyMultiHeap (n + p.pad0) raw0 = some (.failed, emptyMultiHeap) := by
    unfold allocRegion
    rw [if_neg hnot, if_pos herr]
  refine ⟨?_, rfl⟩
  unfold runMultiBranch
  rw [ha0]

/-- Partial-allocation failure unwind: when mapping 0 succeeds and mapping 1
fails (`errorFloor ≤ raw1`), `runMultiBranch` deterministically unmaps mapping 0.
When `u0 = 0`, the final heap is clean (`allClean = true`, `liveWords = 0`);
when `u0 ≠ 0`, it reports `Outcome.releaseError`.

Topic: heap-machine model -/
theorem multi_branch_alloc1_unwind (p : MultiBranchPlan) (n base0 raw1 u1 u0 : Nat)
    (hm0 : ValidMapping (n + p.pad0) base0)
    (hpos1 : 0 < n + p.pad1)
    (hcap : (n + p.pad0) + (n + p.pad1) ≤ maxWords)
    (herr1 : errorFloor ≤ raw1) :
    ∃ final, runMultiBranch p n base0 raw1 u1 u0 =
        some (if u0 = 0 then .allocError else .releaseError, final) ∧
      (u0 = 0 → allClean final.regions = true ∧ liveWords final.regions = 0) := by
  have hnot0 : ¬ (n + p.pad0 = 0 ∨ liveWords emptyMultiHeap.regions + (n + p.pad0) > maxWords) := by
    intro hc
    cases hc with
    | inl hz => exact Nat.ne_of_gt hm0.1 hz
    | inr hgt =>
      change 0 + (n + p.pad0) > maxWords at hgt
      rw [Nat.zero_add] at hgt
      exact Nat.not_le_of_gt hgt hm0.2.1
  let reg0 : MultiRegion := ⟨base0, n + p.pad0, 0, .free, fun _ => none, true⟩
  let h0 : MultiHeap := ⟨[reg0], 1⟩
  have ha0 : allocRegion emptyMultiHeap (n + p.pad0) base0 = some (.ok 0 0, h0) := by
    unfold allocRegion
    rw [if_neg hnot0, if_neg (Nat.not_le_of_gt hm0.2.2.1), if_pos ⟨hm0, trivial⟩]
    rfl
  have hnot1 : ¬ (n + p.pad1 = 0 ∨ liveWords h0.regions + (n + p.pad1) > maxWords) := by
    intro hc
    cases hc with
    | inl hz => exact Nat.ne_of_gt hpos1 hz
    | inr hgt =>
      change ((n + p.pad0) + 0) + (n + p.pad1) > maxWords at hgt
      rw [Nat.add_zero] at hgt
      exact Nat.not_le_of_gt hgt hcap
  have ha1 : allocRegion h0 (n + p.pad1) raw1 = some (.failed, h0) := by
    unfold allocRegion
    rw [if_neg hnot1, if_pos herr1]
  by_cases hu : u0 = 0
  · refine ⟨⟨[{ reg0 with live := false }], 1⟩, ?_, fun _ => ⟨rfl, rfl⟩⟩
    unfold runMultiBranch
    rw [ha0]; dsimp only
    rw [ha1]; dsimp only
    rw [hu]
    rfl
  · have hrel : releaseRegion h0 0 0 u0 = some (false, h0) := by
      unfold releaseRegion
      change (if true = true then
        if u0 = 0 then some (true, MultiHeap.mk [{ reg0 with live := false }] 1) else some (false, h0)
      else none) = _
      rw [if_pos rfl, if_neg hu]
    refine ⟨h0, ?_, fun hcontra => False.elim (hu hcontra)⟩
    unfold runMultiBranch
    rw [ha0]; dsimp only
    rw [ha1]; dsimp only
    rw [hrel]; dsimp only
    rw [if_neg hu]
    rfl

/-- Full symbolic execution theorem for `runMultiBranch` when both mappings
succeed with valid disjoint extents: covers BOTH branches (`n < pivot` and
`n ≥ pivot`), verifies arbitrary in-bounds word access on both mappings,
guarantees deterministic cleanup (`allClean = true ∧ liveWords = 0`) when
`u1 = 0 ∧ u0 = 0`, and reports `Outcome.releaseError` on any failed `munmap`.

Topic: heap-machine model -/
theorem multi_branch_allocated (p : MultiBranchPlan) (n base0 base1 u1 u0 : Nat)
    (hv : multiBranchValid p = true)
    (hm0 : ValidMapping (n + p.pad0) base0)
    (hm1 : ValidMapping (n + p.pad1) base1)
    (hdisj : rangesDisjoint base1 (n + p.pad1) base0 (n + p.pad0))
    (hcap : (n + p.pad0) + (n + p.pad1) ≤ maxWords)
    (hword : branchExpected p n < wordLimit) :
    ∃ final, runMultiBranch p n base0 base1 u1 u0 =
        some (if u1 = 0 ∧ u0 = 0 then .success (branchExpected p n) else .releaseError, final) ∧
      (u1 = 0 ∧ u0 = 0 → allClean final.regions = true ∧ liveWords final.regions = 0) := by
  have hp := multiBranchValid_sound p hv
  have hnot0 : ¬ (n + p.pad0 = 0 ∨ liveWords emptyMultiHeap.regions + (n + p.pad0) > maxWords) := by
    intro hc
    cases hc with
    | inl hz => exact Nat.ne_of_gt hm0.1 hz
    | inr hgt =>
      change 0 + (n + p.pad0) > maxWords at hgt
      rw [Nat.zero_add] at hgt
      exact Nat.not_le_of_gt hgt hm0.2.1
  let reg0 : MultiRegion := ⟨base0, n + p.pad0, 0, .free, fun _ => none, true⟩
  let h0 : MultiHeap := ⟨[reg0], 1⟩
  have ha0 : allocRegion emptyMultiHeap (n + p.pad0) base0 = some (.ok 0 0, h0) := by
    unfold allocRegion
    rw [if_neg hnot0, if_neg (Nat.not_le_of_gt hm0.2.2.1), if_pos ⟨hm0, trivial⟩]
    rfl
  have hnot1 : ¬ (n + p.pad1 = 0 ∨ liveWords h0.regions + (n + p.pad1) > maxWords) := by
    intro hc
    cases hc with
    | inl hz => exact Nat.ne_of_gt hm1.1 hz
    | inr hgt =>
      change ((n + p.pad0) + 0) + (n + p.pad1) > maxWords at hgt
      rw [Nat.add_zero] at hgt
      exact Nat.not_le_of_gt hgt hcap
  let reg1 : MultiRegion := ⟨base1, n + p.pad1, 1, .free, fun _ => none, true⟩
  let h1 : MultiHeap := ⟨[reg0, reg1], 2⟩
  have ha1 : allocRegion h0 (n + p.pad1) base1 = some (.ok 1 1, h1) := by
    unfold allocRegion
    rw [if_neg hnot1, if_neg (Nat.not_le_of_gt hm1.2.2.1), if_pos ⟨hm1, ⟨hdisj, trivial⟩⟩]
    rfl
  let arm := if n < p.pivot then p.thenArm else p.elseArm
  have hi0 : evalIdx n arm.idx0 < n + p.pad0 := by
    by_cases hc : n < p.pivot
    · have ha : arm = p.thenArm := if_pos hc
      rw [ha]; exact evalIdx_lt n p.pad0 p.thenArm.idx0 hp.thenIdx0
    · have ha : arm = p.elseArm := if_neg hc
      rw [ha]; exact evalIdx_lt n p.pad0 p.elseArm.idx0 hp.elseIdx0
  have hi1 : evalIdx n arm.idx1 < n + p.pad1 := by
    by_cases hc : n < p.pivot
    · have ha : arm = p.thenArm := if_pos hc
      rw [ha]; exact evalIdx_lt n p.pad1 p.thenArm.idx1 hp.thenIdx1
    · have ha : arm = p.elseArm := if_neg hc
      rw [ha]; exact evalIdx_lt n p.pad1 p.elseArm.idx1 hp.elseIdx1
  have hw0 : n + arm.k0 < wordLimit :=
    Nat.lt_of_le_of_lt (Nat.le_add_right (n + arm.k0) (n + arm.k1)) hword
  have hw1 : n + arm.k1 < wordLimit :=
    Nat.lt_of_le_of_lt (Nat.le_add_left (n + arm.k1) (n + arm.k0)) hword
  let reg0t : MultiRegion := { reg0 with owner := 2 }
  let reg1t : MultiRegion := { reg1 with owner := 3 }
  let h3 : MultiHeap := ⟨[reg0t, reg1t], 4⟩
  let reg0w : MultiRegion := { reg0t with owner := 4, mem := fun j => if j = evalIdx n arm.idx0 then some (n + arm.k0) else none }
  let reg1w : MultiRegion := { reg1t with owner := 5, mem := fun j => if j = evalIdx n arm.idx1 then some (n + arm.k1) else none }
  let h4 : MultiHeap := ⟨[reg0w, reg1t], 5⟩
  let h5 : MultiHeap := ⟨[reg0w, reg1w], 6⟩
  have hvi0 : validIndex reg0t (evalIdx n arm.idx0) := ⟨hi0, hm0.2.2.2.1, hm0.2.2.2.2⟩
  have hvi1 : validIndex reg1t (evalIdx n arm.idx1) := ⟨hi1, hm1.2.2.2.1, hm1.2.2.2.2⟩
  have hvw0 : writeAt h3 0 2 (evalIdx n arm.idx0) (n + arm.k0) = some (4, h4) := by
    unfold writeAt
    change (if (true && (2 == 2) && decide (validIndex reg0t (evalIdx n arm.idx0)) && decide (n + arm.k0 < wordLimit)) = true
      then some (4, h4) else none) = some (4, h4)
    rw [decide_eq_true hvi0, decide_eq_true hw0]
    rfl
  have hvw1 : writeAt h4 1 3 (evalIdx n arm.idx1) (n + arm.k1) = some (5, h5) := by
    unfold writeAt
    change (if (true && (3 == 3) && decide (validIndex reg1t (evalIdx n arm.idx1)) && decide (n + arm.k1 < wordLimit)) = true
      then some (5, h5) else none) = some (5, h5)
    rw [decide_eq_true hvi1, decide_eq_true hw1]
    rfl
  have hri0 : readAt h5 0 4 (evalIdx n arm.idx0) = some (n + arm.k0) := by
    unfold readAt
    change (if (true && (4 == 4) && decide (validIndex reg0w (evalIdx n arm.idx0))) = true then
      match (if evalIdx n arm.idx0 = evalIdx n arm.idx0 then some (n + arm.k0) else none) with
      | some v => if v < wordLimit then some v else none
      | none => none
    else none) = some (n + arm.k0)
    rw [decide_eq_true ⟨hi0, hm0.2.2.2.1, hm0.2.2.2.2⟩]
    change (if true = true then
      match (if evalIdx n arm.idx0 = evalIdx n arm.idx0 then some (n + arm.k0) else none) with
      | some v => if v < wordLimit then some v else none
      | none => none
    else none) = some (n + arm.k0)
    rw [if_pos rfl, if_pos rfl]
    exact if_pos hw0
  have hri1 : readAt h5 1 5 (evalIdx n arm.idx1) = some (n + arm.k1) := by
    unfold readAt
    change (if (true && (5 == 5) && decide (validIndex reg1w (evalIdx n arm.idx1))) = true then
      match (if evalIdx n arm.idx1 = evalIdx n arm.idx1 then some (n + arm.k1) else none) with
      | some v => if v < wordLimit then some v else none
      | none => none
    else none) = some (n + arm.k1)
    rw [decide_eq_true ⟨hi1, hm1.2.2.2.1, hm1.2.2.2.2⟩]
    change (if true = true then
      match (if evalIdx n arm.idx1 = evalIdx n arm.idx1 then some (n + arm.k1) else none) with
      | some v => if v < wordLimit then some v else none
      | none => none
    else none) = some (n + arm.k1)
    rw [if_pos rfl, if_pos rfl]
    exact if_pos hw1
  have htr : transferRegion h1 0 0 = some (2, ⟨[reg0t, reg1], 3⟩) := rfl
  have htr1 : transferRegion ⟨[reg0t, reg1], 3⟩ 1 1 = some (3, h3) := rfl
  have hbody : runMultiBranch p n base0 base1 u1 u0 =
      match releaseRegion h5 1 5 u1 with
      | none => none
      | some (ok1, h6) =>
        if ok1 then
          match releaseRegion h6 0 4 u0 with
          | none => none
          | some (ok0, h7) =>
            if ok0 then some (Outcome.success (branchExpected p n), h7) else some (Outcome.releaseError, h7)
        else some (Outcome.releaseError, h6) := by
    unfold runMultiBranch
    rw [ha0]; dsimp only
    rw [ha1]; dsimp only
    rw [htr]; dsimp only
    rw [htr1]; dsimp only
    change (match writeAt h3 0 2 (evalIdx n arm.idx0) (n + arm.k0) with
      | none => none
      | some (t0'', h4') =>
        match writeAt h4' 1 3 (evalIdx n arm.idx1) (n + arm.k1) with
        | none => none
        | some (t1'', h5') =>
          match readAt h5' 0 t0'' (evalIdx n arm.idx0) with
          | none => none
          | some v0 =>
            match readAt h5' 1 t1'' (evalIdx n arm.idx1) with
            | none => none
            | some v1 =>
              if v0 + v1 < wordLimit then
                match releaseRegion h5' 1 t1'' u1 with
                | none => none
                | some (ok1, h6) =>
                  if ok1 then
                    match releaseRegion h6 0 t0'' u0 with
                    | none => none
                    | some (ok0, h7) =>
                      if ok0 then some (Outcome.success (v0 + v1), h7) else some (Outcome.releaseError, h7)
                  else some (Outcome.releaseError, h6)
              else none) = _
    rw [hvw0]; dsimp only
    rw [hvw1]; dsimp only
    rw [hri0]; dsimp only
    rw [hri1]; dsimp only
    have hsum : (n + arm.k0) + (n + arm.k1) = branchExpected p n := rfl
    rw [hsum, if_pos hword]
  let h6 : MultiHeap := ⟨[reg0w, { reg1w with live := false }], 6⟩
  let h7 : MultiHeap := ⟨[{ reg0w with live := false }, { reg1w with live := false }], 6⟩
  by_cases hu1 : u1 = 0
  · have hrel1 : releaseRegion h5 1 5 u1 = some (true, h6) := by
      rw [hu1]; rfl
    by_cases hu0 : u0 = 0
    · have hrel0 : releaseRegion h6 0 4 u0 = some (true, h7) := by
        rw [hu0]; rfl
      refine ⟨h7, ?_, fun _ => ⟨rfl, rfl⟩⟩
      rw [hbody, hrel1]; dsimp only
      rw [if_pos rfl, hrel0]; dsimp only
      rw [if_pos rfl, if_pos ⟨hu1, hu0⟩]
    · have hrel0 : releaseRegion h6 0 4 u0 = some (false, h6) := by
        unfold releaseRegion
        change (if true = true then
          if u0 = 0 then some (true, h7) else some (false, h6)
        else none) = _
        rw [if_pos rfl, if_neg hu0]
      have hnotboth : ¬ (u1 = 0 ∧ u0 = 0) := fun h => hu0 h.2
      refine ⟨h6, ?_, fun h => False.elim (hnotboth h)⟩
      rw [hbody, hrel1]; dsimp only
      rw [if_pos rfl, hrel0]; dsimp only
      rw [if_neg hnotboth]
      rfl
  · have hrel1 : releaseRegion h5 1 5 u1 = some (false, h5) := by
      unfold releaseRegion
      change (if true = true then
        if u1 = 0 then some (true, h6) else some (false, h5)
      else none) = _
      rw [if_pos rfl, if_neg hu1]
    have hnotboth : ¬ (u1 = 0 ∧ u0 = 0) := fun h => hu1 h.1
    refine ⟨h5, ?_, fun h => False.elim (hnotboth h)⟩
    rw [hbody, hrel1]; dsimp only
    rw [if_neg hnotboth]
    rfl

/-- Success specialization of `multi_branch_allocated`: when both `munmap` calls
return 0, `runMultiBranch` yields `Outcome.success (branchExpected p n)` with
`allClean = true` and `liveWords = 0`.

Topic: heap-machine model -/
theorem multi_branch_success_clean (p : MultiBranchPlan) (n base0 base1 : Nat)
    (hv : multiBranchValid p = true)
    (hm0 : ValidMapping (n + p.pad0) base0)
    (hm1 : ValidMapping (n + p.pad1) base1)
    (hdisj : rangesDisjoint base1 (n + p.pad1) base0 (n + p.pad0))
    (hcap : (n + p.pad0) + (n + p.pad1) ≤ maxWords)
    (hword : branchExpected p n < wordLimit) :
    ∃ final, runMultiBranch p n base0 base1 0 0 = some (.success (branchExpected p n), final) ∧
      allClean final.regions = true ∧ liveWords final.regions = 0 := by
  obtain ⟨final, hrun, hclean⟩ := multi_branch_allocated p n base0 base1 0 0 hv hm0 hm1 hdisj hcap hword
  rw [if_pos ⟨rfl, rfl⟩] at hrun
  exact ⟨final, hrun, (hclean ⟨rfl, rfl⟩).1, (hclean ⟨rfl, rfl⟩).2⟩

/-- Release-failure specialization of `multi_branch_allocated`: if either
`munmap` returns nonzero, `runMultiBranch` yields `Outcome.releaseError`.

Topic: heap-machine model -/
theorem multi_branch_release_error (p : MultiBranchPlan) (n base0 base1 u1 u0 : Nat)
    (hv : multiBranchValid p = true)
    (hm0 : ValidMapping (n + p.pad0) base0)
    (hm1 : ValidMapping (n + p.pad1) base1)
    (hdisj : rangesDisjoint base1 (n + p.pad1) base0 (n + p.pad0))
    (hcap : (n + p.pad0) + (n + p.pad1) ≤ maxWords)
    (hword : branchExpected p n < wordLimit)
    (hfail : u1 ≠ 0 ∨ u0 ≠ 0) :
    ∃ final, runMultiBranch p n base0 base1 u1 u0 = some (.releaseError, final) := by
  obtain ⟨final, hrun, _⟩ := multi_branch_allocated p n base0 base1 u1 u0 hv hm0 hm1 hdisj hcap hword
  have hnb : ¬ (u1 = 0 ∧ u0 = 0) := by
    intro h
    cases hfail with
    | inl h1 => exact h1 h.1
    | inr h0 => exact h0 h.2
  rw [if_neg hnb] at hrun
  exact ⟨final, hrun⟩

-- ----------------------------------------------------------------------------
-- M8.8 Multi-Mapping Bounded Loop Plan with Verified Interval Indexing
-- ----------------------------------------------------------------------------

/-- Verified two-mapping bounded loop plan: allocates mappings `m0` (`n + pad0`)
and `m1` (`n + pad1`), runs `n` iterations of `if state < pivot then state + inc
else state - dec` writing `m0[state] = state` on every iteration, writes and
reads `m0[finalState] = finalState + k0` and `m1[n] = n + k1`, and releases
`m1` then `m0` deterministically (with partial-alloc unwind on `m1` failure).

Topic: heap-machine model -/
structure MultiLoopPlan where
  pad0 : Nat
  pad1 : Nat
  seed : Nat
  lo : Nat
  hi : Nat
  pivot : Nat
  inc : Nat
  dec : Nat
  k0 : Nat
  k1 : Nat
  deriving DecidableEq, Repr

/-- Single loop-step update matching `custom_loop` interval-verified branching.

Topic: heap-machine model -/
def loopStepVal (p : MultiLoopPlan) (s : Nat) : Nat :=
  if s < p.pivot then s + p.inc else s - p.dec

/-- Pure mathematical evaluation of `steps` loop iterations starting from `s`.

Topic: heap-machine model -/
def loopEval (p : MultiLoopPlan) : Nat → Nat → Nat
  | 0, s => s
  | k + 1, s => loopEval p k (loopStepVal p s)

/-- Structured admissibility invariants for `MultiLoopPlan`.

Topic: heap-machine model -/
structure MultiLoopOk (p : MultiLoopPlan) : Prop where
  pad0Pos : 1 ≤ p.pad0
  pad0Max : p.pad0 ≤ 127
  pad1Pos : 1 ≤ p.pad1
  pad1Max : p.pad1 ≤ 127
  seedLo : p.lo ≤ p.seed
  seedHi : p.seed ≤ p.hi
  hiLtPad0 : p.hi < p.pad0
  pivotGtLo : p.lo < p.pivot
  pivotLeHi : p.pivot ≤ p.hi
  incMax : p.inc ≤ 127
  decMax : p.dec ≤ 127
  seedMax : p.seed ≤ 127
  pivotMax : p.pivot ≤ 127
  k0Max : p.k0 ≤ 127
  k1Max : p.k1 ≤ 127
  incBound : (p.pivot - 1) + p.inc ≤ p.hi
  decLePivot : p.dec ≤ p.pivot
  decLoBound : p.lo ≤ p.pivot - p.dec

/-- Static admissibility predicate for `MultiLoopPlan`: proves interval
initialization (`lo ≤ seed ≤ hi`), preservation on both branches
(`[lo, pivot-1] + inc ⊆ [lo, hi]` and `[pivot, hi] - dec ⊆ [lo, hi]`), strict
in-bounds indexing (`hi < pad0`), and compact signed8 native immediates.

Topic: heap-machine model -/
def multiLoopValid (p : MultiLoopPlan) : Bool :=
  decide (1 ≤ p.pad0) && decide (p.pad0 ≤ 127) &&
  decide (1 ≤ p.pad1) && decide (p.pad1 ≤ 127) &&
  decide (p.lo ≤ p.seed) && decide (p.seed ≤ p.hi) &&
  decide (p.hi < p.pad0) &&
  decide (p.lo < p.pivot) && decide (p.pivot ≤ p.hi) &&
  decide (p.inc ≤ 127) && decide (p.dec ≤ 127) &&
  decide (p.seed ≤ 127) && decide (p.pivot ≤ 127) &&
  decide (p.k0 ≤ 127) && decide (p.k1 ≤ 127) &&
  decide ((p.pivot - 1) + p.inc ≤ p.hi) &&
  decide (p.dec ≤ p.pivot) &&
  decide (p.lo ≤ p.pivot - p.dec)

/-- Soundness of `multiLoopValid`: extracts all `MultiLoopOk` obligations in
linear time with zero axioms.

Topic: heap-machine model -/
theorem multiLoopValid_sound (p : MultiLoopPlan) (hv : multiLoopValid p = true) :
    MultiLoopOk p := by
  unfold multiLoopValid at hv
  have ⟨h17, h18⟩ := bool_and_split hv
  have ⟨h16, h17b⟩ := bool_and_split h17
  have ⟨h15, h16b⟩ := bool_and_split h16
  have ⟨h14, h15b⟩ := bool_and_split h15
  have ⟨h13, h14b⟩ := bool_and_split h14
  have ⟨h12, h13b⟩ := bool_and_split h13
  have ⟨h11, h12b⟩ := bool_and_split h12
  have ⟨h10, h11b⟩ := bool_and_split h11
  have ⟨h9, h10b⟩ := bool_and_split h10
  have ⟨h8, h9b⟩ := bool_and_split h9
  have ⟨h7, h8b⟩ := bool_and_split h8
  have ⟨h6, h7b⟩ := bool_and_split h7
  have ⟨h5, h6b⟩ := bool_and_split h6
  have ⟨h4, h5b⟩ := bool_and_split h5
  have ⟨h3, h4b⟩ := bool_and_split h4
  have ⟨h2, h3b⟩ := bool_and_split h3
  have ⟨h1, h2b⟩ := bool_and_split h2
  exact ⟨of_decide_eq_true h1, of_decide_eq_true h2b, of_decide_eq_true h3b,
    of_decide_eq_true h4b, of_decide_eq_true h5b, of_decide_eq_true h6b,
    of_decide_eq_true h7b, of_decide_eq_true h8b, of_decide_eq_true h9b,
    of_decide_eq_true h10b, of_decide_eq_true h11b, of_decide_eq_true h12b,
    of_decide_eq_true h13b, of_decide_eq_true h14b, of_decide_eq_true h15b,
    of_decide_eq_true h16b, of_decide_eq_true h17b, of_decide_eq_true h18⟩

/-- Exact mathematical scalar result of `MultiLoopPlan` at runtime input `n`.

Topic: heap-machine model -/
def loopExpected (p : MultiLoopPlan) (n : Nat) : Nat :=
  (loopEval p n p.seed + p.k0) + (n + p.k1)

/-- Single-step interval preservation for `loopStepVal`: any state in `[lo, hi]`
transitions to a state in `[lo, hi]` strictly below `pad0`.

Topic: heap-machine model -/
theorem loopStepVal_preserves (p : MultiLoopPlan) (s : Nat)
    (hv : multiLoopValid p = true) (hlo : p.lo ≤ s) (hhi : s ≤ p.hi) :
    p.lo ≤ loopStepVal p s ∧ loopStepVal p s ≤ p.hi ∧ loopStepVal p s < p.pad0 := by
  have hp := multiLoopValid_sound p hv
  unfold loopStepVal
  by_cases hlt : s < p.pivot
  · rw [if_pos hlt]
    have hsp : s ≤ p.pivot - 1 := Nat.le_sub_one_of_lt hlt
    have hub : s + p.inc ≤ p.hi := Nat.le_trans (Nat.add_le_add_right hsp p.inc) hp.incBound
    exact ⟨Nat.le_trans hlo (Nat.le_add_right s p.inc), hub, Nat.lt_of_le_of_lt hub hp.hiLtPad0⟩
  · rw [if_neg hlt]
    have hge : p.pivot ≤ s := Nat.le_of_not_lt hlt
    have hlb : p.lo ≤ s - p.dec := Nat.le_trans hp.decLoBound (Nat.sub_le_sub_right hge p.dec)
    have hub : s - p.dec ≤ p.hi := Nat.le_trans (Nat.sub_le s p.dec) hhi
    exact ⟨hlb, hub, Nat.lt_of_le_of_lt hub hp.hiLtPad0⟩

/-- Inductive interval invariant for `loopEval`: across any number of iterations
`steps`, `loopEval p steps s` remains within `[lo, hi]` and strictly `< pad0`.

Topic: heap-machine model -/
theorem loop_preserves_interval (p : MultiLoopPlan) (steps s : Nat)
    (hv : multiLoopValid p = true) (hlo : p.lo ≤ s) (hhi : s ≤ p.hi) :
    p.lo ≤ loopEval p steps s ∧ loopEval p steps s ≤ p.hi ∧ loopEval p steps s < p.pad0 := by
  induction steps generalizing s with
  | zero =>
    have hp := multiLoopValid_sound p hv
    exact ⟨hlo, hhi, Nat.lt_of_le_of_lt hhi hp.hiLtPad0⟩
  | succ k ih =>
    have h1 := loopStepVal_preserves p s hv hlo hhi
    exact ih (loopStepVal p s) h1.1 h1.2.1

/-- Execute `steps` bounded loop iterations writing `m0[state'] = state'` via
`writeAt` on every iteration, advancing `m0`'s linear owner token each step.

Topic: heap-machine model -/
def runLoopWrites (p : MultiLoopPlan) : Nat → Nat → Nat → MultiHeap → Option (Nat × Nat × MultiHeap)
  | 0, s, tok0, h => some (s, tok0, h)
  | k + 1, s, tok0, h => do
    let s' := loopStepVal p s
    let (tok0', h') ← writeAt h 0 tok0 s' s'
    runLoopWrites p k s' tok0' h'

/-- Inductive soundness of `runLoopWrites`: for any `steps` and valid two-mapping
heap `[r0, r1]` where `r0` has `n + p.pad0` words, every iteration writes in
bounds, leaves `r1` untouched, and yields `(loopEval p steps s, freshTok, [r0', r1])`.

Topic: heap-machine model -/
theorem runLoopWrites_ok (p : MultiLoopPlan) (steps s tok0 nextTok n : Nat)
    (r0 r1 : MultiRegion)
    (hv : multiLoopValid p = true)
    (hlo : p.lo ≤ s) (hhi : s ≤ p.hi)
    (hlive : r0.live = true) (hown : r0.owner = tok0) (hfree : r0.borrow = .free)
    (hcnt : r0.count = n + p.pad0)
    (halign : r0.base % 8 = 0) (hwrap : r0.base + 8 * r0.count < wordLimit) :
    ∃ r0' tok0' nextTok',
      runLoopWrites p steps s tok0 ⟨[r0, r1], nextTok⟩ =
        some (loopEval p steps s, tok0', ⟨[r0', r1], nextTok'⟩) ∧
      r0'.base = r0.base ∧ r0'.count = r0.count ∧ r0'.live = true ∧
      r0'.owner = tok0' ∧ r0'.borrow = .free := by
  induction steps generalizing s tok0 nextTok r0 with
  | zero =>
    exact ⟨r0, tok0, nextTok, rfl, rfl, rfl, hlive, hown, hfree⟩
  | succ k ih =>
    have hstep := loopStepVal_preserves p s hv hlo hhi
    let s' := loopStepVal p s
    have hltCnt : s' < r0.count := by
      rw [hcnt]
      exact Nat.lt_of_lt_of_le hstep.2.2 (Nat.le_add_left p.pad0 n)
    have hvi : validIndex r0 s' := ⟨hltCnt, halign, hwrap⟩
    have hhp := multiLoopValid_sound p hv
    have hsLtWord : s' < wordLimit :=
      Nat.lt_of_lt_of_le hstep.2.2 (Nat.le_trans hhp.pad0Max (by decide : 127 ≤ wordLimit))
    let r0Next : MultiRegion :=
      { r0 with owner := nextTok, mem := fun j => if j = s' then some s' else r0.mem j }
    have hw : writeAt ⟨[r0, r1], nextTok⟩ 0 tok0 s' s' =
        some (nextTok, ⟨[r0Next, r1], nextTok + 1⟩) := by
      unfold writeAt
      change (if (r0.live && heapCanWrite r0.owner tok0 r0.borrow && decide (validIndex r0 s') && decide (s' < wordLimit)) = true
        then match r0.borrow with
          | .free => some (nextTok, MultiHeap.mk [r0Next, r1] (nextTok + 1))
          | .exclusive _ => some (tok0, MultiHeap.mk [{ r0 with mem := fun j => if j = s' then some s' else r0.mem j }, r1] nextTok)
          | .shared _ => none
        else none) = some (nextTok, MultiHeap.mk [r0Next, r1] (nextTok + 1))
      rw [hlive, hown, hfree, decide_eq_true hvi, decide_eq_true hsLtWord]
      change (if (true && (tok0 == tok0) && true && true) = true then _ else none) = _
      rw [nat_beq_self tok0]
      rfl
    obtain ⟨r0', tok0', nextTok', hrec, hb, hc, hl, ho, hf⟩ :=
      ih s' nextTok (nextTok + 1) r0Next hstep.1 hstep.2.1 hlive rfl hfree hcnt halign hwrap
    refine ⟨r0', tok0', nextTok', ?_, hb, hc, hl, ho, hf⟩
    unfold runLoopWrites
    change (Option.bind (writeAt ⟨[r0, r1], nextTok⟩ 0 tok0 s' s')
      (fun x => runLoopWrites p k s' x.1 x.2)) = _
    rw [hw]
    exact hrec

/-- Abstract execution of `MultiLoopPlan` over `MultiHeap`: allocates two
disjoint mappings (unwinding `m0` if `m1` fails), runs `n` bounds-checked heap
loop iterations, writes/reads final checked indices on `m0` and `m1`, and
releases `m1` then `m0` deterministically.

Topic: heap-machine model -/
def runMultiLoop (p : MultiLoopPlan) (n raw0 raw1 u1 u0 : Nat) :
    Option (Outcome × MultiHeap) :=
  match allocRegion emptyMultiHeap (n + p.pad0) raw0 with
  | none => none
  | some (.failed, h0) => some (.allocError, h0)
  | some (.ok m0 t0, h0) =>
    match allocRegion h0 (n + p.pad1) raw1 with
    | none => none
    | some (.failed, _) =>
      match releaseRegion h0 m0 t0 u0 with
      | none => none
      | some (ok0, hUnw) =>
        if ok0 then some (.allocError, hUnw) else some (.releaseError, hUnw)
    | some (.ok m1 t1, h1) =>
      match transferRegion h1 m0 t0 with
      | none => none
      | some (t0', h2) =>
        match transferRegion h2 m1 t1 with
        | none => none
        | some (t1', h3) =>
          match runLoopWrites p n p.seed t0' h3 with
          | none => none
          | some (finalState, t0Loop, hLoop) =>
            match writeAt hLoop m0 t0Loop finalState (finalState + p.k0) with
            | none => none
            | some (t0w, h4) =>
              match writeAt h4 m1 t1' n (n + p.k1) with
              | none => none
              | some (t1w, h5) =>
                match readAt h5 m0 t0w finalState with
                | none => none
                | some v0 =>
                  match readAt h5 m1 t1w n with
                  | none => none
                  | some v1 =>
                    if v0 + v1 < wordLimit then
                      match releaseRegion h5 m1 t1w u1 with
                      | none => none
                      | some (ok1, h6) =>
                        if ok1 then
                          match releaseRegion h6 m0 t0w u0 with
                          | none => none
                          | some (ok0, h7) =>
                            if ok0 then some (.success (v0 + v1), h7) else some (.releaseError, h7)
                        else some (.releaseError, h6)
                    else none

/-- First-allocation failure on `runMultiLoop` exits cleanly (`allClean = true`).

Topic: heap-machine model -/
theorem multi_loop_alloc0_error_clean (p : MultiLoopPlan) (n raw0 raw1 u1 u0 : Nat)
    (hpos : 0 < n + p.pad0) (hcap : n + p.pad0 ≤ maxWords) (herr : errorFloor ≤ raw0) :
    runMultiLoop p n raw0 raw1 u1 u0 = some (.allocError, emptyMultiHeap) ∧
    allClean emptyMultiHeap.regions = true := by
  have hnot : ¬ (n + p.pad0 = 0 ∨ liveWords emptyMultiHeap.regions + (n + p.pad0) > maxWords) := by
    intro hc
    cases hc with
    | inl hz => exact Nat.ne_of_gt hpos hz
    | inr hgt =>
      change 0 + (n + p.pad0) > maxWords at hgt
      rw [Nat.zero_add] at hgt
      exact Nat.not_le_of_gt hgt hcap
  have ha0 : allocRegion emptyMultiHeap (n + p.pad0) raw0 = some (.failed, emptyMultiHeap) := by
    unfold allocRegion
    rw [if_neg hnot, if_pos herr]
  refine ⟨?_, rfl⟩
  unfold runMultiLoop
  rw [ha0]

/-- Partial-allocation failure unwind on `runMultiLoop`: when mapping 0 succeeds
and mapping 1 fails, mapping 0 is unmapped deterministically (`allClean = true`
when `u0 = 0`, `Outcome.releaseError` when `u0 ≠ 0`).

Topic: heap-machine model -/
theorem multi_loop_alloc1_unwind (p : MultiLoopPlan) (n base0 raw1 u1 u0 : Nat)
    (hm0 : ValidMapping (n + p.pad0) base0)
    (hpos1 : 0 < n + p.pad1)
    (hcap : (n + p.pad0) + (n + p.pad1) ≤ maxWords)
    (herr1 : errorFloor ≤ raw1) :
    ∃ final, runMultiLoop p n base0 raw1 u1 u0 =
        some (if u0 = 0 then .allocError else .releaseError, final) ∧
      (u0 = 0 → allClean final.regions = true ∧ liveWords final.regions = 0) := by
  have hnot0 : ¬ (n + p.pad0 = 0 ∨ liveWords emptyMultiHeap.regions + (n + p.pad0) > maxWords) := by
    intro hc
    cases hc with
    | inl hz => exact Nat.ne_of_gt hm0.1 hz
    | inr hgt =>
      change 0 + (n + p.pad0) > maxWords at hgt
      rw [Nat.zero_add] at hgt
      exact Nat.not_le_of_gt hgt hm0.2.1
  let reg0 : MultiRegion := ⟨base0, n + p.pad0, 0, .free, fun _ => none, true⟩
  let h0 : MultiHeap := ⟨[reg0], 1⟩
  have ha0 : allocRegion emptyMultiHeap (n + p.pad0) base0 = some (.ok 0 0, h0) := by
    unfold allocRegion
    rw [if_neg hnot0, if_neg (Nat.not_le_of_gt hm0.2.2.1), if_pos ⟨hm0, trivial⟩]
    rfl
  have hnot1 : ¬ (n + p.pad1 = 0 ∨ liveWords h0.regions + (n + p.pad1) > maxWords) := by
    intro hc
    cases hc with
    | inl hz => exact Nat.ne_of_gt hpos1 hz
    | inr hgt =>
      change ((n + p.pad0) + 0) + (n + p.pad1) > maxWords at hgt
      rw [Nat.add_zero] at hgt
      exact Nat.not_le_of_gt hgt hcap
  have ha1 : allocRegion h0 (n + p.pad1) raw1 = some (.failed, h0) := by
    unfold allocRegion
    rw [if_neg hnot1, if_pos herr1]
  by_cases hu : u0 = 0
  · refine ⟨⟨[{ reg0 with live := false }], 1⟩, ?_, fun _ => ⟨rfl, rfl⟩⟩
    unfold runMultiLoop
    rw [ha0]; dsimp only
    rw [ha1]; dsimp only
    rw [hu]
    rfl
  · have hrel : releaseRegion h0 0 0 u0 = some (false, h0) := by
      unfold releaseRegion
      change (if true = true then
        if u0 = 0 then some (true, MultiHeap.mk [{ reg0 with live := false }] 1) else some (false, h0)
      else none) = _
      rw [if_pos rfl, if_neg hu]
    refine ⟨h0, ?_, fun hcontra => False.elim (hu hcontra)⟩
    unfold runMultiLoop
    rw [ha0]; dsimp only
    rw [ha1]; dsimp only
    rw [hrel]; dsimp only
    rw [if_neg hu]
    rfl

/-- Full symbolic execution theorem for `runMultiLoop`: covers all `n` loop
iterations, proves every iteration and post-loop access is in-bounds, returns
`Outcome.success (loopExpected p n)` with `allClean = true ∧ liveWords = 0` on
successful release, and returns `Outcome.releaseError` on any release failure.

Topic: heap-machine model -/
theorem multi_loop_allocated (p : MultiLoopPlan) (n base0 base1 u1 u0 : Nat)
    (hv : multiLoopValid p = true)
    (hm0 : ValidMapping (n + p.pad0) base0)
    (hm1 : ValidMapping (n + p.pad1) base1)
    (hdisj : rangesDisjoint base1 (n + p.pad1) base0 (n + p.pad0))
    (hcap : (n + p.pad0) + (n + p.pad1) ≤ maxWords)
    (hword : loopExpected p n < wordLimit) :
    ∃ final, runMultiLoop p n base0 base1 u1 u0 =
        some (if u1 = 0 ∧ u0 = 0 then .success (loopExpected p n) else .releaseError, final) ∧
      (u1 = 0 ∧ u0 = 0 → allClean final.regions = true ∧ liveWords final.regions = 0) := by
  have hp := multiLoopValid_sound p hv
  have hnot0 : ¬ (n + p.pad0 = 0 ∨ liveWords emptyMultiHeap.regions + (n + p.pad0) > maxWords) := by
    intro hc
    cases hc with
    | inl hz => exact Nat.ne_of_gt hm0.1 hz
    | inr hgt =>
      change 0 + (n + p.pad0) > maxWords at hgt
      rw [Nat.zero_add] at hgt
      exact Nat.not_le_of_gt hgt hm0.2.1
  let reg0 : MultiRegion := ⟨base0, n + p.pad0, 0, .free, fun _ => none, true⟩
  let h0 : MultiHeap := ⟨[reg0], 1⟩
  have ha0 : allocRegion emptyMultiHeap (n + p.pad0) base0 = some (.ok 0 0, h0) := by
    unfold allocRegion
    rw [if_neg hnot0, if_neg (Nat.not_le_of_gt hm0.2.2.1), if_pos ⟨hm0, trivial⟩]
    rfl
  have hnot1 : ¬ (n + p.pad1 = 0 ∨ liveWords h0.regions + (n + p.pad1) > maxWords) := by
    intro hc
    cases hc with
    | inl hz => exact Nat.ne_of_gt hm1.1 hz
    | inr hgt =>
      change ((n + p.pad0) + 0) + (n + p.pad1) > maxWords at hgt
      rw [Nat.add_zero] at hgt
      exact Nat.not_le_of_gt hgt hcap
  let reg1 : MultiRegion := ⟨base1, n + p.pad1, 1, .free, fun _ => none, true⟩
  let h1 : MultiHeap := ⟨[reg0, reg1], 2⟩
  have ha1 : allocRegion h0 (n + p.pad1) base1 = some (.ok 1 1, h1) := by
    unfold allocRegion
    rw [if_neg hnot1, if_neg (Nat.not_le_of_gt hm1.2.2.1), if_pos ⟨hm1, ⟨hdisj, trivial⟩⟩]
    rfl
  let reg0t : MultiRegion := { reg0 with owner := 2 }
  let reg1t : MultiRegion := { reg1 with owner := 3 }
  let h3 : MultiHeap := ⟨[reg0t, reg1t], 4⟩
  have htr : transferRegion h1 0 0 = some (2, ⟨[reg0t, reg1], 3⟩) := rfl
  have htr1 : transferRegion ⟨[reg0t, reg1], 3⟩ 1 1 = some (3, h3) := rfl
  obtain ⟨r0L, t0L, ntL, hloop, hbaseL, hcntL, hliveL, hownL, hfreeL⟩ :=
    runLoopWrites_ok p n p.seed 2 4 n reg0t reg1t hv hp.seedLo hp.seedHi
      rfl rfl rfl rfl hm0.2.2.2.1 hm0.2.2.2.2
  let fs := loopEval p n p.seed
  have hfsInv := loop_preserves_interval p n p.seed hv hp.seedLo hp.seedHi
  have hfsLt : fs < r0L.count := by
    rw [hcntL]
    exact Nat.lt_of_lt_of_le hfsInv.2.2 (Nat.le_add_left p.pad0 n)
  have hvi0 : validIndex r0L fs := ⟨hfsLt, hbaseL.symm ▸ hm0.2.2.2.1, hbaseL.symm ▸ hcntL.symm ▸ hm0.2.2.2.2⟩
  have hnLt1 : n < n + p.pad1 := Nat.lt_add_of_pos_right hp.pad1Pos
  have hvi1 : validIndex reg1t n := ⟨hnLt1, hm1.2.2.2.1, hm1.2.2.2.2⟩
  have hw0 : fs + p.k0 < wordLimit :=
    Nat.lt_of_le_of_lt (Nat.le_add_right (fs + p.k0) (n + p.k1)) hword
  have hw1 : n + p.k1 < wordLimit :=
    Nat.lt_of_le_of_lt (Nat.le_add_left (n + p.k1) (fs + p.k0)) hword
  let r0w : MultiRegion :=
    { r0L with owner := ntL, mem := fun j => if j = fs then some (fs + p.k0) else r0L.mem j }
  let reg1w : MultiRegion :=
    { reg1t with owner := ntL + 1, mem := fun j => if j = n then some (n + p.k1) else none }
  let h4 : MultiHeap := ⟨[r0w, reg1t], ntL + 1⟩
  let h5 : MultiHeap := ⟨[r0w, reg1w], ntL + 2⟩
  have hvw0 : writeAt ⟨[r0L, reg1t], ntL⟩ 0 t0L fs (fs + p.k0) = some (ntL, h4) := by
    unfold writeAt
    change (if (r0L.live && heapCanWrite r0L.owner t0L r0L.borrow && decide (validIndex r0L fs) && decide (fs + p.k0 < wordLimit)) = true
      then match r0L.borrow with
        | .free => some (ntL, h4)
        | .exclusive _ => _
        | .shared _ => none
      else none) = some (ntL, h4)
    rw [hliveL, hownL, hfreeL, decide_eq_true hvi0, decide_eq_true hw0]
    change (if (true && (t0L == t0L) && true && true) = true then some (ntL, h4) else none) = _
    rw [nat_beq_self t0L]
    rfl
  have hvw1 : writeAt h4 1 3 n (n + p.k1) = some (ntL + 1, h5) := by
    unfold writeAt
    change (if (true && (3 == 3) && decide (validIndex reg1t n) && decide (n + p.k1 < wordLimit)) = true
      then some (ntL + 1, h5) else none) = some (ntL + 1, h5)
    rw [decide_eq_true hvi1, decide_eq_true hw1]
    rfl
  have hri0 : readAt h5 0 ntL fs = some (fs + p.k0) := by
    unfold readAt
    change (if (r0L.live && heapCanRead ntL ntL r0L.borrow && decide (validIndex r0w fs)) = true then
      match (if fs = fs then some (fs + p.k0) else r0L.mem fs) with
      | some v => if v < wordLimit then some v else none
      | none => none
    else none) = some (fs + p.k0)
    rw [hliveL, hfreeL, decide_eq_true (show validIndex r0w fs from hvi0)]
    change (if (true && (ntL == ntL) && true) = true then
      match (if fs = fs then some (fs + p.k0) else r0L.mem fs) with
      | some v => if v < wordLimit then some v else none
      | none => none
    else none) = some (fs + p.k0)
    rw [nat_beq_self ntL]
    change (if true = true then
      match (if fs = fs then some (fs + p.k0) else r0L.mem fs) with
      | some v => if v < wordLimit then some v else none
      | none => none
    else none) = some (fs + p.k0)
    rw [if_pos rfl, if_pos rfl]
    exact if_pos hw0
  have hri1 : readAt h5 1 (ntL + 1) n = some (n + p.k1) := by
    unfold readAt
    change (if (true && ((ntL + 1) == (ntL + 1)) && decide (validIndex reg1w n)) = true then
      match (if n = n then some (n + p.k1) else none) with
      | some v => if v < wordLimit then some v else none
      | none => none
    else none) = some (n + p.k1)
    rw [nat_beq_self (ntL + 1), decide_eq_true (show validIndex reg1w n from hvi1)]
    change (if true = true then
      match (if n = n then some (n + p.k1) else none) with
      | some v => if v < wordLimit then some v else none
      | none => none
    else none) = some (n + p.k1)
    rw [if_pos rfl, if_pos rfl]
    exact if_pos hw1
  have hbody : runMultiLoop p n base0 base1 u1 u0 =
      match releaseRegion h5 1 (ntL + 1) u1 with
      | none => none
      | some (ok1, h6) =>
        if ok1 then
          match releaseRegion h6 0 ntL u0 with
          | none => none
          | some (ok0, h7) =>
            if ok0 then some (Outcome.success (loopExpected p n), h7) else some (Outcome.releaseError, h7)
        else some (Outcome.releaseError, h6) := by
    unfold runMultiLoop
    rw [ha0]; dsimp only
    rw [ha1]; dsimp only
    rw [htr]; dsimp only
    rw [htr1]; dsimp only
    rw [hloop]; dsimp only
    rw [hvw0]; dsimp only
    rw [hvw1]; dsimp only
    rw [hri0]; dsimp only
    rw [hri1]; dsimp only
    have hsum : (fs + p.k0) + (n + p.k1) = loopExpected p n := rfl
    rw [hsum, if_pos hword]
  let h6 : MultiHeap := ⟨[r0w, { reg1w with live := false }], ntL + 2⟩
  let h7 : MultiHeap := ⟨[{ r0w with live := false }, { reg1w with live := false }], ntL + 2⟩
  by_cases hu1 : u1 = 0
  · have hrel1 : releaseRegion h5 1 (ntL + 1) u1 = some (true, h6) := by
      rw [hu1]
      unfold releaseRegion
      change (if (true && ((ntL + 1) == (ntL + 1)) && (HeapBorrow.free == HeapBorrow.free)) = true then
        if 0 = 0 then some (true, h6) else some (false, h5)
      else none) = _
      rw [nat_beq_self (ntL + 1)]
      rfl
    by_cases hu0 : u0 = 0
    · have hrel0 : releaseRegion h6 0 ntL u0 = some (true, h7) := by
        rw [hu0]
        unfold releaseRegion
        change (if (r0L.live && (ntL == ntL) && (r0L.borrow == HeapBorrow.free)) = true then
          if 0 = 0 then some (true, h7) else some (false, h6)
        else none) = _
        rw [hliveL, hfreeL, nat_beq_self ntL]
        rfl
      refine ⟨h7, ?_, fun _ => ⟨rfl, rfl⟩⟩
      rw [hbody, hrel1]; dsimp only
      rw [if_pos rfl, hrel0]; dsimp only
      rw [if_pos rfl, if_pos ⟨hu1, hu0⟩]
    · have hrel0 : releaseRegion h6 0 ntL u0 = some (false, h6) := by
        unfold releaseRegion
        change (if (r0L.live && (ntL == ntL) && (r0L.borrow == HeapBorrow.free)) = true then
          if u0 = 0 then some (true, h7) else some (false, h6)
        else none) = _
        rw [hliveL, hfreeL, nat_beq_self ntL]
        change (if true = true then if u0 = 0 then some (true, h7) else some (false, h6) else none) = _
        rw [if_pos rfl, if_neg hu0]
      have hnb : ¬ (u1 = 0 ∧ u0 = 0) := fun h => hu0 h.2
      refine ⟨h6, ?_, fun h => False.elim (hnb h)⟩
      rw [hbody, hrel1]; dsimp only
      rw [if_pos rfl, hrel0]; dsimp only
      rw [if_neg hnb]
      rfl
  · have hrel1 : releaseRegion h5 1 (ntL + 1) u1 = some (false, h5) := by
      unfold releaseRegion
      change (if (true && ((ntL + 1) == (ntL + 1)) && (HeapBorrow.free == HeapBorrow.free)) = true then
        if u1 = 0 then some (true, h6) else some (false, h5)
      else none) = _
      rw [nat_beq_self (ntL + 1)]
      change (if true = true then if u1 = 0 then some (true, h6) else some (false, h5) else none) = _
      rw [if_pos rfl, if_neg hu1]
    have hnb : ¬ (u1 = 0 ∧ u0 = 0) := fun h => hu1 h.1
    refine ⟨h5, ?_, fun h => False.elim (hnb h)⟩
    rw [hbody, hrel1]; dsimp only
    rw [if_neg hnb]
    rfl

/-- Success specialization of `multi_loop_allocated`: on successful release of
both mappings, returns `Outcome.success (loopExpected p n)` with `allClean = true`
and `liveWords = 0`.

Topic: heap-machine model -/
theorem multi_loop_success_clean (p : MultiLoopPlan) (n base0 base1 : Nat)
    (hv : multiLoopValid p = true)
    (hm0 : ValidMapping (n + p.pad0) base0)
    (hm1 : ValidMapping (n + p.pad1) base1)
    (hdisj : rangesDisjoint base1 (n + p.pad1) base0 (n + p.pad0))
    (hcap : (n + p.pad0) + (n + p.pad1) ≤ maxWords)
    (hword : loopExpected p n < wordLimit) :
    ∃ final, runMultiLoop p n base0 base1 0 0 = some (.success (loopExpected p n), final) ∧
      allClean final.regions = true ∧ liveWords final.regions = 0 := by
  obtain ⟨final, hrun, hclean⟩ := multi_loop_allocated p n base0 base1 0 0 hv hm0 hm1 hdisj hcap hword
  rw [if_pos ⟨rfl, rfl⟩] at hrun
  exact ⟨final, hrun, (hclean ⟨rfl, rfl⟩).1, (hclean ⟨rfl, rfl⟩).2⟩

/-- Release-failure specialization of `multi_loop_allocated`.

Topic: heap-machine model -/
theorem multi_loop_release_error (p : MultiLoopPlan) (n base0 base1 u1 u0 : Nat)
    (hv : multiLoopValid p = true)
    (hm0 : ValidMapping (n + p.pad0) base0)
    (hm1 : ValidMapping (n + p.pad1) base1)
    (hdisj : rangesDisjoint base1 (n + p.pad1) base0 (n + p.pad0))
    (hcap : (n + p.pad0) + (n + p.pad1) ≤ maxWords)
    (hword : loopExpected p n < wordLimit)
    (hfail : u1 ≠ 0 ∨ u0 ≠ 0) :
    ∃ final, runMultiLoop p n base0 base1 u1 u0 = some (.releaseError, final) := by
  obtain ⟨final, hrun, _⟩ := multi_loop_allocated p n base0 base1 u1 u0 hv hm0 hm1 hdisj hcap hword
  have hnb : ¬ (u1 = 0 ∧ u0 = 0) := by
    intro h
    cases hfail with
    | inl h1 => exact h1 h.1
    | inr h0 => exact h0 h.2
  rw [if_neg hnb] at hrun
  exact ⟨final, hrun⟩

-- ----------------------------------------------------------------------------
-- M8.8 Independent x86-64 Machine-Code Encoders & Exact Template Decoders
-- ----------------------------------------------------------------------------

/-- Little-endian 4-byte unsigned encoding for 32-bit x86-64 immediates and
relative `call` displacements.

Topic: heap-machine model -/
def le4 (n : Nat) : List Nat :=
  [n % 256, (n / 256) % 256, (n / 65536) % 256, (n / 16777216) % 256]

/-- Signed 8-bit two's-complement relative jump displacement from `fromNext` to
`target`.

Topic: heap-machine model -/
def rel8 (fromNext target : Nat) : Nat :=
  if fromNext ≤ target then (target - fromNext) % 256
  else (256 - (fromNext - target) % 256) % 256

/-- Signed 32-bit two's-complement relative `call` displacement from `fromNext`
to `target`.

Topic: heap-machine model -/
def rel32 (fromNext target : Nat) : List Nat :=
  if fromNext ≤ target then le4 (target - fromNext)
  else le4 (4294967296 - (fromNext - target) % 4294967296)

/-- Encode `mov [r14 + idx], rax` (mapping 0 store).

Topic: heap-machine model -/
def encStoreM0 : HeapIdx → List Nat
  | .const 0 => [73, 137, 6]
  | .const c => [73, 137, 70, 8 * c]
  | .inputPlus 0 => [73, 137, 4, 222]
  | .inputPlus c => [73, 137, 68, 222, 8 * c]

/-- Encode `mov rax, [r14 + idx]` (mapping 0 load).

Topic: heap-machine model -/
def encLoadM0 : HeapIdx → List Nat
  | .const 0 => [73, 139, 6]
  | .const c => [73, 139, 70, 8 * c]
  | .inputPlus 0 => [73, 139, 4, 222]
  | .inputPlus c => [73, 139, 68, 222, 8 * c]

/-- Encode `mov [r15 + idx], rax` (mapping 1 store).

Topic: heap-machine model -/
def encStoreM1 : HeapIdx → List Nat
  | .const 0 => [73, 137, 7]
  | .const c => [73, 137, 71, 8 * c]
  | .inputPlus 0 => [73, 137, 4, 223]
  | .inputPlus c => [73, 137, 68, 223, 8 * c]

/-- Encode `add rax, [r15 + idx]` (mapping 1 read + accumulate).

Topic: heap-machine model -/
def encAddM1 : HeapIdx → List Nat
  | .const 0 => [73, 3, 7]
  | .const c => [73, 3, 71, 8 * c]
  | .inputPlus 0 => [73, 3, 4, 223]
  | .inputPlus c => [73, 3, 68, 223, 8 * c]

/-- Encode `lea rax, [rbx + k]` for `0 ≤ k ≤ 127`.

Topic: heap-machine model -/
def encLeaRaxRbx (k : Nat) : List Nat :=
  [72, 141, 67, k]

/-- Encode `cmp rbx, pivot` using signed8 when `pivot ≤ 127` else signed32.

Topic: heap-machine model -/
def encCmpRbx (pivot : Nat) : List Nat :=
  if pivot ≤ 127 then [72, 131, 251, pivot]
  else [72, 129, 251] ++ le4 pivot

/-- Encode one conditional arm body (store m0, store m1, read m0, add m1).

Topic: heap-machine model -/
def encBranchArm (arm : BranchArm) : List Nat :=
  encLeaRaxRbx arm.k0 ++ encStoreM0 arm.idx0 ++
  encLeaRaxRbx arm.k1 ++ encStoreM1 arm.idx1 ++
  encLoadM0 arm.idx0 ++ encAddM1 arm.idx1

/-- Exact shared Linux x86-64 `do_mmap` helper bytes (`rsi` = word count, shifts
by 3, issues anonymous private RW `mmap` syscall 9, compares against `-4095`).

Topic: heap-machine model -/
def doMmapBytes : List Nat :=
  [72, 193, 230, 3, 49, 255, 106, 3, 90, 106, 34, 65, 90, 106, 255, 65, 88,
   69, 49, 201, 106, 9, 88, 15, 5, 72, 61, 1, 240, 255, 255, 195]

/-- Exact shared Linux x86-64 error exit block (`alloc_fail`: exit(3);
`release_fail`: exit(4)).

Topic: heap-machine model -/
def exitHandlersBytes : List Nat :=
  [106, 3, 95, 106, 60, 88, 15, 5, 106, 4, 95, 235, 246]

/-- Exact independent x86-64 core byte template for `MultiBranchPlan`,
including exact `do_mmap`, `do_munmap`, partial-alloc unwind, conditional branch
offsets, checked memory operands, and exit statuses 3 and 4.

Topic: heap-machine model -/
def encodeMultiBranchCore (p : MultiBranchPlan) : List Nat :=
  let cmpBytes := encCmpRbx p.pivot
  let thenBody := encBranchArm p.thenArm
  let elseBody := encBranchArm p.elseArm
  let preLen := 2 + 15 + 15
  let elseOff := preLen + cmpBytes.length + 2 + thenBody.length + 2
  let joinOff := elseOff + elseBody.length
  let unwindOff := joinOff + 24
  let allocFailOff := unwindOff + 9
  let releaseFailOff := allocFailOff + 8
  let doMmapOff := allocFailOff + 13
  let doMunmapOff := doMmapOff + 32
  let doneOff := doMunmapOff + 11
  let alloc0 :=
    [72, 141, 115, p.pad0, 232] ++ rel32 11 doMmapOff ++
    [115, rel8 13 allocFailOff, 86, 73, 137, 198]
  let alloc1 :=
    [72, 141, 115, p.pad1, 232] ++ rel32 26 doMmapOff ++
    [115, rel8 28 unwindOff, 86, 73, 137, 199]
  let condJump := cmpBytes ++ [115, rel8 (preLen + cmpBytes.length + 2) elseOff]
  let thenPart := thenBody ++ [235, rel8 elseOff joinOff]
  let joinPart :=
    [72, 147, 76, 137, 255, 94, 232] ++ rel32 (joinOff + 11) doMunmapOff ++
    [76, 137, 247, 94, 232] ++ rel32 (joinOff + 20) doMunmapOff ++
    [72, 147, 235, rel8 unwindOff doneOff]
  let unwindPart :=
    [76, 137, 247, 94, 232] ++ rel32 (unwindOff + 9) doMunmapOff
  let doMunmap :=
    [106, 11, 88, 15, 5, 72, 133, 192, 117, rel8 (doMunmapOff + 10) releaseFailOff, 195]
  [72, 147] ++ alloc0 ++ alloc1 ++ condJump ++ thenPart ++ elseBody ++
    joinPart ++ unwindPart ++ exitHandlersBytes ++ doMmapBytes ++ doMunmap

/-- Parse a `mov [r14 + idx], rax` operand at byte offset `pos` in `bs`,
returning `(idx, nextPos)`.

Topic: heap-machine model -/
def parseStoreM0At (bs : List Nat) (pos : Nat) : Option (HeapIdx × Nat) := do
  let b0 ← bs[pos]?
  let b1 ← bs[pos + 1]?
  let b2 ← bs[pos + 2]?
  if b0 != 73 || b1 != 137 then none
  else if b2 == 6 then some (.const 0, pos + 3)
  else if b2 == 70 then do
    let d ← bs[pos + 3]?
    if d % 8 == 0 && d / 8 > 0 then some (.const (d / 8), pos + 4) else none
  else if b2 == 4 then do
    let s ← bs[pos + 3]?
    if s == 222 then some (.inputPlus 0, pos + 4) else none
  else if b2 == 68 then do
    let s ← bs[pos + 3]?
    let d ← bs[pos + 4]?
    if s == 222 && d % 8 == 0 && d / 8 > 0 then some (.inputPlus (d / 8), pos + 5) else none
  else none

/-- Parse a `mov [r15 + idx], rax` operand at byte offset `pos` in `bs`,
returning `(idx, nextPos)`.

Topic: heap-machine model -/
def parseStoreM1At (bs : List Nat) (pos : Nat) : Option (HeapIdx × Nat) := do
  let b0 ← bs[pos]?
  let b1 ← bs[pos + 1]?
  let b2 ← bs[pos + 2]?
  if b0 != 73 || b1 != 137 then none
  else if b2 == 7 then some (.const 0, pos + 3)
  else if b2 == 71 then do
    let d ← bs[pos + 3]?
    if d % 8 == 0 && d / 8 > 0 then some (.const (d / 8), pos + 4) else none
  else if b2 == 4 then do
    let s ← bs[pos + 3]?
    if s == 223 then some (.inputPlus 0, pos + 4) else none
  else if b2 == 68 then do
    let s ← bs[pos + 3]?
    let d ← bs[pos + 4]?
    if s == 223 && d % 8 == 0 && d / 8 > 0 then some (.inputPlus (d / 8), pos + 5) else none
  else none

/-- Parse one conditional branch arm starting at `pos` in `bs`, returning
`(arm, nextPos)`.

Topic: heap-machine model -/
def parseBranchArmAt (bs : List Nat) (pos : Nat) : Option (BranchArm × Nat) := do
  let k0 ← bs[pos + 3]?
  let (idx0, p1) ← parseStoreM0At bs (pos + 4)
  let k1 ← bs[p1 + 3]?
  let (idx1, p2) ← parseStoreM1At bs (p1 + 4)
  let loadLen := (encLoadM0 idx0).length + (encAddM1 idx1).length
  some (⟨idx0, k0, idx1, k1⟩, p2 + loadLen)

/-- Structural candidate extractor for `MultiBranchPlan` cores; validated
against `multiBranchValid` and `encodeMultiBranchCore` by `decodeMultiBranchCore`.

Topic: heap-machine model -/
def extractMultiBranchPlan (bs : List Nat) : Option MultiBranchPlan := do
  let pad0 ← bs[5]?
  let pad1 ← bs[20]?
  let cmpOp ← bs[33]?
  let (pivot, thenPos) ←
    if cmpOp == 131 then do
      let pv ← bs[35]?
      some (pv, 38)
    else if cmpOp == 129 then do
      let a ← bs[35]?
      let b ← bs[36]?
      let c ← bs[37]?
      let d ← bs[38]?
      some (a + 256 * b + 65536 * c + 16777216 * d, 41)
    else none
  let (thenArm, afterThen) ← parseBranchArmAt bs thenPos
  let (elseArm, _) ← parseBranchArmAt bs (afterThen + 2)
  some ⟨pad0, pad1, pivot, thenArm, elseArm⟩

/-- Independent exact byte-level decoder for `MultiBranchPlan` cores: extracts
parameters structurally, enforces `multiBranchValid`, and requires exact byte
equality with `encodeMultiBranchCore` across every opcode, register, syscall,
and jump/call offset.

Topic: heap-machine model -/
def decodeMultiBranchCore (bs : List Nat) : Option MultiBranchPlan :=
  match extractMultiBranchPlan bs with
  | none => none
  | some plan =>
    if multiBranchValid plan && bs == encodeMultiBranchCore plan then some plan else none

/-- Execute a decoded `MultiBranchPlan` byte core against `MultiHeap`.

Topic: heap-machine model -/
def decodedMultiBranchRun (bs : List Nat) (n raw0 raw1 u1 u0 : Nat) :
    Option (Outcome × MultiHeap) := do
  let p ← decodeMultiBranchCore bs
  runMultiBranch p n raw0 raw1 u1 u0

/-- Soundness of `decodeMultiBranchCore`: any decoded plan satisfies
`multiBranchValid p = true`.

Topic: heap-machine model -/
theorem decodeMultiBranchCore_valid (bs : List Nat) (p : MultiBranchPlan)
    (hd : decodeMultiBranchCore bs = some p) :
    multiBranchValid p = true := by
  unfold decodeMultiBranchCore at hd
  cases he : extractMultiBranchPlan bs with
  | none => rw [he] at hd; contradiction
  | some plan =>
    rw [he] at hd; dsimp only at hd
    by_cases hc : (multiBranchValid plan && bs == encodeMultiBranchCore plan) = true
    · rw [if_pos hc] at hd
      cases hd
      exact (bool_and_split hc).1
    · rw [if_neg hc] at hd; contradiction

/-- Decoded multi-mapping branch success theorem: for any byte sequence decoded
to `p`, valid disjoint mappings, bounded total words, and zero `munmap` returns,
execution yields `Outcome.success (branchExpected p n)` and `allClean = true`.

Topic: heap-machine model -/
theorem decoded_multi_branch_success (bs : List Nat) (p : MultiBranchPlan)
    (n base0 base1 : Nat)
    (hd : decodeMultiBranchCore bs = some p)
    (hm0 : ValidMapping (n + p.pad0) base0)
    (hm1 : ValidMapping (n + p.pad1) base1)
    (hdisj : rangesDisjoint base1 (n + p.pad1) base0 (n + p.pad0))
    (hcap : (n + p.pad0) + (n + p.pad1) ≤ maxWords)
    (hword : branchExpected p n < wordLimit) :
    ∃ final, decodedMultiBranchRun bs n base0 base1 0 0 =
        some (.success (branchExpected p n), final) ∧
      allClean final.regions = true ∧ liveWords final.regions = 0 := by
  unfold decodedMultiBranchRun
  rw [hd]
  exact multi_branch_success_clean p n base0 base1
    (decodeMultiBranchCore_valid bs p hd) hm0 hm1 hdisj hcap hword

/-- Decoded multi-mapping branch first-allocation failure theorem (`allClean = true`).

Topic: heap-machine model -/
theorem decoded_multi_branch_alloc0_error (bs : List Nat) (p : MultiBranchPlan)
    (n raw0 raw1 u1 u0 : Nat)
    (hd : decodeMultiBranchCore bs = some p)
    (hpos : 0 < n + p.pad0) (hcap : n + p.pad0 ≤ maxWords) (herr : errorFloor ≤ raw0) :
    decodedMultiBranchRun bs n raw0 raw1 u1 u0 = some (.allocError, emptyMultiHeap) ∧
    allClean emptyMultiHeap.regions = true := by
  unfold decodedMultiBranchRun
  rw [hd]
  exact multi_branch_alloc0_error_clean p n raw0 raw1 u1 u0 hpos hcap herr

/-- Decoded multi-mapping branch partial-allocation unwind theorem: when
mapping 1 fails, mapping 0 is unmapped deterministically (`allClean = true` if
`u0 = 0`, `releaseError` if `u0 ≠ 0`).

Topic: heap-machine model -/
theorem decoded_multi_branch_alloc1_unwind (bs : List Nat) (p : MultiBranchPlan)
    (n base0 raw1 u1 u0 : Nat)
    (hd : decodeMultiBranchCore bs = some p)
    (hm0 : ValidMapping (n + p.pad0) base0)
    (hpos1 : 0 < n + p.pad1)
    (hcap : (n + p.pad0) + (n + p.pad1) ≤ maxWords)
    (herr1 : errorFloor ≤ raw1) :
    ∃ final, decodedMultiBranchRun bs n base0 raw1 u1 u0 =
        some (if u0 = 0 then .allocError else .releaseError, final) ∧
      (u0 = 0 → allClean final.regions = true ∧ liveWords final.regions = 0) := by
  unfold decodedMultiBranchRun
  rw [hd]
  exact multi_branch_alloc1_unwind p n base0 raw1 u1 u0 hm0 hpos1 hcap herr1

/-- Decoded multi-mapping branch release-failure theorem.

Topic: heap-machine model -/
theorem decoded_multi_branch_release_error (bs : List Nat) (p : MultiBranchPlan)
    (n base0 base1 u1 u0 : Nat)
    (hd : decodeMultiBranchCore bs = some p)
    (hm0 : ValidMapping (n + p.pad0) base0)
    (hm1 : ValidMapping (n + p.pad1) base1)
    (hdisj : rangesDisjoint base1 (n + p.pad1) base0 (n + p.pad0))
    (hcap : (n + p.pad0) + (n + p.pad1) ≤ maxWords)
    (hword : branchExpected p n < wordLimit)
    (hfail : u1 ≠ 0 ∨ u0 ≠ 0) :
    ∃ final, decodedMultiBranchRun bs n base0 base1 u1 u0 = some (.releaseError, final) := by
  unfold decodedMultiBranchRun
  rw [hd]
  exact multi_branch_release_error p n base0 base1 u1 u0
    (decodeMultiBranchCore_valid bs p hd) hm0 hm1 hdisj hcap hword hfail

/-- Exact independent x86-64 core byte template for `MultiLoopPlan`, including
two `do_mmap` calls, partial-alloc unwind, bounded conditional loop writing
`m0[state] = state` on every iteration, post-loop checked writes/reads across
both mappings, LIFO `do_munmap`, and exit statuses 3 and 4.

Topic: heap-machine model -/
def encodeMultiLoopCore (p : MultiLoopPlan) : List Nat :=
  let seedBytes : List Nat := if p.seed == 0 then [49, 192] else [106, p.seed, 88]
  let preLen := 2 + 15 + 15
  let loopStart := preLen + 3 + seedBytes.length + 5
  let loopBody :=
    [72, 131, 248, p.pivot, 115, 6, 72, 131, 192, p.inc, 235, 4,
     72, 131, 232, p.dec, 73, 137, 4, 198, 73, 255, 204, 117, rel8 (loopStart + 25) loopStart]
  let postOff := loopStart + 25
  let postBody :=
    [72, 141, 80, p.k0, 73, 137, 20, 198,
     72, 141, 83, p.k1, 73, 137, 20, 223,
     73, 139, 4, 198, 73, 3, 4, 223]
  let joinOff := postOff + 24
  let unwindOff := joinOff + 24
  let allocFailOff := unwindOff + 9
  let releaseFailOff := allocFailOff + 8
  let doMmapOff := allocFailOff + 13
  let doMunmapOff := doMmapOff + 32
  let doneOff := doMunmapOff + 11
  let alloc0 :=
    [72, 141, 115, p.pad0, 232] ++ rel32 11 doMmapOff ++
    [115, rel8 13 allocFailOff, 86, 73, 137, 198]
  let alloc1 :=
    [72, 141, 115, p.pad1, 232] ++ rel32 26 doMmapOff ++
    [115, rel8 28 unwindOff, 86, 73, 137, 199]
  let loopInit := [73, 137, 220] ++ seedBytes ++ [77, 133, 228, 116, rel8 loopStart postOff]
  let joinPart :=
    [72, 147, 76, 137, 255, 94, 232] ++ rel32 (joinOff + 11) doMunmapOff ++
    [76, 137, 247, 94, 232] ++ rel32 (joinOff + 20) doMunmapOff ++
    [72, 147, 235, rel8 unwindOff doneOff]
  let unwindPart :=
    [76, 137, 247, 94, 232] ++ rel32 (unwindOff + 9) doMunmapOff
  let doMunmap :=
    [106, 11, 88, 15, 5, 72, 133, 192, 117, rel8 (doMunmapOff + 10) releaseFailOff, 195]
  [72, 147] ++ alloc0 ++ alloc1 ++ loopInit ++ loopBody ++ postBody ++
    joinPart ++ unwindPart ++ exitHandlersBytes ++ doMmapBytes ++ doMunmap

/-- Structural candidate extractor for `MultiLoopPlan` cores; validated against
`multiLoopValid` and `encodeMultiLoopCore` by `decodeMultiLoopCore`.

Topic: heap-machine model -/
def extractMultiLoopPlan (lo hi : Nat) (bs : List Nat) : Option MultiLoopPlan := do
  let pad0 ← bs[5]?
  let pad1 ← bs[20]?
  let sb ← bs[35]?
  let (seed, afterSeed) ←
    if sb == 49 then some (0, 37)
    else if sb == 106 then do
      let sd ← bs[36]?
      if sd > 0 then some (sd, 38) else none
    else none
  let loopStart := afterSeed + 5
  let pivot ← bs[loopStart + 3]?
  let inc ← bs[loopStart + 9]?
  let dec ← bs[loopStart + 15]?
  let postOff := loopStart + 25
  let k0 ← bs[postOff + 3]?
  let k1 ← bs[postOff + 11]?
  some ⟨pad0, pad1, seed, lo, hi, pivot, inc, dec, k0, k1⟩

/-- Independent exact byte-level decoder for `MultiLoopPlan` cores parameterized
by declared loop interval `(lo, hi)`. Checks `multiLoopValid` and requires exact
byte equality with `encodeMultiLoopCore`.

Topic: heap-machine model -/
def decodeMultiLoopCore (lo hi : Nat) (bs : List Nat) : Option MultiLoopPlan :=
  match extractMultiLoopPlan lo hi bs with
  | none => none
  | some plan =>
    if multiLoopValid plan && bs == encodeMultiLoopCore plan then some plan else none

/-- Execute a decoded `MultiLoopPlan` byte core against `MultiHeap`.

Topic: heap-machine model -/
def decodedMultiLoopRun (lo hi : Nat) (bs : List Nat) (n raw0 raw1 u1 u0 : Nat) :
    Option (Outcome × MultiHeap) := do
  let p ← decodeMultiLoopCore lo hi bs
  runMultiLoop p n raw0 raw1 u1 u0

/-- Soundness of `decodeMultiLoopCore`: any decoded plan satisfies
`multiLoopValid p = true`.

Topic: heap-machine model -/
theorem decodeMultiLoopCore_valid (lo hi : Nat) (bs : List Nat) (p : MultiLoopPlan)
    (hd : decodeMultiLoopCore lo hi bs = some p) :
    multiLoopValid p = true := by
  unfold decodeMultiLoopCore at hd
  cases he : extractMultiLoopPlan lo hi bs with
  | none => rw [he] at hd; contradiction
  | some plan =>
    rw [he] at hd; dsimp only at hd
    by_cases hc : (multiLoopValid plan && bs == encodeMultiLoopCore plan) = true
    · rw [if_pos hc] at hd
      cases hd
      exact (bool_and_split hc).1
    · rw [if_neg hc] at hd; contradiction

/-- Decoded multi-mapping loop success theorem.

Topic: heap-machine model -/
theorem decoded_multi_loop_success (lo hi : Nat) (bs : List Nat) (p : MultiLoopPlan)
    (n base0 base1 : Nat)
    (hd : decodeMultiLoopCore lo hi bs = some p)
    (hm0 : ValidMapping (n + p.pad0) base0)
    (hm1 : ValidMapping (n + p.pad1) base1)
    (hdisj : rangesDisjoint base1 (n + p.pad1) base0 (n + p.pad0))
    (hcap : (n + p.pad0) + (n + p.pad1) ≤ maxWords)
    (hword : loopExpected p n < wordLimit) :
    ∃ final, decodedMultiLoopRun lo hi bs n base0 base1 0 0 =
        some (.success (loopExpected p n), final) ∧
      allClean final.regions = true ∧ liveWords final.regions = 0 := by
  unfold decodedMultiLoopRun
  rw [hd]
  exact multi_loop_success_clean p n base0 base1
    (decodeMultiLoopCore_valid lo hi bs p hd) hm0 hm1 hdisj hcap hword

/-- Decoded multi-mapping loop first-allocation failure theorem (`allClean = true`).

Topic: heap-machine model -/
theorem decoded_multi_loop_alloc0_error (lo hi : Nat) (bs : List Nat) (p : MultiLoopPlan)
    (n raw0 raw1 u1 u0 : Nat)
    (hd : decodeMultiLoopCore lo hi bs = some p)
    (hpos : 0 < n + p.pad0) (hcap : n + p.pad0 ≤ maxWords) (herr : errorFloor ≤ raw0) :
    decodedMultiLoopRun lo hi bs n raw0 raw1 u1 u0 = some (.allocError, emptyMultiHeap) ∧
    allClean emptyMultiHeap.regions = true := by
  unfold decodedMultiLoopRun
  rw [hd]
  exact multi_loop_alloc0_error_clean p n raw0 raw1 u1 u0 hpos hcap herr

/-- Decoded multi-mapping loop partial-allocation unwind theorem.

Topic: heap-machine model -/
theorem decoded_multi_loop_alloc1_unwind (lo hi : Nat) (bs : List Nat) (p : MultiLoopPlan)
    (n base0 raw1 u1 u0 : Nat)
    (hd : decodeMultiLoopCore lo hi bs = some p)
    (hm0 : ValidMapping (n + p.pad0) base0)
    (hpos1 : 0 < n + p.pad1)
    (hcap : (n + p.pad0) + (n + p.pad1) ≤ maxWords)
    (herr1 : errorFloor ≤ raw1) :
    ∃ final, decodedMultiLoopRun lo hi bs n base0 raw1 u1 u0 =
        some (if u0 = 0 then .allocError else .releaseError, final) ∧
      (u0 = 0 → allClean final.regions = true ∧ liveWords final.regions = 0) := by
  unfold decodedMultiLoopRun
  rw [hd]
  exact multi_loop_alloc1_unwind p n base0 raw1 u1 u0 hm0 hpos1 hcap herr1

/-- Decoded multi-mapping loop release-failure theorem.

Topic: heap-machine model -/
theorem decoded_multi_loop_release_error (lo hi : Nat) (bs : List Nat) (p : MultiLoopPlan)
    (n base0 base1 u1 u0 : Nat)
    (hd : decodeMultiLoopCore lo hi bs = some p)
    (hm0 : ValidMapping (n + p.pad0) base0)
    (hm1 : ValidMapping (n + p.pad1) base1)
    (hdisj : rangesDisjoint base1 (n + p.pad1) base0 (n + p.pad0))
    (hcap : (n + p.pad0) + (n + p.pad1) ≤ maxWords)
    (hword : loopExpected p n < wordLimit)
    (hfail : u1 ≠ 0 ∨ u0 ≠ 0) :
    ∃ final, decodedMultiLoopRun lo hi bs n base0 base1 u1 u0 = some (.releaseError, final) := by
  unfold decodedMultiLoopRun
  rw [hd]
  exact multi_loop_release_error p n base0 base1 u1 u0
    (decodeMultiLoopCore_valid lo hi bs p hd) hm0 hm1 hdisj hcap hword hfail

-- ----------------------------------------------------------------------------
-- M8.8 Adversarial Negative Kernel Fixtures (all axiom-free)
-- ----------------------------------------------------------------------------

/-- Negative fixture: out-of-bounds write on multi-mapping heap fails closed.

Topic: tests -/
theorem neg_multi_oob_write :
    writeAt ⟨[⟨4096, 2, 0, .free, fun _ => none, true⟩], 1⟩ 0 0 2 99 = none := rfl

/-- Negative fixture: out-of-bounds read on multi-mapping heap fails closed.

Topic: tests -/
theorem neg_multi_oob_read :
    readAt ⟨[⟨4096, 2, 0, .free, fun _ => some 1, true⟩], 1⟩ 0 0 2 = none := rfl

/-- Negative fixture: invalid mapping ID fails closed.

Topic: tests -/
theorem neg_multi_invalid_id :
    readAt ⟨[⟨4096, 2, 0, .free, fun _ => some 1, true⟩], 1⟩ 1 0 0 = none := rfl

/-- Negative fixture: aliased/overlapping second mapping is rejected.

Topic: tests -/
theorem neg_multi_aliased_mapping :
    allocRegion ⟨[⟨4096, 4, 0, .free, fun _ => none, true⟩], 1⟩ 4 4112 = none := rfl

/-- Negative fixture: reading uninitialized index fails closed.

Topic: tests -/
theorem neg_multi_uninit_read :
    readAt ⟨[⟨4096, 4, 0, .free, fun i => if i = 0 then some 7 else none, true⟩], 1⟩ 0 0 1 = none := rfl

/-- Negative fixture: double release on a tombstone fails closed.

Topic: tests -/
theorem neg_multi_double_release :
    releaseRegion ⟨[⟨4096, 2, 0, .free, fun _ => none, false⟩], 1⟩ 0 0 0 = none := rfl

/-- Negative fixture: write through shared borrow fails closed.

Topic: tests -/
theorem neg_multi_shared_write :
    writeAt ⟨[⟨4096, 2, 0, .shared [1], fun _ => none, true⟩], 2⟩ 0 1 0 42 = none := rfl

/-- Negative fixture: release while borrowed fails closed.

Topic: tests -/
theorem neg_multi_borrowed_release :
    releaseRegion ⟨[⟨4096, 2, 0, .shared [1], fun _ => none, true⟩], 2⟩ 0 0 0 = none := rfl

/-- Negative fixture: owner access during exclusive borrow fails closed.

Topic: tests -/
theorem neg_multi_owner_read_under_exclusive :
    readAt ⟨[⟨4096, 2, 0, .exclusive 1, fun _ => some 7, true⟩], 2⟩ 0 0 0 = none := rfl

/-- Negative fixture: tampered multi-branch machine byte is rejected by decoder.

Topic: tests -/
theorem neg_multi_branch_tampered_decode :
    decodeMultiBranchCore (encodeMultiBranchCore ⟨2, 2, 16, ⟨.const 0, 5, .inputPlus 0, 9⟩, ⟨.inputPlus 0, 3, .const 1, 11⟩⟩ |>.set 0 0) = none := rfl

/-- Negative fixture: tampered multi-loop machine byte is rejected by decoder.

Topic: tests -/
theorem neg_multi_loop_tampered_decode :
    decodeMultiLoopCore 0 15 (encodeMultiLoopCore ⟨16, 2, 0, 0, 15, 8, 1, 1, 5, 7⟩ |>.set 0 0) = none := rfl

#print axioms nat_beq_self
#print axioms nat_beq_false_of_ne
#print axioms allClean_liveWords_zero
#print axioms bool_and_split
#print axioms multiBranchValid_sound
#print axioms multiLoopValid_sound
#print axioms mul8_succ_le_of_lt
#print axioms multi_index_bounds_sound
#print axioms regions_getElem?_none_of_ge
#print axioms multi_invalid_id_rejected
#print axioms multi_oob_write_rejected
#print axioms multi_oob_read_rejected
#print axioms multi_aliased_alloc_rejected
#print axioms multi_dead_region_rejected
#print axioms multi_uninit_read_rejected
#print axioms multi_shared_blocks_write_and_release
#print axioms multi_exclusive_blocks_owner
#print axioms evalIdx_lt
#print axioms multi_branch_alloc0_error_clean
#print axioms multi_branch_alloc1_unwind
#print axioms multi_branch_allocated
#print axioms multi_branch_success_clean
#print axioms multi_branch_release_error
#print axioms loopStepVal_preserves
#print axioms loop_preserves_interval
#print axioms runLoopWrites_ok
#print axioms multi_loop_alloc0_error_clean
#print axioms multi_loop_alloc1_unwind
#print axioms multi_loop_allocated
#print axioms multi_loop_success_clean
#print axioms multi_loop_release_error
#print axioms decodeMultiBranchCore_valid
#print axioms decoded_multi_branch_success
#print axioms decoded_multi_branch_alloc0_error
#print axioms decoded_multi_branch_alloc1_unwind
#print axioms decoded_multi_branch_release_error
#print axioms decodeMultiLoopCore_valid
#print axioms decoded_multi_loop_success
#print axioms decoded_multi_loop_alloc0_error
#print axioms decoded_multi_loop_alloc1_unwind
#print axioms decoded_multi_loop_release_error
#print axioms neg_multi_oob_write
#print axioms neg_multi_oob_read
#print axioms neg_multi_invalid_id
#print axioms neg_multi_aliased_mapping
#print axioms neg_multi_uninit_read
#print axioms neg_multi_double_release
#print axioms neg_multi_shared_write
#print axioms neg_multi_borrowed_release
#print axioms neg_multi_owner_read_under_exclusive
#print axioms neg_multi_branch_tampered_decode
#print axioms neg_multi_loop_tampered_decode
end NiyamHeapMachine
