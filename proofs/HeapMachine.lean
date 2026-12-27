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
end NiyamHeapMachine
