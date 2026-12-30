-- E3 source-bound native scalar streaming model. The independent decoder
-- binds a fixed register-only x86-64 block; CPU/ABI conformance and adapters
-- remain trusted. No mathematical shortcut is used by this profile.
namespace NiyamNativeStream

def wordLimit : Nat := 18446744073709551616
def maxRoot : Nat := 4294967295

inductive Search where
  | miss (tested : Nat)
  | hit (root tested : Nat)
  deriving DecidableEq, Repr

def bump : Search → Search
  | .miss t => .miss (t+1)
  | .hit r t => .hit r (t+1)

def scan (d start : Nat) : Nat → Search
  | 0 => .miss 0
  | fuel+1 => if (start*start)%d=0 then .hit start 1
              else bump (scan d (start+1) fuel)

def NoMatch (d lo hi : Nat) : Prop :=
  ∀ x, lo≤x → x<hi → (x*x)%d≠0

def Spec (d start fuel : Nat) : Search → Prop
  | .miss t => t=fuel ∧ NoMatch d start (start+fuel)
  | .hit r t => start≤r ∧ r<start+fuel ∧ (r*r)%d=0 ∧
      NoMatch d start r ∧ start+t=r+1 ∧ t≤fuel

theorem add_succ_shift (i f : Nat) : i+(f+1)=(i+1)+f := by
  rw [Nat.add_assoc, Nat.add_comm 1 f]

theorem no_match_extend (d i hi : Nat) (h : (i*i)%d≠0)
    (rest : NoMatch d (i+1) hi) : NoMatch d i hi := by
  intro x hx hhi
  by_cases he : x=i
  · rw [he]
    exact h
  · exact rest x (Nat.lt_of_le_of_ne hx (fun e => he e.symm)) hhi

theorem scan_sound (d start fuel : Nat) : Spec d start fuel (scan d start fuel) := by
  induction fuel generalizing start with
  | zero =>
    change 0=0 ∧ NoMatch d start (start+0)
    refine ⟨rfl,?_⟩
    intro x hx hlt
    exact False.elim (Nat.not_lt_of_ge hx hlt)
  | succ fuel ih =>
    change Spec d start (fuel+1) (if (start*start)%d=0 then .hit start 1 else bump (scan d (start+1) fuel))
    by_cases h : (start*start)%d=0
    · rw [if_pos h]
      change start≤start ∧ start<start+(fuel+1) ∧ (start*start)%d=0 ∧
        NoMatch d start start ∧ start+1=start+1 ∧ 1≤fuel+1
      refine ⟨Nat.le_refl _,?_,h,?_,rfl,Nat.succ_le_succ (Nat.zero_le _)⟩
      · exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le fuel)) start
      · intro x hx hlt
        exact False.elim (Nat.not_lt_of_ge hx hlt)
    · rw [if_neg h]
      have hs := ih (start+1)
      cases he : scan d (start+1) fuel with
      | miss t =>
        rw [he] at hs
        change t=fuel ∧ NoMatch d (start+1) (start+1+fuel) at hs
        change t+1=fuel+1 ∧ NoMatch d start (start+(fuel+1))
        rw [add_succ_shift start fuel]
        exact ⟨congrArg (fun n => n+1) hs.1,no_match_extend d start _ h hs.2⟩
      | hit r t =>
        rw [he] at hs
        change start+1≤r ∧ r<start+1+fuel ∧ (r*r)%d=0 ∧
          NoMatch d (start+1) r ∧ start+1+t=r+1 ∧ t≤fuel at hs
        change start≤r ∧ r<start+(fuel+1) ∧ (r*r)%d=0 ∧
          NoMatch d start r ∧ start+(t+1)=r+1 ∧ t+1≤fuel+1
        rw [add_succ_shift start fuel,add_succ_shift start t]
        exact ⟨Nat.le_trans (Nat.le_succ _) hs.1,hs.2.1,hs.2.2.1,
          no_match_extend d start r h hs.2.2.2.1,hs.2.2.2.2.1,Nat.succ_le_succ hs.2.2.2.2.2⟩

-- Macro-level register loop follows the decoded compare/increment,
-- square/remainder and branch behavior. The fuel is a proof measure;
-- native bytes use the R8/RDI compare, not an additional counter.
def regLoop (n d i : Nat) : Nat → Search
  | 0 => .miss 0
  | fuel+1 => if i<n then
      if ((i+1)*(i+1))%d=0 then .hit (i+1) 1
      else bump (regLoop n d (i+1) fuel)
    else .miss 0

theorem loop_agrees (d i fuel : Nat) :
    regLoop (i+fuel) d i fuel = scan d (i+1) fuel := by
  induction fuel generalizing i with
  | zero => rfl
  | succ fuel ih =>
    change (if i<i+(fuel+1) then
      if ((i+1)*(i+1))%d=0 then .hit (i+1) 1
      else bump (regLoop (i+(fuel+1)) d (i+1) fuel) else .miss 0) =
      (if ((i+1)*(i+1))%d=0 then .hit (i+1) 1
        else bump (scan d (i+1+1) fuel))
    have h : i<i+(fuel+1) :=
      Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le fuel)) i
    rw [if_pos h,add_succ_shift i fuel,ih (i+1)]

-- Word model: both the next root and its square fit one U64 word;
-- a positive divisor and zero high multiplication word exclude DIV traps
-- under the documented x86-64 semantics. The loop body has no data-memory
-- operands and no RSP mutation.
theorem word_square (r : Nat) (h : r≤maxRoot) : r*r<wordLimit :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul h h) (by decide)

theorem safe_iteration (n i d : Nat) (hn : n≤maxRoot) (hi : i<n)
    (hd : 0<d) (hw : d<wordLimit) :
    i+1≤n ∧ i+1<wordLimit ∧ (i+1)*(i+1)<wordLimit ∧ 0<d ∧ d<wordLimit := by
  have h := Nat.le_trans hi hn
  exact ⟨hi,Nat.lt_of_le_of_lt h (by decide),word_square _ h,hd,hw⟩

def output : Search → Nat
  | .miss _ => 0
  | .hit r _ => r*r

theorem result_bound (n d limit : Nat) (hn : n≤limit) :
    output (scan d 1 n) ≤ limit*limit := by
  have h := scan_sound d 1 n
  cases he : scan d 1 n with
  | miss t => exact Nat.zero_le _
  | hit r t =>
    rw [he] at h
    change 1≤r ∧ r<1+n ∧ (r*r)%d=0 ∧ NoMatch d 1 r ∧ 1+t=r+1 ∧ t≤n at h
    have hx := h.2.1
    rw [Nat.add_comm 1 n] at hx
    have hr : r≤n := Nat.le_of_lt_succ hx
    exact Nat.mul_le_mul (Nat.le_trans hr hn) (Nat.le_trans hr hn)

theorem tested_bound (d i fuel : Nat) :
    match scan d i fuel with
    | .miss t => t=fuel
    | .hit _ t => t≤fuel := by
  have h := scan_sound d i fuel
  cases he : scan d i fuel with
  | miss t =>
    rw [he] at h
    exact h.1
  | hit r t =>
    rw [he] at h
    exact h.2.2.2.2.2

-- Axiom-free small-remainder lemma via the actual Nat.mod definition.
theorem mod_small (a d : Nat) (h : a<d) : a%d=a := by
  cases a with
  | zero => rfl
  | succ a =>
    change (if d≤a+1 then Nat.modCore (a+1) d else a+1)=a+1
    rw [if_neg (Nat.not_le_of_gt h)]

theorem full_scan (n d : Nat) (hd : n*n<d) : scan d 1 n = .miss n := by
  have hs := scan_sound d 1 n
  cases he : scan d 1 n with
  | miss t =>
    rw [he] at hs
    exact congrArg Search.miss hs.1
  | hit r t =>
    rw [he] at hs
    have hr := hs.2.1
    rw [Nat.add_comm 1 n] at hr
    have hle := Nat.le_of_lt_succ hr
    have hm := mod_small (r*r) d (Nat.lt_of_le_of_lt (Nat.mul_le_mul hle hle) hd)
    have hz : r*r=0 := hm.symm.trans hs.2.2.1
    exact False.elim (Nat.ne_of_gt (Nat.mul_pos hs.1 hs.1) hz)

def run (limit d n : Nat) : Option Search :=
  if n≤limit then some (regLoop n d 0 n) else none

theorem admitted_run (limit d n : Nat) (h : n≤limit) :
    run limit d n=some (scan d 1 n) := by
  unfold run
  rw [if_pos h]
  have he := loop_agrees d 0 n
  rw [Nat.zero_add n] at he
  exact congrArg some he

theorem rejected_run (limit d n : Nat) (h : limit<n) :
    run limit d n=none := by
  unfold run
  rw [if_neg (Nat.not_le_of_gt h)]

-- Independent exact register-block decoder, not a full ISA decoder.
-- limit is a zero-extended imm32; divisor is a full imm64.
-- Prefix + fixed middle + fixed suffix includes the limit comparison,
-- all register operands and branch displacements, and local exit(2).
def corePrefix : List Nat := [72,137,199,65,186]
def middle : List Nat := [76,57,215,119,47,72,185]
def suffix : List Nat :=
  [69,49,192,73,57,248,115,25,73,255,192,76,137,192,73,247,224,
   73,137,193,72,247,241,72,133,210,117,231,76,137,200,235,16,
   49,192,235,12,191,2,0,0,0,184,60,0,0,0,15,5]

def little : List Nat → Nat
  | [] => 0
  | b::bs => b+256*little bs

def decodeCore (bs : List Nat) : Option (Nat × Nat) :=
  if bs.all (fun b => decide (b<256)) = true ∧ bs.length=73 ∧ bs.take 5=corePrefix ∧ (bs.drop 9).take 7=middle ∧ bs.drop 24=suffix then
    let l := little ((bs.drop 5).take 4)
    let d := little ((bs.drop 16).take 8)
    if l≤maxRoot ∧ 0<d ∧ d<wordLimit then some (l,d) else none
  else none

def decodedRun (bs : List Nat) (n : Nat) : Option Search := do
  let (l,d) ← decodeCore bs
  run l d n

theorem decoded_admitted (bs : List Nat) (l d n : Nat)
    (hd : decodeCore bs=some (l,d)) (hn : n≤l) :
    decodedRun bs n=some (scan d 1 n) ∧ Spec d 1 n (scan d 1 n) := by
  constructor
  · unfold decodedRun
    rw [hd]
    exact admitted_run l d n hn
  · exact scan_sound d 1 n

theorem decoded_rejected (bs : List Nat) (l d n : Nat)
    (hd : decodeCore bs=some (l,d)) (hn : l<n) :
    decodedRun bs n=none := by
  unfold decodedRun
  rw [hd]
  exact rejected_run l d n hn

#print axioms add_succ_shift
#print axioms no_match_extend
#print axioms scan_sound
#print axioms loop_agrees
#print axioms word_square
#print axioms safe_iteration
#print axioms result_bound
#print axioms tested_bound
#print axioms mod_small
#print axioms full_scan
#print axioms admitted_run
#print axioms rejected_run
#print axioms decoded_admitted
#print axioms decoded_rejected
end NiyamNativeStream

-- Bounded E4/E6 scalable stream equivalence, O(P) auxiliary state bounds,
-- partition-merge permutation invariance, and fail-closed rejection predicates.
-- Placed in a sibling namespace so existing CI counts on `NiyamNativeStream`
-- remain exact while every new theorem is verified strictly axiom-free.
namespace NiyamScalableStream
open NiyamNativeStream

-- Maximum concurrent workers or distributed partitions admitted for streaming.
-- Mirrors host/scalable worker cap `MAX_WORKERS = 64`.
-- Topic: e3 e4 e6 scalable stream proofs
def maxStreamWorkers : Nat := 64

-- Fixed per-worker auxiliary state budget in bytes (interval + cursor + counters).
-- Used by `auxStreamBytes` to certify O(P) auxiliary state independent of N.
-- Topic: e3 e4 e6 scalable stream proofs
def perWorkerSlotBytes : Nat := 64

-- Fixed shared coordination state budget in bytes (atomic best root + counters).
-- Used by `auxStreamBytes`.
-- Topic: e3 e4 e6 scalable stream proofs
def sharedStreamStateBytes : Nat := 64

-- Per-worker host stack envelope in bytes (256 KiB).
-- Used by `workerStackBytes_bounded`.
-- Topic: e3 e4 e6 scalable stream proofs
def maxWorkerStackBytes : Nat := 262144

-- Total auxiliary algorithm state bytes for `workers` workers, independent of range length.
-- Does not include OS thread stacks, virtual reservations, or kernel process memory.
-- Topic: e3 e4 e6 scalable stream proofs
def auxStreamBytes (workers : Nat) : Nat :=
  workers * perWorkerSlotBytes + sharedStreamStateBytes

-- Upper bound on auxiliary algorithm state bytes at `maxStreamWorkers`.
-- Used by `auxStreamBytes_bounded`.
-- Topic: e3 e4 e6 scalable stream proofs
def maxAuxStreamBytes : Nat := auxStreamBytes maxStreamWorkers

-- Fail-closed admission predicate for bounded scalable stream parameters.
-- Rejects zero/excess workers, zero/out-of-range divisor, and roots above `maxRoot`.
-- Topic: e3 e4 e6 scalable stream proofs
def admitScalableStream (limit divisor workers : Nat) : Bool :=
  decide (limit ≤ maxRoot ∧ 0 < divisor ∧ divisor < wordLimit ∧
    0 < workers ∧ workers ≤ maxStreamWorkers)

-- Proves auxiliary streaming state scales strictly as O(P) and stays bounded at P <= 64.
-- Independent of range size N.
-- Topic: e3 e4 e6 scalable stream proofs
theorem auxStreamBytes_bounded (workers : Nat) (hw : workers ≤ maxStreamWorkers) :
    auxStreamBytes workers ≤ maxAuxStreamBytes :=
  Nat.add_le_add_right (Nat.mul_le_mul_right perWorkerSlotBytes hw) sharedStreamStateBytes

-- Proves total worker stack budget stays bounded for all admitted worker counts P <= 64.
-- Topic: e3 e4 e6 scalable stream proofs
theorem workerStackBytes_bounded (workers : Nat) (hw : workers ≤ maxStreamWorkers) :
    workers * maxWorkerStackBytes ≤ maxStreamWorkers * maxWorkerStackBytes :=
  Nat.mul_le_mul_right maxWorkerStackBytes hw

-- Axiom-free fuel-independence lemma for `Nat.div.go`.
-- Called by `div_go_congr` and `nat_div_mono`.
-- Topic: e3 e4 e6 scalable stream proofs
theorem div_go_fuel (y : Nat) (hy : 0 < y) (f1 f2 x : Nat)
    (h1 : x < f1) (h2 : x < f2) :
    Nat.div.go y hy f1 x h1 = Nat.div.go y hy f2 x h2 := by
  induction f1 generalizing f2 x with
  | zero => exact False.elim (Nat.not_lt_zero _ h1)
  | succ f1 ih =>
    cases f2 with
    | zero => exact False.elim (Nat.not_lt_zero _ h2)
    | succ f2 =>
      change (if h : y ≤ x then Nat.div.go y hy f1 (x - y) _ + 1 else 0) =
             (if h : y ≤ x then Nat.div.go y hy f2 (x - y) _ + 1 else 0)
      by_cases h : y ≤ x
      · rw [dif_pos h, dif_pos h]
        exact congrArg (· + 1) (ih f2 (x - y) _ _)
      · rw [dif_neg h, dif_neg h]

-- Axiom-free congruence lemma for `Nat.div.go` across equal dividends and distinct fuels.
-- Called by `div_go_step`.
-- Topic: e3 e4 e6 scalable stream proofs
theorem div_go_congr (y : Nat) (hy : 0 < y) (f1 f2 x1 x2 : Nat)
    (h1 : x1 < f1) (h2 : x2 < f2) (hx : x1 = x2) :
    Nat.div.go y hy f1 x1 h1 = Nat.div.go y hy f2 x2 h2 := by
  subst hx
  exact div_go_fuel y hy f1 f2 x1 h1 h2

-- Axiom-free proof that `y <= a + y`.
-- Called by `div_go_step`.
-- Topic: e3 e4 e6 scalable stream proofs
theorem nat_le_add_left (y a : Nat) : y ≤ a + y := by
  induction a with
  | zero =>
    rw [Nat.zero_add]
    exact Nat.le_refl y
  | succ a ih =>
    rw [Nat.succ_add]
    exact Nat.le_trans ih (Nat.le_succ _)

-- Axiom-free proof that `(x + 1) - (y + 1) = x - y`.
-- Called by `nat_add_sub_cancel` and `nat_add_sub_of_le`.
-- Topic: e3 e4 e6 scalable stream proofs
theorem nat_succ_sub_succ (x y : Nat) : (x + 1) - (y + 1) = x - y := by
  induction y with
  | zero => rfl
  | succ y ih => exact congrArg Nat.pred ih

-- Axiom-free proof that `(a + b) - b = a`.
-- Called by `div_go_step` and `nat_add_sub_cancel_left`.
-- Topic: e3 e4 e6 scalable stream proofs
theorem nat_add_sub_cancel (a b : Nat) : (a + b) - b = a := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [← Nat.add_assoc, nat_succ_sub_succ]
    exact ih

-- Axiom-free proof that `(a + b) - a = b`.
-- Called by `sub_split_ordered` and `parallelScan_eq_seq`.
-- Topic: e3 e4 e6 scalable stream proofs
theorem nat_add_sub_cancel_left (a b : Nat) : (a + b) - a = b := by
  rw [Nat.add_comm]
  exact nat_add_sub_cancel b a

-- Axiom-free proof that `a + (b - a) = b` whenever `a <= b`.
-- Called by `sub_split_ordered` and `parallelScanPrefix_eq_scan`.
-- Topic: e3 e4 e6 scalable stream proofs
theorem nat_add_sub_of_le (a b : Nat) (h : a ≤ b) : a + (b - a) = b := by
  induction a generalizing b with
  | zero =>
    rw [Nat.zero_add]
    rfl
  | succ a ih =>
    cases b with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ b =>
      rw [nat_succ_sub_succ, Nat.succ_add]
      exact congrArg Nat.succ (ih b (Nat.le_of_succ_le_succ h))

-- Axiom-free one-step division shift `(a + y) / y = a / y + 1`.
-- Called by `nat_mul_div_cancel`.
-- Topic: e3 e4 e6 scalable stream proofs
theorem div_go_step (y : Nat) (hy : 0 < y) (a : Nat) :
    Nat.div (a + y) y = Nat.div a y + 1 := by
  rw [Nat.div, Nat.div, dif_pos hy, dif_pos hy]
  change (if h : y ≤ a + y then Nat.div.go y hy (a + y) (a + y - y) _ + 1 else 0) =
         Nat.div.go y hy (a + 1) a (Nat.lt_succ_self a) + 1
  rw [dif_pos (nat_le_add_left y a)]
  exact congrArg (· + 1) (div_go_congr y hy (a + y) (a + 1) (a + y - y) a _ _ (nat_add_sub_cancel a y))

-- Axiom-free proof that `0 / y = 0` for positive `y`.
-- Called by `chunkStart_zero` and `nat_mul_div_cancel`.
-- Topic: e3 e4 e6 scalable stream proofs
theorem nat_zero_div (y : Nat) (hy : 0 < y) : 0 / y = 0 := by
  change Nat.div 0 y = 0
  rw [Nat.div, dif_pos hy]
  change (if h : y ≤ 0 then _ else 0) = 0
  rw [dif_neg (Nat.not_le_of_gt hy)]

-- Axiom-free proof that `(n * y) / y = n` for positive `y`.
-- Called by `chunkStart_workers`.
-- Topic: e3 e4 e6 scalable stream proofs
theorem nat_mul_div_cancel (n y : Nat) (hy : 0 < y) : (n * y) / y = n := by
  induction n with
  | zero =>
    rw [Nat.zero_mul]
    exact nat_zero_div y hy
  | succ n ih =>
    change Nat.div ((n + 1) * y) y = n + 1
    rw [Nat.succ_mul, div_go_step y hy (n * y)]
    exact congrArg (· + 1) ih

-- Axiom-free monotonicity helper for `Nat.div.go`.
-- Called by `nat_div_mono`.
-- Topic: e3 e4 e6 scalable stream proofs
theorem div_go_mono (y : Nat) (hy : 0 < y) (fuel a b : Nat)
    (ha : a < fuel) (hb : b < fuel) (hab : a ≤ b) :
    Nat.div.go y hy fuel a ha ≤ Nat.div.go y hy fuel b hb := by
  induction fuel generalizing a b with
  | zero => exact False.elim (Nat.not_lt_zero _ ha)
  | succ fuel ih =>
    change (if h : y ≤ a then Nat.div.go y hy fuel (a - y) _ + 1 else 0) ≤
           (if h : y ≤ b then Nat.div.go y hy fuel (b - y) _ + 1 else 0)
    by_cases h1 : y ≤ a
    · have h2 : y ≤ b := Nat.le_trans h1 hab
      rw [dif_pos h1, dif_pos h2]
      exact Nat.succ_le_succ (ih (a - y) (b - y) _ _ (Nat.sub_le_sub_right hab y))
    · rw [dif_neg h1]
      exact Nat.zero_le _

-- Axiom-free monotonicity of natural division for positive divisor `y`.
-- Called by `chunkStart_mono`.
-- Topic: e3 e4 e6 scalable stream proofs
theorem nat_div_mono (y a b : Nat) (hy : 0 < y) (hab : a ≤ b) : a / y ≤ b / y := by
  change Nat.div a y ≤ Nat.div b y
  rw [Nat.div, Nat.div, dif_pos hy, dif_pos hy]
  rw [div_go_fuel y hy (a + 1) (b + 1) a (Nat.lt_succ_self a) (Nat.lt_succ_of_le hab)]
  exact div_go_mono y hy (b + 1) a b (Nat.lt_succ_of_le hab) (Nat.lt_succ_self b) hab

-- Contiguous half-open partition boundary for worker `i` over `[start, start + total)`.
-- Mirrors the integer partitioning formula used in E1/E4/E6 streaming engines.
-- Topic: e3 e4 e6 scalable stream proofs
def chunkStart (start total workers i : Nat) : Nat :=
  start + (total * i) / workers

-- Proves partition 0 begins at `start` for any positive worker count.
-- Called by `parallelScanPrefix_eq_scan`.
-- Topic: e3 e4 e6 scalable stream proofs
theorem chunkStart_zero (start total workers : Nat) (hw : 0 < workers) :
    chunkStart start total workers 0 = start := by
  unfold chunkStart
  rw [Nat.mul_zero, nat_zero_div workers hw, Nat.add_zero]

-- Proves partition `workers` ends exactly at `start + total`.
-- Called by `parallelScan_eq_seq`.
-- Topic: e3 e4 e6 scalable stream proofs
theorem chunkStart_workers (start total workers : Nat) (hw : 0 < workers) :
    chunkStart start total workers workers = start + total := by
  unfold chunkStart
  rw [nat_mul_div_cancel total workers hw]

-- Proves partition boundaries are monotone in worker index `i <= j`.
-- Called by `parallelScanPrefix_eq_scan`.
-- Topic: e3 e4 e6 scalable stream proofs
theorem chunkStart_mono (start total workers i j : Nat)
    (hw : 0 < workers) (hij : i ≤ j) :
    chunkStart start total workers i ≤ chunkStart start total workers j :=
  Nat.add_le_add_left (nat_div_mono workers _ _ hw (Nat.mul_le_mul_left total hij)) start

-- Extract the deterministic first matching root (if any) from a `Search` outcome.
-- Used to relate sequential `scan` and partitioned multi-worker scans.
-- Topic: e3 e4 e6 scalable stream proofs
def firstRoot : Search → Option Nat
  | .miss _ => none
  | .hit r _ => some r

-- Associative, commutative, idempotent least-witness combinator for partition results.
-- Used by parallel and distributed first-match merges.
-- Topic: e3 e4 e6 scalable stream proofs
def combineRoot (a b : Option Nat) : Option Nat :=
  match a with
  | none => b
  | some x =>
    match b with
    | none => some x
    | some y => some (if x ≤ y then x else y)

-- Proves `none` is a left identity for `combineRoot`.
-- Called by `scan_split` and `foldCombine_perm`.
-- Topic: e3 e4 e6 scalable stream proofs
theorem combineRoot_none_left (a : Option Nat) : combineRoot none a = a := rfl

-- Proves `none` is a right identity for `combineRoot`.
-- Called by `combineRoot_comm` and `combineRoot_assoc`.
-- Topic: e3 e4 e6 scalable stream proofs
theorem combineRoot_none_right (a : Option Nat) : combineRoot a none = a := by
  cases a with
  | none => rfl
  | some _ => rfl

-- Proves `combineRoot` is commutative so worker completion order cannot affect the witness.
-- Called by `foldCombine_perm`.
-- Topic: e3 e4 e6 scalable stream proofs
theorem combineRoot_comm (a b : Option Nat) : combineRoot a b = combineRoot b a := by
  cases a with
  | none => exact (combineRoot_none_right b).symm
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

-- Proves `combineRoot` is associative so reduction tree shape cannot affect the witness.
-- Called by `foldCombine_perm` and `parallelScanPrefix_eq_scan`.
-- Topic: e3 e4 e6 scalable stream proofs
theorem combineRoot_assoc (a b c : Option Nat) :
    combineRoot (combineRoot a b) c = combineRoot a (combineRoot b c) := by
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
        · have hyx : y ≤ x := Nat.le_of_lt (Nat.lt_of_not_ge hxy)
          rw [if_neg hxy]
          by_cases hyz : y ≤ z
          · rw [if_pos hyz, if_neg hxy]
          · have hzy : z ≤ y := Nat.le_of_lt (Nat.lt_of_not_ge hyz)
            have hzx : ¬ x ≤ z := fun hxz => hxy (Nat.le_trans hxz hzy)
            rw [if_neg hyz, if_neg hzx]

-- Proves `combineRoot` is idempotent so duplicate partition replay leaves results unchanged.
-- Called by `foldCombine_duplicate_idempotent`.
-- Topic: e3 e4 e6 scalable stream proofs
theorem combineRoot_idem (a : Option Nat) : combineRoot a a = a := by
  cases a with
  | none => rfl
  | some x =>
    change some (if x ≤ x then x else x) = some x
    rw [if_pos (Nat.le_refl x)]

-- Proves `bump` preserves `firstRoot` while advancing only the tested count.
-- Called by `scan_split`.
-- Topic: e3 e4 e6 scalable stream proofs
theorem firstRoot_bump (s : Search) : firstRoot (bump s) = firstRoot s := by
  cases s with
  | miss _ => rfl
  | hit _ _ => rfl

-- Proves any hit root returned by `scan d start fuel` satisfies `start <= r`.
-- Called by `scan_split`.
-- Topic: e3 e4 e6 scalable stream proofs
theorem scan_hit_ge (d start fuel r : Nat) (h : firstRoot (scan d start fuel) = some r) :
    start ≤ r := by
  have hs := scan_sound d start fuel
  cases he : scan d start fuel with
  | miss _ =>
    rw [he] at h
    cases h
  | hit r' t =>
    rw [he] at h hs
    cases h
    exact hs.1

-- Proves sequential `scan` over `a + b` elements equals combining the split `[start, start+a)`
-- and `[start+a, start+a+b)` scans with `combineRoot`.
-- Core induction behind worker-count independence.
-- Topic: e3 e4 e6 scalable stream proofs
theorem scan_split (d start a b : Nat) :
    firstRoot (scan d start (a + b)) =
      combineRoot (firstRoot (scan d start a)) (firstRoot (scan d (start + a) b)) := by
  induction a generalizing start with
  | zero =>
    rw [Nat.zero_add, Nat.add_zero]
    rfl
  | succ a ih =>
    rw [Nat.succ_add]
    change firstRoot (if (start * start) % d = 0 then .hit start 1 else bump (scan d (start + 1) (a + b))) =
      combineRoot
        (firstRoot (if (start * start) % d = 0 then .hit start 1 else bump (scan d (start + 1) a)))
        (firstRoot (scan d (start + (a + 1)) b))
    by_cases h : (start * start) % d = 0
    · rw [if_pos h, if_pos h]
      change some start = combineRoot (some start) (firstRoot (scan d (start + (a + 1)) b))
      cases hr : firstRoot (scan d (start + (a + 1)) b) with
      | none => rfl
      | some r =>
        have hge : start + (a + 1) ≤ r := scan_hit_ge d (start + (a + 1)) b r hr
        have hle : start ≤ r := Nat.le_trans (Nat.le_add_right start (a + 1)) hge
        change some start = some (if start ≤ r then start else r)
        rw [if_pos hle]
    · rw [if_neg h, if_neg h, firstRoot_bump, firstRoot_bump, ih (start + 1), add_succ_shift start a]

-- Scan the half-open interval `[lo, hi)` returning the earliest matching root.
-- Called by `parallelScanPrefix`.
-- Topic: e3 e4 e6 scalable stream proofs
def scanRange (d lo hi : Nat) : Option Nat :=
  firstRoot (scan d lo (hi - lo))

-- Helper folding `combineRoot` across the first `k` contiguous worker partitions.
-- Called by `parallelScanRoot`.
-- Topic: e3 e4 e6 scalable stream proofs
def parallelScanPrefix (d start total workers : Nat) : Nat → Option Nat
  | 0 => none
  | k + 1 =>
    combineRoot
      (parallelScanPrefix d start total workers k)
      (scanRange d (chunkStart start total workers k) (chunkStart start total workers (k + 1)))

-- Full `workers`-way partitioned first-match scan over `[start, start + total)`.
-- Models deterministic multi-worker E4 and multi-partition E6 execution.
-- Topic: e3 e4 e6 scalable stream proofs
def parallelScanRoot (d start total workers : Nat) : Option Nat :=
  parallelScanPrefix d start total workers workers

-- Axiom-free subtraction split for ordered boundaries `a <= b <= c`.
-- Called by `parallelScanPrefix_eq_scan`.
-- Topic: e3 e4 e6 scalable stream proofs
theorem sub_split_ordered (a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) :
    (b - a) + (c - b) = c - a := by
  have h1 : a + (b - a) = b := nat_add_sub_of_le a b hab
  have h2 : b + (c - b) = c := nat_add_sub_of_le b c hbc
  have h3 : a + ((b - a) + (c - b)) = c := by
    rw [← Nat.add_assoc, h1, h2]
  have h4 : a + ((b - a) + (c - b)) - a = c - a := congrArg (· - a) h3
  rw [nat_add_sub_cancel_left] at h4
  exact h4

-- Proves the prefix fold of the first `k` worker partitions matches one contiguous scan.
-- Called by `parallelScan_eq_seq`.
-- Topic: e3 e4 e6 scalable stream proofs
theorem parallelScanPrefix_eq_scan (d start total workers k : Nat) (hw : 0 < workers) :
    parallelScanPrefix d start total workers k =
      scanRange d start (chunkStart start total workers k) := by
  induction k with
  | zero =>
    unfold parallelScanPrefix scanRange
    rw [chunkStart_zero start total workers hw, Nat.sub_self]
    rfl
  | succ k ih =>
    unfold parallelScanPrefix
    rw [ih]
    unfold scanRange
    have h0k : start ≤ chunkStart start total workers k := by
      have hmono := chunkStart_mono start total workers 0 k hw (Nat.zero_le k)
      rw [chunkStart_zero start total workers hw] at hmono
      exact hmono
    have hkk1 : chunkStart start total workers k ≤ chunkStart start total workers (k + 1) :=
      chunkStart_mono start total workers k (k + 1) hw (Nat.le_succ k)
    have hsplit := sub_split_ordered start
      (chunkStart start total workers k)
      (chunkStart start total workers (k + 1)) h0k hkk1
    rw [← hsplit, scan_split, nat_add_sub_of_le start _ h0k]

-- Proves P-worker partitioned scanning produces the exact same first-match root as sequential `scan`.
-- Holds for every positive worker count P.
-- Topic: e3 e4 e6 scalable stream proofs
theorem parallelScan_eq_seq (d start total workers : Nat) (hw : 0 < workers) :
    parallelScanRoot d start total workers = firstRoot (scan d start total) := by
  unfold parallelScanRoot
  rw [parallelScanPrefix_eq_scan d start total workers workers hw]
  unfold scanRange
  rw [chunkStart_workers start total workers hw, nat_add_sub_cancel_left]

-- Proves deterministic worker-count independence: any two positive worker counts
-- `w1` and `w2` produce the exact same first-match witness.
-- Topic: e3 e4 e6 scalable stream proofs
theorem parallelScan_worker_independent (d start total w1 w2 : Nat)
    (hw1 : 0 < w1) (hw2 : 0 < w2) :
    parallelScanRoot d start total w1 = parallelScanRoot d start total w2 := by
  rw [parallelScan_eq_seq d start total w1 hw1, parallelScan_eq_seq d start total w2 hw2]

-- Inductive permutation relation over partition result lists for schedule-order proofs.
-- Used by `foldCombine_perm`.
-- Topic: e3 e4 e6 scalable stream proofs
inductive RootPerm : List (Option Nat) → List (Option Nat) → Prop where
  | nil : RootPerm [] []
  | skip (x : Option Nat) {xs ys : List (Option Nat)} : RootPerm xs ys → RootPerm (x :: xs) (x :: ys)
  | swap (x y : Option Nat) (xs : List (Option Nat)) : RootPerm (x :: y :: xs) (y :: x :: xs)
  | trans {xs ys zs : List (Option Nat)} : RootPerm xs ys → RootPerm ys zs → RootPerm xs zs

-- Fold `combineRoot` across a list of partition results in arrival order.
-- Models E4/E6 worker completion and distributed partition-merge collection.
-- Topic: e3 e4 e6 scalable stream proofs
def foldCombine : List (Option Nat) → Option Nat
  | [] => none
  | x :: xs => combineRoot x (foldCombine xs)

-- Proves merging partition results in any arrival permutation yields identical output.
-- Establishes schedule-order independence for parallel and distributed merges.
-- Topic: e3 e4 e6 scalable stream proofs
theorem foldCombine_perm {xs ys : List (Option Nat)} (h : RootPerm xs ys) :
    foldCombine xs = foldCombine ys := by
  induction h with
  | nil => rfl
  | skip x _ ih =>
    unfold foldCombine
    rw [ih]
  | swap x y rest =>
    change combineRoot x (combineRoot y (foldCombine rest)) =
      combineRoot y (combineRoot x (foldCombine rest))
    rw [← combineRoot_assoc, combineRoot_comm x y, combineRoot_assoc]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

-- Proves idempotent duplicate replay of a distributed partition result preserves the merge.
-- Topic: e3 e4 e6 scalable stream proofs
theorem foldCombine_duplicate_idempotent (r acc : Option Nat) :
    combineRoot r (combineRoot r acc) = combineRoot r acc := by
  rw [← combineRoot_assoc, combineRoot_idem]

-- Negative rejection theorem: zero workers is rejected fail-closed.
-- Topic: e3 e4 e6 scalable stream proofs
theorem rejects_zero_workers (limit d : Nat) :
    admitScalableStream limit d 0 = false := by
  unfold admitScalableStream
  exact decide_eq_false (fun h => Nat.not_lt_zero 0 h.2.2.2.1)

-- Negative rejection theorem: worker count exceeding `maxStreamWorkers` fails closed.
-- Topic: e3 e4 e6 scalable stream proofs
theorem rejects_excess_workers (limit d workers : Nat) (h : maxStreamWorkers < workers) :
    admitScalableStream limit d workers = false := by
  unfold admitScalableStream
  exact decide_eq_false (fun hc => Nat.not_le_of_gt h hc.2.2.2.2)

-- Negative rejection theorem: zero divisor fails closed.
-- Topic: e3 e4 e6 scalable stream proofs
theorem rejects_zero_divisor (limit workers : Nat) :
    admitScalableStream limit 0 workers = false := by
  unfold admitScalableStream
  exact decide_eq_false (fun h => Nat.not_lt_zero 0 h.2.1)

-- Negative rejection theorem: root limit exceeding `maxRoot` fails closed.
-- Topic: e3 e4 e6 scalable stream proofs
theorem rejects_excess_root_limit (limit d workers : Nat) (h : maxRoot < limit) :
    admitScalableStream limit d workers = false := by
  unfold admitScalableStream
  exact decide_eq_false (fun hc => Nat.not_le_of_gt h hc.1)

-- Negative rejection theorem: truncated native core bytes fail independent decoding.
-- Topic: e3 e4 e6 scalable stream proofs
theorem rejects_truncated_core : decodeCore [] = none := rfl

#print axioms auxStreamBytes_bounded
#print axioms workerStackBytes_bounded
#print axioms div_go_fuel
#print axioms div_go_congr
#print axioms nat_le_add_left
#print axioms nat_succ_sub_succ
#print axioms nat_add_sub_cancel
#print axioms nat_add_sub_cancel_left
#print axioms nat_add_sub_of_le
#print axioms div_go_step
#print axioms nat_zero_div
#print axioms nat_mul_div_cancel
#print axioms div_go_mono
#print axioms nat_div_mono
#print axioms chunkStart_zero
#print axioms chunkStart_workers
#print axioms chunkStart_mono
#print axioms combineRoot_none_left
#print axioms combineRoot_none_right
#print axioms combineRoot_comm
#print axioms combineRoot_assoc
#print axioms combineRoot_idem
#print axioms firstRoot_bump
#print axioms scan_hit_ge
#print axioms scan_split
#print axioms sub_split_ordered
#print axioms parallelScanPrefix_eq_scan
#print axioms parallelScan_eq_seq
#print axioms parallelScan_worker_independent
#print axioms foldCombine_perm
#print axioms foldCombine_duplicate_idempotent
#print axioms rejects_zero_workers
#print axioms rejects_excess_workers
#print axioms rejects_zero_divisor
#print axioms rejects_excess_root_limit
#print axioms rejects_truncated_core
end NiyamScalableStream
