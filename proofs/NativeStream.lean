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
