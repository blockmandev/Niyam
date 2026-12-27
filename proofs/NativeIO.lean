-- IO1: independent compact decimal adapter decode and arithmetic/ABI model.
-- The argv and syscall contracts, and correspondence of modeled CPU operations
-- to hardware, are explicit assumptions of this restricted instruction model.
namespace NiyamNativeIO

def word : Nat := 18446744073709551616
def digit (b : Nat) : Nat := b-48
def ascii (b : Nat) : Prop := 48≤b ∧ b≤57

-- Elementary constructive lemmas, avoiding library proofs that import
-- propext/choice through simp or division infrastructure.
theorem sub_add (a b : Nat) (h : b≤a) : a-b+b=a := by
  induction b generalizing a with
  | zero => rfl
  | succ b ih =>
    cases a with
    | zero => exact False.elim (Nat.not_le_of_gt (Nat.zero_lt_succ b) h)
    | succ a =>
      rw [Nat.succ_sub_succ_eq_sub,Nat.add_succ,ih a (Nat.le_of_succ_le_succ h)]

theorem cancel_le (a b c : Nat) (h : a+c≤b+c) : a≤b := by
  induction c with
  | zero => exact h
  | succ c ih => exact ih (Nat.le_of_succ_le_succ h)

theorem cancel_eq (a b c : Nat) (h : a+c=b+c) : a=b :=
  Nat.le_antisymm (cancel_le a b c (Nat.le_of_eq h)) (cancel_le b a c (Nat.le_of_eq h.symm))

theorem len_append (xs ys : List Nat) : (xs++ys).length=xs.length+ys.length := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons b xs ih =>
    change (xs++ys).length+1=(xs.length+1)+ys.length
    rw [ih,Nat.add_assoc xs.length ys.length 1,Nat.add_comm ys.length 1,←Nat.add_assoc]

theorem append_assoc' (a b c : List Nat) : (a++b)++c=a++(b++c) := by
  induction a with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

theorem sub_left_cancel (a b : Nat) : a+b-a=b := by
  apply cancel_eq _ _ a
  rw [sub_add (a+b) a (Nat.le_add_right _ _),Nat.add_comm a b]

def specStep (a count b : Nat) : Option Nat :=
  if count<20 then if 48≤b ∧ b≤57 then
    if a*10+digit b<word then some (a*10+digit b) else none
    else none else none

-- SUB EDX,48 wraps on a byte below ASCII '0'; CMP EDX,9 is unsigned.
-- MUL RCX and ADD RAX,R9 have separate carry rejection branches.
def sub32 (b : Nat) : Nat := if b<48 then 4294967248+b else b-48
def machineStep (a count b : Nat) : Option Nat :=
  if count<20 then
    let d := sub32 b
    if d≤9 then
      if a*10<word then
        if a*10+d<word then some (a*10+d) else none
      else none
    else none
  else none

theorem byte_check (b : Nat) : sub32 b ≤ 9 ↔ ascii b := by
  unfold sub32 ascii
  by_cases h : b<48
  · rw [if_pos h]
    constructor
    · intro hd
      exact False.elim (Nat.not_le_of_gt (by decide : 9<4294967248)
        (Nat.le_trans (Nat.le_add_right _ _) hd))
    · intro hd
      exact False.elim (Nat.not_le_of_gt h hd.1)
  · rw [if_neg h]
    have hb : 48≤b := Nat.le_of_not_gt h
    constructor
    · intro hd
      refine ⟨hb,?_⟩
      have hh := Nat.add_le_add_right hd 48
      rw [sub_add b 48 hb] at hh
      exact hh
    · intro hd
      apply cancel_le _ _ 48
      rw [sub_add b 48 hb]
      exact hd.2

theorem machine_step_agrees (a count b : Nat) :
    machineStep a count b = specStep a count b := by
  unfold machineStep specStep
  by_cases hc : count<20
  · rw [if_pos hc,if_pos hc]
    by_cases hd : 48≤b ∧ b≤57
    · have ha : ascii b := hd
      have hds := (byte_check b).2 ha
      rw [if_pos hd,if_pos hds]
      have hn : ¬b<48 := Nat.not_lt_of_ge hd.1
      have hs : sub32 b = digit b := by unfold sub32 digit; rw [if_neg hn]
      rw [hs]
      by_cases hv : a*10+digit b<word
      · rw [if_pos (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hv),if_pos hv]
      · rw [if_neg hv]
        by_cases hm : a*10<word
        · rw [if_pos hm]
        · rw [if_neg hm]
    · rw [if_neg hd]
      have no : ¬sub32 b≤9 := fun h => hd ((byte_check b).1 h)
      rw [if_neg no]
  · rw [if_neg hc,if_neg hc]

-- The list denotes the OS-provided readable argument up to (not including)
-- its first NUL. The final [] reads that terminator, not an extra digit.
def scanWith (step : Nat → Nat → Nat → Option Nat) (a count : Nat) : List Nat → Option Nat
  | [] => if count=0 then none else some a
  | b::bs => match step a count b with
    | none => none
    | some v => scanWith step v (count+1) bs

def parseSpec (argc : Nat) (bs : List Nat) : Option Nat :=
  if argc=2 then scanWith specStep 0 0 bs else none

def parseMachine (argc : Nat) (bs : List Nat) : Option Nat :=
  if argc=2 then scanWith machineStep 0 0 bs else none

theorem scan_agrees (a c : Nat) (bs : List Nat) :
    scanWith machineStep a c bs = scanWith specStep a c bs := by
  induction bs generalizing a c with
  | nil => rfl
  | cons b bs ih =>
    change (match machineStep a c b with | none => none | some v => scanWith machineStep v (c+1) bs) =
      (match specStep a c b with | none => none | some v => scanWith specStep v (c+1) bs)
    rw [machine_step_agrees]
    cases h : specStep a c b with
    | none => rfl
    | some v => exact ih v (c+1)

theorem parse_agrees (argc : Nat) (bs : List Nat) :
    parseMachine argc bs = parseSpec argc bs := by
  unfold parseMachine parseSpec
  by_cases h : argc=2
  · rw [if_pos h,if_pos h,scan_agrees]
  · rw [if_neg h,if_neg h]

def value (a : Nat) : List Nat → Nat
  | [] => a
  | b::bs => value (a*10+digit b) bs

def valid : List Nat → Prop
  | [] => True
  | b::bs => ascii b ∧ valid bs

theorem value_append (a : Nat) (xs ys : List Nat) :
    value a (xs++ys) = value (value a xs) ys := by
  induction xs generalizing a with
  | nil => rfl
  | cons b xs ih => exact ih (a*10+digit b)

theorem valid_append (xs ys : List Nat) (hx : valid xs) (hy : valid ys) :
    valid (xs++ys) := by
  induction xs with
  | nil => exact hy
  | cons b xs ih => exact ⟨hx.1,ih hx.2⟩

theorem val_grows (a : Nat) (bs : List Nat) : a≤value a bs := by
  induction bs generalizing a with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    exact Nat.le_trans (Nat.le_mul_of_pos_right a (by decide : 0<10))
      (Nat.le_trans (Nat.le_add_right _ _) (ih _))

-- Successful parser result characterizes exactly the decimal digits, final
-- mathematical value, and length. The count initially is zero.
theorem scan_sound (a c : Nat) (bs : List Nat) (v : Nat) (ha : a<word)
    (hc : c≤20) (h : scanWith specStep a c bs = some v) :
    valid bs ∧ value a bs=v ∧ 0<c+bs.length ∧ c+bs.length≤20 ∧ v<word := by
  induction bs generalizing a c v with
  | nil =>
    change (if c=0 then none else some a)=some v at h
    by_cases hz : c=0
    · rw [if_pos hz] at h; contradiction
    · rw [if_neg hz] at h
      cases h
      exact ⟨True.intro,rfl,Nat.pos_of_ne_zero hz,hc,ha⟩
  | cons b bs ih =>
    change (match specStep a c b with | none => none | some x => scanWith specStep x (c+1) bs)=some v at h
    unfold specStep at h
    by_cases hc' : c<20
    · rw [if_pos hc'] at h
      by_cases hd : 48≤b ∧ b≤57
      · rw [if_pos hd] at h
        by_cases hv : a*10+digit b<word
        · rw [if_pos hv] at h
          have q := ih (a*10+digit b) (c+1) v hv hc' h
          have shift : c+(b::bs).length=(c+1)+bs.length := by
            change c+(bs.length+1)=(c+1)+bs.length
            rw [Nat.add_assoc,Nat.add_comm 1 bs.length]
          exact ⟨⟨hd,q.1⟩,q.2.1,shift.symm ▸ q.2.2.1,shift.symm ▸ q.2.2.2.1,q.2.2.2.2⟩
        · rw [if_neg hv] at h; contradiction
      · rw [if_neg hd] at h; contradiction
    · rw [if_neg hc'] at h; contradiction

theorem scan_complete (a c : Nat) (bs : List Nat) (hb : valid bs)
    (hv : value a bs<word) (hl : c+bs.length≤20) (hp : 0<c+bs.length) :
    scanWith specStep a c bs = some (value a bs) := by
  induction bs generalizing a c with
  | nil =>
    change (if c=0 then none else some a)=some a
    exact if_neg (Nat.ne_of_gt hp)
  | cons b bs ih =>
    have shift : c+(b::bs).length=(c+1)+bs.length := by
      change c+(bs.length+1)=(c+1)+bs.length
      rw [Nat.add_assoc,Nat.add_comm 1 bs.length]
    rw [shift] at hl hp
    have hc : c<20 := Nat.le_trans (Nat.le_add_right (c+1) bs.length) hl
    have hn : a*10+digit b<word := Nat.lt_of_le_of_lt (val_grows _ bs) hv
    change (match specStep a c b with | none => none | some v => scanWith specStep v (c+1) bs)=some (value (a*10+digit b) bs)
    unfold specStep
    have hbyte : 48≤b ∧ b≤57 := hb.1
    rw [if_pos hc,if_pos hbyte,if_pos hn]
    exact ih _ _ hb.2 hv hl hp

theorem parser_sound (argc : Nat) (bs : List Nat) (v : Nat)
    (h : parseMachine argc bs = some v) :
    argc=2 ∧ valid bs ∧ value 0 bs=v ∧ 0<bs.length ∧ bs.length≤20 ∧ v<word := by
  rw [parse_agrees] at h
  unfold parseSpec at h
  by_cases hc : argc=2
  · rw [if_pos hc] at h
    have q := scan_sound 0 0 bs v (by decide) (by decide) h
    rw [Nat.zero_add] at q
    exact ⟨hc,q⟩
  · rw [if_neg hc] at h; contradiction

theorem parser_complete (bs : List Nat) (h : valid bs) (hn : 0<bs.length)
    (h20 : bs.length≤20) (hv : value 0 bs<word) :
    parseMachine 2 bs = some (value 0 bs) := by
  rw [parse_agrees]
  change scanWith specStep 0 0 bs = _
  exact scan_complete 0 0 bs h hv (Nat.zero_add _ ▸ h20) (Nat.zero_add _ ▸ hn)

-- Constructive quotient/remainder witness for the x86 DIV contract.
-- This is a logical definition, NOT a repeated-subtraction native algorithm.
def qr : Nat → Nat × Nat
  | 0 => (0,0)
  | n+1 =>
    let (q,r) := qr n
    if r=9 then (q+1,0) else (q,r+1)

def quot10 (n : Nat) := (qr n).1
def rem10 (n : Nat) := (qr n).2

theorem qr_property (n : Nat) : 10*quot10 n+rem10 n=n ∧ rem10 n<10 := by
  induction n with
  | zero => exact ⟨rfl,by decide⟩
  | succ n ih =>
    cases e : qr n with
    | mk q r =>
      change 10*(qr n).1+(qr n).2=n ∧ (qr n).2<10 at ih
      rw [e] at ih
      change 10*q+r=n ∧ r<10 at ih
      change 10*(qr (n+1)).1+(qr (n+1)).2=n+1 ∧ (qr (n+1)).2<10
      unfold qr
      rw [e]
      change 10*(if r=9 then (q+1,0) else (q,r+1)).1+(if r=9 then (q+1,0) else (q,r+1)).2=n+1 ∧ (if r=9 then (q+1,0) else (q,r+1)).2<10
      by_cases h : r=9
      · rw [if_pos h]
        change 10*(q+1)+0=n+1 ∧ 0<10
        refine ⟨?_,by decide⟩
        change 10*(q+1)+0=n+1
        rw [Nat.mul_succ,Nat.add_zero,←ih.1,h,Nat.add_assoc]
      · rw [if_neg h]
        refine ⟨?_,?_⟩
        · change 10*q+(r+1)=n+1
          rw [←Nat.add_assoc,ih.1]
        · change r+1<10
          exact Nat.succ_lt_succ (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ ih.2) h)

-- Euclidean uniqueness: any hardware quotient and remainder satisfying the
-- DIV contract equal the constructive witness. No Nat.div axioms imported.
theorem qr_unique (n q r : Nat) (h : 10*q+r=n) (hr : r<10) :
    q=quot10 n ∧ r=rem10 n := by
  have p := qr_property n
  have bound (a b x : Nat) (hab : a<b) (hx : x<10) : 10*a+x<10*b :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hx _) (by
      rw [←Nat.mul_succ]
      exact Nat.mul_le_mul_left 10 hab)
  have hq : q=quot10 n := by
    apply Nat.le_antisymm
    · apply Nat.le_of_not_gt
      intro hh
      have lt := bound _ _ _ hh p.2
      rw [p.1] at lt
      exact Nat.not_lt_of_ge (h ▸ Nat.le_add_right (10*q) r) lt
    · apply Nat.le_of_not_gt
      intro hh
      have lt := bound _ _ _ hh hr
      rw [h] at lt
      have lower : 10*quot10 n≤n := by
        have lower := Nat.le_add_right (10*quot10 n) (rem10 n)
        rw [p.1] at lower
        exact lower
      exact Nat.not_lt_of_ge lower lt
  refine ⟨hq,?_⟩
  apply cancel_eq _ _ (10*quot10 n)
  rw [Nat.add_comm r, Nat.add_comm (rem10 n),←hq,h,hq,p.1]

theorem quot_bound (n q : Nat) (h : n<10*q) : quot10 n<q := by
  apply Nat.lt_of_not_ge
  intro hh
  have p := qr_property n
  have lower := Nat.le_add_right (10*quot10 n) (rem10 n)
  rw [p.1] at lower
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left 10 hh) lower) h

-- Specification builds the base-10 digits most-significant first.
def digits : Nat → Nat → Option (List Nat)
  | 0,_ => none
  | fuel+1,n =>
    let d := 48+rem10 n
    if quot10 n=0 then some [d]
    else (digits fuel (quot10 n)).map (fun xs => xs++[d])

-- DIV with RDX cleared computes q,r. ADD DL,48 makes one ASCII digit.
-- DEC RSI and store prepend it to the already initialized newline/suffix.
def printLoop : Nat → Nat → List Nat → Option (List Nat)
  | 0,_,_ => none
  | fuel+1,n,acc =>
    let d := 48+rem10 n
    if quot10 n=0 then some (d::acc)
    else printLoop fuel (quot10 n) (d::acc)

theorem print_agrees (fuel n : Nat) (acc : List Nat) :
    printLoop fuel n acc = (digits fuel n).map (fun xs => xs++acc) := by
  induction fuel generalizing n acc with
  | zero => rfl
  | succ fuel ih =>
    change (if quot10 n=0 then some ((48+rem10 n)::acc) else printLoop fuel (quot10 n) ((48+rem10 n)::acc)) =
      (if quot10 n=0 then some [48+rem10 n] else (digits fuel (quot10 n)).map (fun xs => xs++[48+rem10 n])).map (fun xs => xs++acc)
    by_cases h : quot10 n=0
    · rw [if_pos h,if_pos h]; rfl
    · rw [if_neg h,if_neg h,ih]
      cases hd : digits fuel (quot10 n) with
      | none => rfl
      | some xs =>
        change some (xs++((48+rem10 n)::acc)) = some ((xs++[48+rem10 n])++acc)
        rw [append_assoc']
        rfl

theorem ascii_remainder (n : Nat) : ascii (48+rem10 n) := by
  have h := (qr_property n).2
  exact ⟨Nat.le_add_right _ _,Nat.add_le_add_left (Nat.le_of_lt_succ h) _⟩

theorem remainder_digit (n : Nat) : digit (48+rem10 n)=rem10 n := sub_left_cancel _ _

-- The division theorem establishes exactly the digits, bound and value.
theorem digits_correct (fuel n : Nat) (hp : 0<fuel) (h : n<10^fuel) :
    ∃ xs, digits fuel n = some xs ∧ valid xs ∧ 0<xs.length ∧ xs.length≤fuel ∧ value 0 xs=n := by
  induction fuel generalizing n with
  | zero => exact False.elim (Nat.not_lt_zero _ hp)
  | succ f ih =>
    have ha := ascii_remainder n
    have hd := remainder_digit n
    have he := (qr_property n).1
    by_cases hz : quot10 n=0
    · refine ⟨[48+rem10 n],?_,⟨ha,True.intro⟩,Nat.zero_lt_succ _,Nat.succ_le_succ (Nat.zero_le f),?_⟩
      · change (if quot10 n=0 then some [48+rem10 n] else _)=_
        rw [if_pos hz]
      · change 0*10+digit (48+rem10 n)=n
        rw [Nat.zero_mul,Nat.zero_add,hd]
        rw [hz,Nat.mul_zero,Nat.zero_add] at he
        exact he
    · have hmul : n<10*10^f := by
        rw [Nat.mul_comm 10 (10^f),←Nat.pow_succ 10 f]
        exact h
      have hq : quot10 n<10^f := quot_bound n (10^f) hmul
      have hf : 0<f := by
        cases f with
        | zero => exact False.elim (hz (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hq)))
        | succ f => exact Nat.zero_lt_succ _
      obtain ⟨xs,hxs,hv,hpos,hlen,hval⟩ := ih (quot10 n) hf hq
      refine ⟨xs++[48+rem10 n],?_,valid_append _ _ hv ⟨ha,True.intro⟩,?_,?_,?_⟩
      · change (if quot10 n=0 then _ else (digits f (quot10 n)).map _)=_
        rw [if_neg hz,hxs]; rfl
      · rw [len_append]
        exact Nat.zero_lt_succ _
      · rw [len_append]
        exact Nat.succ_le_succ hlen
      · rw [value_append,hval]
        change (quot10 n)*10+digit (48+rem10 n)=n
        rw [hd,Nat.mul_comm (quot10 n) 10]
        exact he

-- Leading zeros are allowed on input, never emitted for a positive result.
def canonical (n : Nat) (xs : List Nat) : Prop :=
  if n=0 then xs=[48] else ∃ b bs, xs=b::bs ∧ 48<b

theorem digits_canonical (fuel n : Nat) (xs : List Nat) (h : digits fuel n=some xs) :
    canonical n xs := by
  induction fuel generalizing n xs with
  | zero => contradiction
  | succ f ih =>
    change (if quot10 n=0 then some [48+rem10 n] else (digits f (quot10 n)).map (fun ys => ys++[48+rem10 n]))=some xs at h
    by_cases hz : quot10 n=0
    · rw [if_pos hz] at h
      cases h
      have p := (qr_property n).1
      rw [hz,Nat.mul_zero,Nat.zero_add] at p
      unfold canonical
      by_cases hn : n=0
      · rw [if_pos hn,p,hn]
      · rw [if_neg hn,p]
        exact ⟨48+n,[],rfl,Nat.add_lt_add_left (Nat.pos_of_ne_zero hn) 48⟩
    · rw [if_neg hz] at h
      cases e : digits f (quot10 n) with
      | none => rw [e] at h; contradiction
      | some ys =>
        rw [e] at h
        cases h
        have c := ih (quot10 n) ys e
        unfold canonical at c
        rw [if_neg hz] at c
        obtain ⟨b,bs,hy,hb⟩ := c
        have hn : n≠0 := by
          intro hz'
          rw [hz'] at hz
          exact hz rfl
        unfold canonical
        rw [if_neg hn,hy]
        exact ⟨b,bs++[48+rem10 n],rfl,hb⟩

-- Read count includes the NUL or the first rejected byte. At most 21
-- byte reads occur: the actual machine tests NUL before length.
def readCount (a c : Nat) : List Nat → Nat
  | [] => 1
  | b::bs =>
    match machineStep a c b with
    | none => 1
    | some x => 1+readCount x (c+1) bs

theorem read_bound (a c : Nat) (bs : List Nat) (hc : c≤20) :
    readCount a c bs+c≤21 := by
  induction bs generalizing a c with
  | nil =>
    exact Nat.add_le_add_left hc 1
  | cons b bs ih =>
    change (match machineStep a c b with | none => 1 | some x => 1+readCount x (c+1) bs)+c≤21
    cases h : machineStep a c b with
    | none => exact Nat.add_le_add_left hc 1
    | some x =>
      have hl : c<20 := by
        unfold machineStep at h
        by_cases hlt : c<20
        · exact hlt
        · rw [if_neg hlt] at h; contradiction
      have hb := ih x (c+1) hl
      change (1+readCount x (c+1) bs)+c≤21
      rw [Nat.add_comm 1 (readCount x (c+1) bs),Nat.add_assoc,Nat.add_comm 1 c]
      exact hb

def writeStatus (requested returned : Nat) : Nat := if returned=requested then 0 else 1

theorem write_status_ok (requested returned : Nat) : writeStatus requested returned = 0 ↔ returned=requested := by
  unfold writeStatus
  by_cases h : returned=requested
  · rw [if_pos h]; exact ⟨fun _ => h,fun _ => rfl⟩
  · rw [if_neg h]; exact ⟨fun e => False.elim (Nat.noConfusion e),fun e => False.elim (h e)⟩

-- Printer buffer is 32 bytes, newline at 31, one preceding byte per
-- digit, and one temporary push outside the buffer (40 bytes total).
theorem printer_roundtrip (n : Nat) (hn : n<word) :
    ∃ xs, printLoop 20 n [10] = some (xs++[10]) ∧ valid xs ∧
      0<xs.length ∧ xs.length≤20 ∧ 11≤31-xs.length ∧
      xs.length+1≤21 ∧ canonical n xs ∧ parseMachine 2 xs=some n := by
  have hpow : n<10^20 := Nat.lt_of_lt_of_le hn (by decide : word≤10^20)
  obtain ⟨xs,hd,hv,hp,hl,hval⟩ := digits_correct 20 n (by decide) hpow
  refine ⟨xs,?_,hv,hp,hl,?_,Nat.succ_le_succ hl,digits_canonical 20 n xs hd,?_⟩
  · rw [print_agrees,hd]; rfl
  · apply cancel_le _ _ xs.length
    rw [sub_add 31 xs.length (Nat.le_trans hl (by decide : 20≤31))]
    exact Nat.add_le_add_left hl 11
  · rw [parser_complete xs hv hp hl (hval.symm ▸ hn),hval]

-- Decode each instruction (including register operands and immediates),
-- relative branch target and length. No Rust-provided region offsets.
-- Numeric operation tags with one immediate/target; code equality is simple
-- structural arithmetic, rather than a quadratic derived enum decoder.
structure Ins where
  tag : Nat
  arg : Nat
  deriving DecidableEq, Repr

namespace Ins
def jmp (target : Nat) : Ins := ⟨0,target⟩
def jz (target : Nat) : Ins := ⟨1,target⟩
def jnz (target : Nat) : Ins := ⟨2,target⟩
def jae (target : Nat) : Ins := ⟨3,target⟩
def ja (target : Nat) : Ins := ⟨4,target⟩
def jb (target : Nat) : Ins := ⟨5,target⟩
def push (n : Nat) : Ins := ⟨6,n⟩
def popRax : Ins := ⟨7,0⟩
def popRdi : Ins := ⟨8,0⟩
def popRcx : Ins := ⟨9,0⟩
def syscall : Ins := ⟨10,0⟩
def cmpArgc (n : Nat) : Ins := ⟨11,n⟩
def loadArgv (offset : Nat) : Ins := ⟨12,offset⟩
def clearRax : Ins := ⟨13,0⟩
def clearCount : Ins := ⟨14,0⟩
def readByte : Ins := ⟨15,0⟩
def testByte : Ins := ⟨16,0⟩
def cmpCount (n : Nat) : Ins := ⟨17,n⟩
def subDigit (n : Nat) : Ins := ⟨18,n⟩
def cmpDigit (n : Nat) : Ins := ⟨19,n⟩
def saveDigit : Ins := ⟨20,0⟩
def multiply : Ins := ⟨21,0⟩
def addDigit : Ins := ⟨22,0⟩
def incPtr : Ins := ⟨23,0⟩
def incCount : Ins := ⟨24,0⟩
def testCount : Ins := ⟨25,0⟩
def allocate (n : Nat) : Ins := ⟨26,n⟩
def endPtr (offset : Nat) : Ins := ⟨27,offset⟩
def storeByte (b : Nat) : Ins := ⟨28,b⟩
def saveEnd : Ins := ⟨29,0⟩
def clearRdx : Ins := ⟨30,0⟩
def divide : Ins := ⟨31,0⟩
def addAscii (n : Nat) : Ins := ⟨32,n⟩
def decPtr : Ins := ⟨33,0⟩
def storeDigit : Ins := ⟨34,0⟩
def testRax : Ins := ⟨35,0⟩
def endPlus (n : Nat) : Ins := ⟨36,n⟩
def lengthFromPtr : Ins := ⟨37,0⟩
def fdFromRax : Ins := ⟨38,0⟩
def clearRdi : Ins := ⟨39,0⟩
def cmpWritten : Ins := ⟨40,0⟩
def setneDIL : Ins := ⟨41,0⟩
end Ins

abbrev Code := List (Nat × (Ins × Nat))

def relative (pc d : Nat) : Option Nat :=
  if d<128 then some (pc+2+d)
  else if d<256 ∧ 256-d≤pc+2 then some (pc+2-(256-d)) else none

def one (pc : Nat) (bs : List Nat) : Option (Ins × Nat) :=
  match bs with
  | 235::d::_ => (relative pc d).map (fun x => (.jmp x,2))
  | 116::d::_ => (relative pc d).map (fun x => (.jz x,2))
  | 117::d::_ => (relative pc d).map (fun x => (.jnz x,2))
  | 115::d::_ => (relative pc d).map (fun x => (.jae x,2))
  | 119::d::_ => (relative pc d).map (fun x => (.ja x,2))
  | 114::d::_ => (relative pc d).map (fun x => (.jb x,2))
  | 106::n::_ => if n<128 then some (.push n,2) else none
  | 88::_ => some (.popRax,1)
  | 95::_ => some (.popRdi,1)
  | 89::_ => some (.popRcx,1)
  | 15::5::_ => some (.syscall,2)
  | 72::131::60::36::n::_ => some (.cmpArgc n,5)
  | 72::139::116::36::n::_ => some (.loadArgv n,5)
  | 49::192::_ => some (.clearRax,2)
  | 69::49::192::_ => some (.clearCount,3)
  | 15::182::22::_ => some (.readByte,3)
  | 132::210::_ => some (.testByte,2)
  | 65::131::248::n::_ => some (.cmpCount n,4)
  | 131::234::n::_ => some (.subDigit n,3)
  | 131::250::n::_ => some (.cmpDigit n,3)
  | 65::137::209::_ => some (.saveDigit,3)
  | 72::247::225::_ => some (.multiply,3)
  | 76::1::200::_ => some (.addDigit,3)
  | 72::255::198::_ => some (.incPtr,3)
  | 65::255::192::_ => some (.incCount,3)
  | 69::133::192::_ => some (.testCount,3)
  | 72::131::236::n::_ => some (.allocate n,4)
  | 72::141::116::36::n::_ => some (.endPtr n,5)
  | 198::6::n::_ => some (.storeByte n,3)
  | 73::137::240::_ => some (.saveEnd,3)
  | 49::210::_ => some (.clearRdx,2)
  | 72::247::241::_ => some (.divide,3)
  | 128::194::n::_ => some (.addAscii n,3)
  | 72::255::206::_ => some (.decPtr,3)
  | 136::22::_ => some (.storeDigit,2)
  | 72::133::192::_ => some (.testRax,3)
  | 73::141::80::n::_ => some (.endPlus n,4)
  | 72::41::242::_ => some (.lengthFromPtr,3)
  | 137::199::_ => some (.fdFromRax,2)
  | 49::255::_ => some (.clearRdi,2)
  | 72::57::208::_ => some (.cmpWritten,3)
  | 64::15::149::199::_ => some (.setneDIL,4)
  | _ => none

def decodeAll : Nat → Nat → List Nat → Option Code
  | 0,_,bs => if bs.isEmpty then some [] else none
  | fuel+1,pc,bs => if bs.isEmpty then some [] else do
    let (op,len) ← one pc bs
    let rest ← decodeAll fuel (pc+len) (bs.drop len)
    some ((pc,(op,len))::rest)

-- Independently spelled control-flow graph and instruction operands.
def parserCode : Code :=
  [(0,(.jmp 10,2)),(2,(.push 2,2)),(4,(.popRdi,1)),
   (5,(.push 60,2)),(7,(.popRax,1)),(8,(.syscall,2)),
   (10,(.cmpArgc 2,5)),(15,(.jnz 2,2)),(17,(.loadArgv 16,5)),
   (22,(.clearRax,2)),(24,(.clearCount,3)),(27,(.push 10,2)),
   (29,(.popRcx,1)),(30,(.readByte,3)),(33,(.testByte,2)),
   (35,(.jz 72,2)),(37,(.cmpCount 20,4)),(41,(.jae 2,2)),
   (43,(.subDigit 48,3)),(46,(.cmpDigit 9,3)),(49,(.ja 2,2)),
   (51,(.saveDigit,3)),(54,(.multiply,3)),(57,(.jb 2,2)),
   (59,(.addDigit,3)),(62,(.jb 2,2)),(64,(.incPtr,3)),
   (67,(.incCount,3)),(70,(.jmp 30,2)),(72,(.testCount,3)),(75,(.jz 2,2))]

def printerCode : Code :=
  [(0,(.allocate 32,4)),(4,(.endPtr 31,5)),(9,(.storeByte 10,3)),
   (12,(.saveEnd,3)),(15,(.push 10,2)),(17,(.popRcx,1)),
   (18,(.clearRdx,2)),(20,(.divide,3)),(23,(.addAscii 48,3)),
   (26,(.decPtr,3)),(29,(.storeDigit,2)),(31,(.testRax,3)),
   (34,(.jnz 18,2)),(36,(.endPlus 1,4)),(40,(.lengthFromPtr,3)),
   (43,(.push 1,2)),(45,(.popRax,1)),(46,(.fdFromRax,2)),
   (48,(.syscall,2)),(50,(.clearRdi,2)),(52,(.cmpWritten,3)),
   (55,(.setneDIL,4)),(59,(.push 60,2)),(61,(.popRax,1)),(62,(.syscall,2))]

-- Instruction-step semantics for the printer's actual digit loop.
-- Offset-pointer and list memory model the backwards initialized suffix
-- of the stack buffer; RDX=0 and RCX=10 are explicit DIV preconditions.
structure PrintState where
  pc : Nat
  a : Nat
  d : Nat
  ptr : Nat
  bytes : List Nat
  zero : Bool

def fetch (p : Code) (pc : Nat) : Option (Ins × Nat) :=
  match p with
  | [] => none
  | (addr,op)::rest => if addr=pc then some op else fetch rest pc

def printExec (op : Ins) (len : Nat) (r : PrintState) : Option PrintState :=
  let next := r.pc+len
  match op.tag with
  | 30 => some { r with pc:=next,d:=0 } -- XOR EDX,EDX
  | 31 => if r.d=0 then some { r with pc:=next,a:=quot10 r.a,d:=rem10 r.a } else none
  | 32 => if r.d+op.arg<256 then some { r with pc:=next,d:=r.d+op.arg } else none
  | 33 => if 0<r.ptr then some { r with pc:=next,ptr:=r.ptr-1 } else none
  | 34 => if r.ptr<31 ∧ r.d<256 then some { r with pc:=next,bytes:=r.d::r.bytes } else none
  | 35 => some { r with pc:=next,zero:=decide (r.a=0) }
  | 2 => some {r with pc:=if r.zero then next else op.arg}
  | _ => none

def printInstruction (p : Code) (r : PrintState) : Option PrintState := do
  let (op,len) ← fetch p r.pc
  printExec op len r

inductive PrintReach (p : Code) : PrintState → PrintState → Prop
  | refl (s : PrintState) : PrintReach p s s
  | hop {s t u : PrintState} : printInstruction p s = some t →
      PrintReach p t u → PrintReach p s u

theorem PrintReach.append {p : Code} {s t u : PrintState}
    (h : PrintReach p s t) (k : PrintReach p t u) : PrintReach p s u := by
  induction h with
  | refl => exact k
  | hop hs _ ih => exact .hop hs (ih k)

-- The seven actual instructions at PC 18..35 implement precisely one
-- division/ASCII/store/test/back-edge, including memory offset bounds.
theorem print_iteration (n d ptr : Nat) (acc : List Nat) (z : Bool)
    (hp : 0<ptr) (hh : ptr≤31) :
    PrintReach printerCode ⟨18,n,d,ptr,acc,z⟩
      ⟨if decide (quot10 n=0) then 36 else 18,quot10 n,rem10 n+48,ptr-1,
        (rem10 n+48)::acc,decide (quot10 n=0)⟩ := by
  let q := quot10 n
  let r := rem10 n
  have hr : r+48<256 := Nat.lt_of_lt_of_le
    (Nat.add_lt_add_right (qr_property n).2 48) (by decide : 58≤256)
  have hb : ptr-1<31 := by
    cases ptr with
    | zero => exact False.elim (Nat.not_lt_zero _ hp)
    | succ ptr =>
      change ptr<31
      exact hh
  apply PrintReach.hop (t:=⟨20,n,0,ptr,acc,z⟩)
  · rfl
  apply PrintReach.hop (t:=⟨23,q,r,ptr,acc,z⟩)
  · rfl
  apply PrintReach.hop (t:=⟨26,q,r+48,ptr,acc,z⟩)
  · change (if r+48<256 then _ else none)=_
    rw [if_pos hr]; rfl
  apply PrintReach.hop (t:=⟨29,q,r+48,ptr-1,acc,z⟩)
  · change (if 0<ptr then _ else none)=_
    rw [if_pos hp]
  apply PrintReach.hop (t:=⟨31,q,r+48,ptr-1,(r+48)::acc,z⟩)
  · change (if ptr-1<31 ∧ r+48<256 then _ else none)=_
    rw [if_pos (And.intro hb hr)]
  apply PrintReach.hop (t:=⟨34,q,r+48,ptr-1,(r+48)::acc,decide (q=0)⟩)
  · rfl
  apply PrintReach.hop
  · rfl
  exact PrintReach.refl _

-- Compose the verified seven-instruction iterations. The proof fuel
-- is not runtime code; the decoded JNZ exits when the quotient is zero.
theorem printer_execution (fuel n d ptr : Nat) (acc out : List Nat) (z : Bool)
    (hp : fuel≤ptr) (hh : ptr≤31) (h : printLoop fuel n acc=some out) :
    ∃ r, PrintReach printerCode ⟨18,n,d,ptr,acc,z⟩ r ∧
      r.pc=36 ∧ r.a=0 ∧ r.bytes=out ∧ r.ptr≤ptr := by
  induction fuel generalizing n d ptr acc out z with
  | zero => contradiction
  | succ f ih =>
    have hpos : 0<ptr := Nat.lt_of_lt_of_le (Nat.zero_lt_succ f) hp
    have it := print_iteration n d ptr acc z hpos hh
    have hprev : f≤ptr-1 := by
      cases ptr with
      | zero => exact False.elim (Nat.not_lt_zero _ hpos)
      | succ ptr => exact Nat.le_of_succ_le_succ hp
    have hle : ptr-1≤ptr := Nat.sub_le _ _
    change (if quot10 n=0 then some ((48+rem10 n)::acc) else
      printLoop f (quot10 n) ((48+rem10 n)::acc))=some out at h
    rw [Nat.add_comm 48 (rem10 n)] at h
    by_cases hz : quot10 n=0
    · rw [if_pos hz] at h
      have hb : decide (quot10 n=0)=true := decide_eq_true hz
      rw [hb] at it
      cases h
      exact ⟨_,it,rfl,hz,rfl,hle⟩
    · rw [if_neg hz] at h
      have hb : decide (quot10 n=0)=false := decide_eq_false hz
      rw [hb] at it
      obtain ⟨r,reach,pc,zero,bytes,ptrle⟩ :=
        ih (quot10 n) (rem10 n+48) (ptr-1) ((rem10 n+48)::acc) out false hprev (Nat.le_trans hle hh) h
      exact ⟨r,PrintReach.append it reach,pc,zero,bytes,Nat.le_trans ptrle hle⟩

def leBytes (n : Nat) : Nat → List Nat
  | 0 => []
  | k+1 => n%256 :: leBytes (n/256) k

-- Independent compact ELF header check: one RX load, non-executable
-- stack; entry 176. It is not a general ELF loader proof.
def header (size : Nat) : List Nat :=
  [127,69,76,70,2,1,1,0,0,0,0,0,0,0,0,0] ++
  leBytes 3 2 ++ leBytes 62 2 ++ leBytes 1 4 ++ leBytes 176 8 ++
  leBytes 64 8 ++ leBytes 0 8 ++ leBytes 0 4 ++
  leBytes 64 2 ++ leBytes 56 2 ++ leBytes 2 2 ++
  leBytes 0 2 ++ leBytes 0 2 ++ leBytes 0 2 ++
  leBytes 1 4 ++ leBytes 5 4 ++ leBytes 0 8 ++ leBytes 0 8 ++ leBytes 0 8 ++
  leBytes size 8 ++ leBytes size 8 ++ leBytes 4096 8 ++
  leBytes 1685382481 4 ++ leBytes 6 4 ++
  leBytes 0 8 ++ leBytes 0 8 ++ leBytes 0 8 ++ leBytes 0 8 ++ leBytes 0 8 ++ leBytes 16 8

def decodeImage (bs : List Nat) : Option (Code × Code) :=
  if bs.length<317 ∨ 512<bs.length then none
  else if bs.take 176=header bs.length then do
    let p ← decodeAll 77 0 ((bs.drop 176).take 77)
    let q ← decodeAll 64 0 (bs.drop (bs.length-64))
    some (p,q)
  else none

-- The restricted decoded CFG is admitted as these two adapter blocks.
-- The mathematical machine model above implements the parser loop,
-- separate carry checks, backwards digit store, and write/exit policy.
-- It isn't a generic per-instruction x86 transition system.
abbrev admittedImage (bs : List Nat) : Prop :=
  decodeImage bs=some (parserCode,printerCode)

def decodedParse (bs : List Nat) (argc : Nat) (arg : List Nat) : Option (Option Nat) :=
  if admittedImage bs then some (parseMachine argc arg) else none

def decodedPrint (bs : List Nat) (n : Nat) : Option (List Nat) :=
  if admittedImage bs then printLoop 20 n [10] else none

theorem decoded_parser (bs : List Nat) (h : admittedImage bs) (argc : Nat) (arg : List Nat) :
    decodedParse bs argc arg=some (parseSpec argc arg) := by
  unfold decodedParse
  rw [if_pos h,parse_agrees]

theorem decoded_printer (bs : List Nat) (h : admittedImage bs) (n : Nat) (hn : n<word) :
    ∃ xs, decodedPrint bs n=some (xs++[10]) ∧ valid xs ∧
      0<xs.length ∧ xs.length≤20 ∧ 11≤31-xs.length ∧ xs.length+1≤21 ∧
      canonical n xs ∧ decodedParse bs 2 xs=some (some n) := by
  obtain ⟨xs,hp,hv,hnz,h20,hb,hl,hcanon,hr⟩ := printer_roundtrip n hn
  refine ⟨xs,?_,hv,hnz,h20,hb,hl,hcanon,?_⟩
  · unfold decodedPrint
    rw [if_pos h]
    exact hp
  · unfold decodedParse
    rw [if_pos h,hr]

#print axioms sub_add
#print axioms cancel_le
#print axioms cancel_eq
#print axioms len_append
#print axioms append_assoc'
#print axioms sub_left_cancel
#print axioms qr_property
#print axioms qr_unique
#print axioms quot_bound
#print axioms digits_canonical
#print axioms read_bound
#print axioms PrintReach.append
#print axioms print_iteration
#print axioms printer_execution
#print axioms decoded_parser
#print axioms decoded_printer
#print axioms byte_check
#print axioms machine_step_agrees
#print axioms scan_agrees
#print axioms parse_agrees
#print axioms value_append
#print axioms valid_append
#print axioms val_grows
#print axioms scan_sound
#print axioms scan_complete
#print axioms parser_sound
#print axioms parser_complete
#print axioms print_agrees
#print axioms ascii_remainder
#print axioms remainder_digit
#print axioms digits_correct
#print axioms write_status_ok
#print axioms printer_roundtrip
end NiyamNativeIO
