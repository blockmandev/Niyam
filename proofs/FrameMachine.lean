-- M8.6: generalized bounded word-slot frames and explicit named leases.
namespace NiyamFrameMachine
def wordLimit : Nat := 18446744073709551616

inductive Expr where
  | input | lit (n : Nat) | add (a b : Expr)
  deriving DecidableEq, Repr

def eval (n : Nat) : Expr → Nat
  | .input => n
  | .lit k => k
  | .add a b => eval n a + eval n b

theorem eval_mono (a : Expr) (n limit : Nat) (h : n≤limit) :
    eval n a ≤ eval limit a := by
  induction a with
  | input => exact h
  | lit k => exact Nat.le_refl _
  | add a b ih₁ ih₂ => exact Nat.add_le_add ih₁ ih₂

def put {α : Type} (m : Nat → Option α) (i : Nat) (v : Option α) :=
  fun j => if j=i then v else m j

def transfer {α : Type} (m : Nat → Option α) (old fresh : Nat) (v : α) :=
  put (put m old none) fresh (some v)

theorem transfer_revokes {α : Type} (m : Nat → Option α) (old fresh : Nat) (v : α) (h : old≠fresh) :
    transfer m old fresh v old = none ∧ transfer m old fresh v fresh = some v := by
  unfold transfer put
  rw [if_neg h, if_pos rfl, if_pos rfl]
  exact ⟨rfl,rfl⟩

inductive Op where
  | loadA (d : Nat) | loadC (d : Nat) | storeA (d : Nat)
  | addImmediate (k : Nat) | addC | literal (k : Nat)
  deriving DecidableEq, Repr

-- Source-bound lease compiler. One owner per allocated source slot;
-- every new name is its sequential binding ID; move consumes old ID.
inductive Binding where
  | copy (old : Nat) | plus (old k : Nat) | sum (a b : Nat)
  | literal (k : Nat) | move (old : Nat)
  deriving Repr

structure Lease where
  slot : Nat
  expr : Expr

structure PlanState where
  names : Nat → Option Lease
  fresh : Nat
  slots : Nat
  ops : List Op

def initialPlan : PlanState :=
  ⟨put (fun _ => none) 0 (some ⟨0,.input⟩),1,1,[.storeA 0]⟩

def claim (s : PlanState) (e : Expr) (ops : List Op) : Option PlanState :=
  if s.slots < 8 then
    match s.names s.fresh with
    | none => some ⟨put s.names s.fresh (some ⟨s.slots*8,e⟩),
        s.fresh+1,s.slots+1,s.ops ++ ops ++ [.storeA (s.slots*8)]⟩
    | some _ => none
  else none

def planStep (s : PlanState) : Binding → Option PlanState
  | .copy old => do
      let l ← s.names old
      claim s l.expr [.loadA l.slot]
  | .plus old k => do
      let l ← s.names old
      claim s (.add l.expr (.lit k)) [.loadA l.slot,.addImmediate k]
  | .sum a b => do
      let x ← s.names a
      let y ← s.names b
      claim s (.add x.expr y.expr) [.loadA x.slot,.loadC y.slot,.addC]
  | .literal k => claim s (.lit k) [.literal k]
  | .move old => do
      let l ← s.names old
      if old≠s.fresh then
        match s.names s.fresh with
        | none => some {s with names:=transfer s.names old s.fresh l,fresh:=s.fresh+1}
        | some _ => none
      else none

def runPlan : List Binding → PlanState → Option PlanState
  | [],s => some s
  | b::bs,s => do let t ← planStep s b; runPlan bs t

def validatePlan (bs : List Binding) (output : Nat) : Option (Nat × List Op × Expr) := do
  let s ← runPlan bs initialPlan
  let l ← s.names output
  some (s.slots*8,s.ops ++ [.loadA l.slot],l.expr)

-- Independent decoder for the branch-free body. RSP displacements
-- are byte offsets. Only a matching bounded SUB/ADD frame pair and
-- XOR ECX,ECX initialization are admitted.
def imm (a b c d : Nat) := a+256*b+65536*c+16777216*d
def one (bs : List Nat) : Option (Op × Nat) :=
  match bs with
  | 72::139::68::36::d::_ => some (.loadA d,5)
  | 72::139::76::36::d::_ => some (.loadC d,5)
  | 72::137::68::36::d::_ => some (.storeA d,5)
  | 72::5::a::b::c::d::_ => some (.addImmediate (imm a b c d),6)
  | 72::1::200::_ => some (.addC,3)
  | 184::a::b::c::d::_ => some (.literal (imm a b c d),5)
  | _ => none

def decodeBody : Nat → List Nat → Option (List Op)
  | 0,bs => if bs.isEmpty then some [] else none
  | fuel+1,bs => if bs.isEmpty then some [] else do
      let (op,len) ← one bs
      let rest ← decodeBody fuel (bs.drop len)
      some (op::rest)

def validFrame (f : Nat) : Prop := 8≤f ∧ f≤64 ∧ f%8=0
instance (f : Nat) : Decidable (validFrame f) := by unfold validFrame; infer_instance

def decodeCore (bs : List Nat) : Option (Nat × List Op) :=
  match bs with
  | 72::131::236::f::49::201::rest =>
    if validFrame f && rest.length≥4 && rest.drop (rest.length-4) == [72,131,196,f] then do
      let ops ← decodeBody rest.length (rest.take (rest.length-4))
      some (f,ops)
    else none
  | _ => none

def valid (f d : Nat) : Prop := d%8=0 ∧ d+8≤f
instance (f d : Nat) : Decidable (valid f d) := by unfold valid; infer_instance

structure Sym where
  a : Expr
  c : Expr
  mem : Nat → Option Expr

structure Concrete where
  a : Nat
  c : Nat
  mem : Nat → Option Nat

def startSym : Sym := ⟨.input,.lit 0,fun _=>none⟩
def instantiate (n : Nat) (s : Sym) : Concrete :=
  ⟨eval n s.a,eval n s.c,fun j => (s.mem j).map (eval n)⟩

def fit (limit : Nat) (e : Expr) : Prop := eval limit e < wordLimit
instance (limit : Nat) (e : Expr) : Decidable (fit limit e) := by unfold fit; infer_instance

def symStep (f limit : Nat) (s : Sym) : Op → Option Sym
  | .storeA d => if valid f d ∧ fit limit s.a then some {s with mem:=put s.mem d (some s.a)} else none
  | .loadA d => if valid f d then do
      let v ← s.mem d
      if fit limit v then some {s with a:=v} else none
    else none
  | .loadC d => if valid f d then do
      let v ← s.mem d
      if fit limit v then some {s with c:=v} else none
    else none
  | .addImmediate k => if k<2147483648 ∧ fit limit (.add s.a (.lit k)) then
      some {s with a:=.add s.a (.lit k)} else none
  | .addC => if fit limit (.add s.a s.c) then some {s with a:=.add s.a s.c} else none
  | .literal k => if k<4294967296 then some {s with a:=.lit k} else none

def exec (f : Nat) (s : Concrete) : Op → Option Concrete
  | .storeA d => if valid f d ∧ s.a<wordLimit then some {s with mem:=put s.mem d (some s.a)} else none
  | .loadA d => if valid f d then do
      let v ← s.mem d
      if v<wordLimit then some {s with a:=v} else none
    else none
  | .loadC d => if valid f d then do
      let v ← s.mem d
      if v<wordLimit then some {s with c:=v} else none
    else none
  | .addImmediate k => if k<2147483648 ∧ s.a+k<wordLimit then some {s with a:=s.a+k} else none
  | .addC => if s.a+s.c<wordLimit then some {s with a:=s.a+s.c} else none
  | .literal k => if k<4294967296 then some {s with a:=k} else none

theorem fit_sound (n l : Nat) (e : Expr) (hn : n≤l) (h : fit l e) :
    eval n e<wordLimit := Nat.lt_of_le_of_lt (eval_mono e n l hn) h

theorem map_put (n : Nat) (m : Nat→Option Expr) (i : Nat) (v : Expr) (j : Nat) :
    ((put m i (some v) j).map (eval n)) =
      put (fun j => (m j).map (eval n)) i (some (eval n v)) j := by
  unfold put
  by_cases h : j=i
  · rw [if_pos h,if_pos h]; rfl
  · rw [if_neg h,if_neg h]

-- For stores, avoid function extensionality by defining the concrete map
-- update pointwise and proving a value relation, rather than function equality.
def Related (n : Nat) (s : Sym) (r : Concrete) : Prop :=
  r.a=eval n s.a ∧ r.c=eval n s.c ∧ ∀ j, r.mem j=(s.mem j).map (eval n)

def AccessSafe (f base : Nat) (r : Concrete) (op : Op) : Prop :=
  match op with
  | .loadA d | .loadC d => valid f d ∧ base+d+8≤base+f ∧ ∃ v,r.mem d=some v ∧ v<wordLimit
  | .storeA d => valid f d ∧ base+d+8≤base+f ∧ r.a<wordLimit
  | _ => True

theorem addr_ok (f base d : Nat) (h : valid f d) : base+d+8≤base+f := by
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left h.2 base

theorem step_sound (f base n l : Nat) (s t : Sym) (r : Concrete) (op : Op)
    (hn : n≤l) (hr : Related n s r) (hs : symStep f l s op=some t) :
    ∃ r', exec f r op=some r' ∧ Related n t r' ∧ AccessSafe f base r op := by
  obtain ⟨ha,hc,hm⟩ := hr
  cases op
  case storeA d =>
    change (if valid f d ∧ fit l s.a then some {s with mem:=put s.mem d (some s.a)} else none)=some t at hs
    by_cases h : valid f d ∧ fit l s.a
    · rw [if_pos h] at hs
      cases hs
      have hword : r.a<wordLimit := ha.symm ▸ fit_sound n l s.a hn h.2
      refine ⟨{r with mem:=put r.mem d (some r.a)},?_,⟨ha,hc,?_⟩,h.1,addr_ok f base d h.1,hword⟩
      · change (if valid f d ∧ r.a<wordLimit then some _ else none)=_
        rw [if_pos ⟨h.1,hword⟩]
      · intro j
        change put r.mem d (some r.a) j = (put s.mem d (some s.a) j).map (eval n)
        unfold put
        by_cases he : j=d
        · rw [if_pos he,if_pos he,ha]; rfl
        · rw [if_neg he,if_neg he]; exact hm j
    · rw [if_neg h] at hs; contradiction
  case loadA d =>
    change (if valid f d then do let v ← s.mem d; if fit l v then some {s with a:=v} else none else none)=some t at hs
    by_cases hv : valid f d
    · rw [if_pos hv] at hs
      cases hm' : s.mem d with
      | none => rw [hm'] at hs; contradiction
      | some v =>
        rw [hm'] at hs
        change (if fit l v then some {s with a:=v} else none)=some t at hs
        by_cases hfit : fit l v
        · rw [if_pos hfit] at hs; cases hs
          have hword := fit_sound n l v hn hfit
          have hread : r.mem d=some (eval n v) := by rw [hm d,hm']; rfl
          refine ⟨{r with a:=eval n v},?_,⟨rfl,hc,hm⟩,hv,addr_ok f base d hv,eval n v,hread,hword⟩
          change (if valid f d then do let w ← r.mem d; if w<wordLimit then some {r with a:=w} else none else none)=_
          rw [if_pos hv,hread]
          change (if eval n v<wordLimit then some _ else none)=_
          rw [if_pos hword]
        · rw [if_neg hfit] at hs; contradiction
    · rw [if_neg hv] at hs; contradiction
  case loadC d =>
    change (if valid f d then do let v ← s.mem d; if fit l v then some {s with c:=v} else none else none)=some t at hs
    by_cases hv : valid f d
    · rw [if_pos hv] at hs
      cases hm' : s.mem d with
      | none => rw [hm'] at hs; contradiction
      | some v =>
        rw [hm'] at hs
        change (if fit l v then some {s with c:=v} else none)=some t at hs
        by_cases hfit : fit l v
        · rw [if_pos hfit] at hs; cases hs
          have hword := fit_sound n l v hn hfit
          have hread : r.mem d=some (eval n v) := by rw [hm d,hm']; rfl
          refine ⟨{r with c:=eval n v},?_,⟨ha,rfl,hm⟩,hv,addr_ok f base d hv,eval n v,hread,hword⟩
          change (if valid f d then do let w ← r.mem d; if w<wordLimit then some {r with c:=w} else none else none)=_
          rw [if_pos hv,hread]
          change (if eval n v<wordLimit then some _ else none)=_
          rw [if_pos hword]
        · rw [if_neg hfit] at hs; contradiction
    · rw [if_neg hv] at hs; contradiction
  case addImmediate k =>
    change (if k<2147483648 ∧ fit l (.add s.a (.lit k)) then some {s with a:=.add s.a (.lit k)} else none)=some t at hs
    by_cases h : k<2147483648 ∧ fit l (.add s.a (.lit k))
    · rw [if_pos h] at hs; cases hs
      have hw : r.a+k<wordLimit := by rw [ha]; exact fit_sound n l (.add s.a (.lit k)) hn h.2
      refine ⟨{r with a:=r.a+k},?_,⟨?_,hc,hm⟩,True.intro⟩
      · change (if k<2147483648 ∧ r.a+k<wordLimit then some _ else none)=_
        rw [if_pos ⟨h.1,hw⟩]
      · exact congrArg (fun x => x+k) ha
    · rw [if_neg h] at hs; contradiction
  case addC =>
    change (if fit l (.add s.a s.c) then some {s with a:=.add s.a s.c} else none)=some t at hs
    by_cases h : fit l (.add s.a s.c)
    · rw [if_pos h] at hs; cases hs
      have hw : r.a+r.c<wordLimit := by rw [ha,hc]; exact fit_sound n l (.add s.a s.c) hn h
      refine ⟨{r with a:=r.a+r.c},?_,⟨?_,hc,hm⟩,True.intro⟩
      · change (if r.a+r.c<wordLimit then some _ else none)=_
        rw [if_pos hw]
      · rw [ha,hc]; rfl
    · rw [if_neg h] at hs; contradiction
  case literal k =>
    change (if k<4294967296 then some {s with a:=.lit k} else none)=some t at hs
    by_cases h : k<4294967296
    · rw [if_pos h] at hs; cases hs
      refine ⟨{r with a:=k},?_,⟨rfl,hc,hm⟩,True.intro⟩
      change (if k<4294967296 then some _ else none)=_
      rw [if_pos h]
    · rw [if_neg h] at hs; contradiction

def symRun (f limit : Nat) : List Op → Sym → Option Sym
  | [],s => some s
  | op::ops,s => do let t ← symStep f limit s op; symRun f limit ops t

inductive SafeTrace (f base : Nat) : List Op → Concrete → Concrete → Prop
  | done (r) : SafeTrace f base [] r r
  | step {op ops r r' out} :
      exec f r op=some r' → AccessSafe f base r op →
      SafeTrace f base ops r' out → SafeTrace f base (op::ops) r out

theorem run_sound (f base n l : Nat) (ops : List Op) (s t : Sym) (r : Concrete)
    (hn : n≤l) (hr : Related n s r) (h : symRun f l ops s=some t) :
    ∃ out, SafeTrace f base ops r out ∧ Related n t out := by
  induction ops generalizing s r with
  | nil => cases h; exact ⟨r,.done _,hr⟩
  | cons op ops ih =>
    change (do let x ← symStep f l s op; symRun f l ops x)=some t at h
    cases hs : symStep f l s op with
    | none => rw [hs] at h; contradiction
    | some x =>
      rw [hs] at h
      obtain ⟨r',he,hrel,hsafe⟩ := step_sound f base n l s x r op hn hr hs
      obtain ⟨out,ht,hout⟩ := ih x r' hrel h
      exact ⟨out,.step he hsafe ht,hout⟩

-- Explicit stack lifetime at the core boundary: allocate a fresh empty
-- map at base, keep RSP at base, release exactly f bytes and revoke map.
structure Allocated where
  rsp : Nat
  entry : Nat
  size : Nat
  regs : Concrete

structure CoreExit where
  a : Nat
  rsp : Nat
  live : Bool

-- The matched native SUB and ADD RSP operations are modeled as checked
-- allocation/release transitions. The proof assumes mapped exclusive stack
-- backing; no actual allocation syscall is made by the core.
def allocate (f entry n : Nat) : Option Allocated :=
  if validFrame f ∧ f≤entry ∧ entry<wordLimit ∧ (entry-f)%8=0 then
    some ⟨entry-f,entry,f,⟨n,0,fun _=>none⟩⟩
  else none

def release (f : Nat) (s : Allocated) : Option CoreExit :=
  if s.size=f ∧ s.rsp+f=s.entry ∧ s.entry<wordLimit then
    some ⟨s.regs.a,s.rsp+f,false⟩ else none

theorem sub_exact (a b : Nat) : a+b-b=a := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ,Nat.succ_sub_succ_eq_sub,ih]

theorem allocate_ok (f base n : Nat) (hf : validFrame f) (ha : base%8=0) (hw : base+f<wordLimit) :
    allocate f (base+f) n=some ⟨base,base+f,f,⟨n,0,fun _=>none⟩⟩ := by
  unfold allocate
  rw [sub_exact]
  rw [if_pos ⟨hf,Nat.le_add_left f base,hw,ha⟩]

theorem release_ok (f base : Nat) (r : Concrete) (hw : base+f<wordLimit) :
    release f ⟨base,base+f,f,r⟩=some ⟨r.a,base+f,false⟩ := by
  change (if f=f ∧ base+f=base+f ∧ base+f<wordLimit then some (CoreExit.mk r.a (base+f) false) else none)=_
  rw [if_pos ⟨rfl,rfl,hw⟩]

theorem slot_disjoint (a b : Nat) (h : a<b) : a*8+8≤b*8 := by
  have x := Nat.mul_le_mul_right 8 h
  rw [Nat.succ_mul] at x
  exact x

theorem decoded_safe (bytes : List Nat) (f l n base : Nat) (ops : List Op)
    (t : Sym) (expected : Expr)
    (hd : decodeCore bytes=some (f,ops)) (hs : symRun f l ops startSym=some t)
    (he : t.a=expected) (hn : n≤l) (hf : validFrame f) (ha : base%8=0)
    (hw : base+f<wordLimit) :
    ∃ out exit, decodeCore bytes=some (f,ops) ∧
      allocate f (base+f) n=some ⟨base,base+f,f,⟨n,0,fun _=>none⟩⟩ ∧
      SafeTrace f base ops ⟨n,0,fun _=>none⟩ out ∧
      release f ⟨base,base+f,f,out⟩=some exit ∧ exit.a=eval n expected ∧
      exit.rsp=base+f ∧ exit.live=false ∧ validFrame f ∧ base%8=0 ∧ base+f<wordLimit := by
  have hr : Related n startSym ⟨n,0,fun _=>none⟩ := ⟨rfl,rfl,fun _=>rfl⟩
  obtain ⟨out,ht,ho⟩ := run_sound f base n l ops startSym t _ hn hr hs
  exact ⟨out,⟨out.a,base+f,false⟩,hd,allocate_ok f base n hf ha hw,ht,
    release_ok f base out hw,he ▸ ho.1,rfl,rfl,hf,ha,hw⟩

-- Negative checks of the executable lease/word model.
example : validatePlan [.move 0,.copy 0] 2 = none := rfl
example : validatePlan [.move 0] 0 = none := rfl
example : exec 16 ⟨1,0,fun _=>none⟩ (.loadA 0) = none := rfl
example : exec 16 ⟨1,0,fun _=>none⟩ (.storeA 16) = none := rfl
example : exec 16 ⟨1,0,fun _=>none⟩ (.storeA 1) = none := rfl

#print axioms sub_exact
#print axioms allocate_ok
#print axioms release_ok
#print axioms slot_disjoint
#print axioms eval_mono
#print axioms transfer_revokes
#print axioms fit_sound
#print axioms map_put
#print axioms addr_ok
#print axioms step_sound
#print axioms run_sound
#print axioms decoded_safe
end NiyamFrameMachine
