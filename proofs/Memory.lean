-- Experimental bounded-buffer resource model. Nat accounting has no wraparound.
namespace NiyamMemory

inductive BorrowMode where
  | free
  | shared (ids : List Nat)
  | exclusive (id : Nat)
  deriving DecidableEq

inductive Phase where
  | dead
  | live (owner : Nat) (mode : BorrowMode)

structure Slot where
  bytes : Nat
  phase : Phase

structure State where
  slots : List Slot
  next : Nat

inductive Command where
  | alloc (bytes : Nat)
  | move (slot handle : Nat)
  | borrowShared (slot handle : Nat)
  | borrowMut (slot handle : Nat)
  | endBorrow (slot handle : Nat)
  | read (slot handle offset width : Nat)
  | write (slot handle offset width : Nat)
  | release (slot handle : Nat)

def initial : State := ⟨[], 0⟩

def liveBytes : List Slot → Nat
  | [] => 0
  | ⟨n, .live _ _⟩ :: xs => n + liveBytes xs
  | ⟨_, .dead⟩ :: xs => liveBytes xs

def releasedBytes : List Slot → Nat
  | [] => 0
  | ⟨n, .dead⟩ :: xs => n + releasedBytes xs
  | ⟨_, .live _ _⟩ :: xs => releasedBytes xs

def allocatedBytes : List Slot → Nat
  | [] => 0
  | s :: xs => s.bytes + allocatedBytes xs

def clean : List Slot → Bool
  | [] => true
  | ⟨_, .dead⟩ :: xs => clean xs
  | ⟨_, .live _ _⟩ :: _ => false

theorem ledger (slots : List Slot) :
    allocatedBytes slots = releasedBytes slots + liveBytes slots := by
  induction slots with
  | nil => rfl
  | cons s tail ih =>
    cases s with
    | mk bytes phase =>
      cases phase with
      | dead =>
        change bytes + allocatedBytes tail = (bytes + releasedBytes tail) + liveBytes tail
        rw [ih, Nat.add_assoc]
      | live owner mode =>
        change bytes + allocatedBytes tail = releasedBytes tail + (bytes + liveBytes tail)
        rw [ih, Nat.add_left_comm bytes (releasedBytes tail) (liveBytes tail)]

theorem clean_live_zero (slots : List Slot) (h : clean slots = true) :
    liveBytes slots = 0 := by
  induction slots with
  | nil => rfl
  | cons s tail ih =>
    cases s with
    | mk bytes phase =>
      cases phase with
      | dead => exact ih h
      | live _ _ => contradiction

theorem clean_accounted (slots : List Slot) (h : clean slots = true) :
    allocatedBytes slots = releasedBytes slots := by
  rw [ledger, clean_live_zero slots h, Nat.add_zero]

def canRead (owner handle : Nat) : BorrowMode → Bool
  | .free => owner == handle
  | .shared ids => owner == handle || ids.contains handle
  | .exclusive id => id == handle

def canWrite (owner handle : Nat) : BorrowMode → Bool
  | .free => owner == handle
  | .shared _ => false
  | .exclusive id => id == handle

def inBounds (bytes offset width : Nat) : Bool :=
  decide (0 < width ∧ offset + width ≤ bytes)

theorem bounds_sound (bytes offset width : Nat) (h : inBounds bytes offset width = true) :
    0 < width ∧ offset + width ≤ bytes := of_decide_eq_true h

theorem shared_never_writable (owner handle : Nat) (ids : List Nat) :
    canWrite owner handle (.shared ids) = false := rfl

#print axioms bounds_sound
#print axioms shared_never_writable

/-- Tombstones never disappear; next advances on each new token. -/
def rawStep (s : State) (cmd : Command) : Option State := do
  let changeSlot := fun index bytes phase next =>
    some { slots := s.slots.set index ⟨bytes, phase⟩, next := next : State }
  let getLive := fun index => do
    let slot ← s.slots[index]?
    match slot.phase with
    | .dead => none
    | .live owner mode => some (slot.bytes, owner, mode)
  match cmd with
  | .alloc bytes =>
    if bytes > 0 then
      some ⟨s.slots ++ [⟨bytes, .live s.next .free⟩], s.next + 1⟩
    else none
  | .move i h =>
    let (bytes, owner, mode) ← getLive i
    if owner == h && mode == .free then
      changeSlot i bytes (.live s.next .free) (s.next + 1)
    else none
  | .borrowShared i h =>
    let (bytes, owner, mode) ← getLive i
    if owner != h then none else
      match mode with
      | .exclusive _ => none
      | .free => changeSlot i bytes (.live owner (.shared [s.next])) (s.next + 1)
      | .shared ids => changeSlot i bytes (.live owner (.shared (s.next :: ids))) (s.next + 1)
  | .borrowMut i h =>
    let (bytes, owner, mode) ← getLive i
    if owner == h && mode == .free then
      changeSlot i bytes (.live owner (.exclusive s.next)) (s.next + 1)
    else none
  | .endBorrow i h =>
    let (bytes, owner, mode) ← getLive i
    match mode with
    | .free => none
    | .exclusive id =>
      if h == id then changeSlot i bytes (.live owner .free) s.next else none
    | .shared ids =>
      if ids.contains h then
        let rest := ids.filter (· != h)
        changeSlot i bytes (.live owner (if rest.isEmpty then .free else .shared rest)) s.next
      else none
  | .read i h offset width =>
    let (bytes, owner, mode) ← getLive i
    if canRead owner h mode && inBounds bytes offset width then some s else none
  | .write i h offset width =>
    let (bytes, owner, mode) ← getLive i
    if canWrite owner h mode && inBounds bytes offset width then some s else none
  | .release i h =>
    let (bytes, owner, mode) ← getLive i
    if owner == h && mode == .free then
      changeSlot i bytes .dead s.next
    else none

def step (budget : Nat) (s : State) (cmd : Command) : Option State :=
  match rawStep s cmd with
  | none => none
  | some t => if liveBytes t.slots ≤ budget then some t else none

theorem step_budget (budget : Nat) (s t : State) (cmd : Command)
    (h : step budget s cmd = some t) : liveBytes t.slots ≤ budget := by
  unfold step at h
  cases hr : rawStep s cmd with
  | none => rw [hr] at h; contradiction
  | some u =>
    rw [hr] at h
    change (if liveBytes u.slots ≤ budget then some u else none) = some t at h
    split at h
    next hb => cases h; exact hb
    next => contradiction

/-- All accepted transitions, not just the final state, are budget checked. -/
def run (budget : Nat) (s : State) : List Command → Option State
  | [] => some s
  | cmd :: rest => do
    let t ← step budget s cmd
    run budget t rest

/-- Every reached state satisfies the bound if the initial state does. -/
def boundedTrace (budget : Nat) (s : State) : List Command → Prop
  | [] => liveBytes s.slots ≤ budget
  | cmd :: rest => liveBytes s.slots ≤ budget ∧
      ∃ t, step budget s cmd = some t ∧ boundedTrace budget t rest

theorem run_bounded (budget : Nat) (s t : State) (cmds : List Command)
    (hs : liveBytes s.slots ≤ budget) (h : run budget s cmds = some t) :
    boundedTrace budget s cmds := by
  induction cmds generalizing s with
  | nil => exact hs
  | cons cmd rest ih =>
    unfold run at h
    cases he : step budget s cmd with
    | none => rw [he] at h; contradiction
    | some u =>
      rw [he] at h
      exact ⟨hs, u, he, ih u (step_budget budget s u cmd he) h⟩

#print axioms ledger
#print axioms clean_live_zero
#print axioms clean_accounted
#print axioms step_budget
#print axioms run_bounded
end NiyamMemory
