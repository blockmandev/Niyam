-- M2 mathematical memory ownership and bounded-resource model (v0.2).
-- Nat accounting has no wraparound; every theorem is proved constructively.
namespace NiyamMemory

/-- Active borrowing permission state for a live owned resource slot.
Tracks whether the owner has exclusive control (`.free`), one or more active
shared read borrows (`.shared ids`), or a single exclusive mutable borrow
(`.exclusive id`). Used by `Phase`, `canRead`, `canWrite`, and `rawStep`.

Topic: memory ownership model -/
inductive BorrowMode where
  | free
  | shared (ids : List Nat)
  | exclusive (id : Nat)
  deriving DecidableEq

/-- Lifecycle phase of an allocated slot: either permanently released (`.dead`
tombstone) or live with a unique owning token and active `BorrowMode`.
Used by `Slot` and `rawStep`.

Topic: memory ownership model -/
inductive Phase where
  | dead
  | live (owner : Nat) (mode : BorrowMode)
  deriving DecidableEq

/-- Resource slot recording its positive payload size in bytes and current
lifecycle `Phase`. Tombstones retain their original `bytes` for conservation
accounting (`allocatedBytes = releasedBytes + liveBytes`).

Topic: memory ownership model -/
structure Slot where
  bytes : Nat
  phase : Phase
  deriving DecidableEq

/-- Abstract heap and linear ownership-token ledger.
`slots` maps allocation identities (slot indices) to `Slot` entries, and `next`
is the strictly monotonic fresh-token counter preventing token reuse or forgery.

Topic: memory ownership model -/
structure State where
  slots : List Slot
  next : Nat
  deriving DecidableEq

/-- Primitive ownership, borrowing, bounds-checked access, and release commands
lowered from `.nymem` traces and scoped cleanup plans.

Topic: memory ownership model -/
inductive Command where
  | alloc (bytes : Nat)
  | move (slot handle : Nat)
  | borrowShared (slot handle : Nat)
  | borrowMut (slot handle : Nat)
  | endBorrow (slot handle : Nat)
  | read (slot handle offset width : Nat)
  | write (slot handle offset width : Nat)
  | release (slot handle : Nat)
  deriving DecidableEq

/-- Empty initial heap and fresh token counter (`next = 0`).

Topic: memory ownership model -/
def initial : State := ⟨[], 0⟩

/-- Sum of payload bytes across all currently live slots in `slots`.

Topic: memory ownership model -/
def liveBytes : List Slot → Nat
  | [] => 0
  | ⟨n, .live _ _⟩ :: xs => n + liveBytes xs
  | ⟨_, .dead⟩ :: xs => liveBytes xs

/-- Sum of payload bytes across all released (`.dead`) tombstone slots.

Topic: memory ownership model -/
def releasedBytes : List Slot → Nat
  | [] => 0
  | ⟨n, .dead⟩ :: xs => n + releasedBytes xs
  | ⟨_, .live _ _⟩ :: xs => releasedBytes xs

/-- Total payload bytes across all slots ever acquired in the ledger.

Topic: memory ownership model -/
def allocatedBytes : List Slot → Nat
  | [] => 0
  | s :: xs => s.bytes + allocatedBytes xs

/-- True iff every slot in `slots` has been released (`.dead`), meaning no
local live resource obligations remain.

Topic: memory ownership model -/
def clean : List Slot → Bool
  | [] => true
  | ⟨_, .dead⟩ :: xs => clean xs
  | ⟨_, .live _ _⟩ :: _ => false

/-- Conservation law of payload byte accounting: total allocated bytes always
equal released tombstone bytes plus currently live bytes.

Topic: memory ownership model -/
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

/-- A clean slot list (no live slots) holds exactly zero live payload bytes.

Topic: memory ownership model -/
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

/-- A clean slot list accounts for all allocated payload bytes as released.

Topic: memory ownership model -/
theorem clean_accounted (slots : List Slot) (h : clean slots = true) :
    allocatedBytes slots = releasedBytes slots := by
  rw [ledger, clean_live_zero slots h, Nat.add_zero]

/-- Read-permission predicate for `handle` against a live slot owned by `owner`
in a given `BorrowMode`. Owner and active shared handles may read during shared
borrows; only the exclusive handle may read during an exclusive borrow.

Topic: memory ownership model -/
def canRead (owner handle : Nat) : BorrowMode → Bool
  | .free => owner == handle
  | .shared ids => owner == handle || ids.contains handle
  | .exclusive id => id == handle

/-- Write-permission predicate for `handle` against a live slot owned by `owner`
in a given `BorrowMode`. Writes require unborrowed ownership or the sole active
exclusive borrow token; shared mode never permits writes.

Topic: memory ownership model -/
def canWrite (owner handle : Nat) : BorrowMode → Bool
  | .free => owner == handle
  | .shared _ => false
  | .exclusive id => id == handle

/-- Mathematical bounds check for a memory access `[offset, offset + width)` in
a slot of size `bytes`, using unbounded `Nat` arithmetic so overflow cannot wrap.

Topic: memory ownership model -/
def inBounds (bytes offset width : Nat) : Bool :=
  decide (0 < width ∧ offset + width ≤ bytes)

/-- Soundness of `inBounds`: acceptance guarantees positive width and exact
non-wrapping upper bound `offset + width ≤ bytes`.

Topic: memory ownership model -/
theorem bounds_sound (bytes offset width : Nat) (h : inBounds bytes offset width = true) :
    0 < width ∧ offset + width ≤ bytes := of_decide_eq_true h

/-- Shared borrows never authorize mutation for either the owner or any borrower.

Topic: memory ownership model -/
theorem shared_never_writable (owner handle : Nat) (ids : List Nat) :
    canWrite owner handle (.shared ids) = false := rfl

#print axioms bounds_sound
#print axioms shared_never_writable

/-- Single-step unbudgeted transition semantics for `Command`.
Tombstones never disappear and `next` strictly advances on each fresh owner or
borrow token so stale handles cannot be revived. Invalid transitions yield `none`.

Topic: memory ownership model -/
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

/-- Budget-checked single-step transition: accepts `rawStep` only when the
resulting live payload bytes remain within `budget`.

Topic: memory ownership model -/
def step (budget : Nat) (s : State) (cmd : Command) : Option State :=
  match rawStep s cmd with
  | none => none
  | some t => if liveBytes t.slots ≤ budget then some t else none

/-- Every accepted `step` yields a post-state whose live bytes respect `budget`.

Topic: memory ownership model -/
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

/-- Multi-step budget-checked trace execution. All accepted transitions, not
just the final state, are budget checked.

Topic: memory ownership model -/
def run (budget : Nat) (s : State) : List Command → Option State
  | [] => some s
  | cmd :: rest => do
    let t ← step budget s cmd
    run budget t rest

/-- Inductive-by-recursion trace predicate stating that every intermediate state
along `cmds` from `s` satisfies `liveBytes ≤ budget`.

Topic: memory ownership model -/
def boundedTrace (budget : Nat) (s : State) : List Command → Prop
  | [] => liveBytes s.slots ≤ budget
  | cmd :: rest => liveBytes s.slots ≤ budget ∧
      ∃ t, step budget s cmd = some t ∧ boundedTrace budget t rest

/-- Accepted execution of `cmds` from a bounded initial state establishes
`boundedTrace` across every transition prefix.

Topic: memory ownership model -/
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

/-! ## Constructive list, boolean, and byte-accounting helpers -/

/-- Updating a slot in place with `List.set` preserves list length.

Topic: memory ownership model -/
theorem length_set {α : Type} (xs : List α) (k : Nat) (v : α) :
    (xs.set k v).length = xs.length := by
  induction xs generalizing k with
  | nil => rfl
  | cons x tail ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      change (tail.set k' v).length + 1 = tail.length + 1
      rw [ih k']

/-- Looking up index `k` after `xs.set k v` returns `some v` when `k < xs.length`.

Topic: memory ownership model -/
theorem getElem?_set_eq {α : Type} (xs : List α) (k : Nat) (v : α) (hk : k < xs.length) :
    (xs.set k v)[k]? = some v := by
  induction xs generalizing k with
  | nil => cases hk
  | cons x tail ih =>
    cases k with
    | zero => rfl
    | succ k' => exact ih k' (Nat.lt_of_succ_lt_succ hk)

/-- Looking up an index `i ≠ k` after `xs.set k v` returns the original element.

Topic: memory ownership model -/
theorem getElem?_set_ne {α : Type} (xs : List α) (k i : Nat) (v : α) (hne : i ≠ k) :
    (xs.set k v)[i]? = xs[i]? := by
  induction xs generalizing k i with
  | nil => rfl
  | cons x tail ih =>
    cases k with
    | zero =>
      cases i with
      | zero => exact False.elim (hne rfl)
      | succ i' => rfl
    | succ k' =>
      cases i with
      | zero => rfl
      | succ i' =>
        exact ih k' i' (fun heq => hne (congrArg Nat.succ heq))

/-- Any index `i < xs.length` preserves its lookup when appending `ys` on the right.

Topic: memory ownership model -/
theorem getElem?_append_left {α : Type} (xs ys : List α) (i : Nat) (hi : i < xs.length) :
    (xs ++ ys)[i]? = xs[i]? := by
  induction xs generalizing i with
  | nil => cases hi
  | cons x tail ih =>
    cases i with
    | zero => rfl
    | succ i' => exact ih i' (Nat.lt_of_succ_lt_succ hi)

/-- Appending a single element `[v]` places `v` at index `xs.length`.

Topic: memory ownership model -/
theorem getElem?_append_right_singleton {α : Type} (xs : List α) (v : α) :
    (xs ++ [v])[xs.length]? = some v := by
  induction xs with
  | nil => rfl
  | cons x tail ih => exact ih

/-- Any index `i ≥ xs.length` yields `none` under `getElem?`.

Topic: memory ownership model -/
theorem getElem?_none_of_ge {α : Type} (xs : List α) (i : Nat) (h : xs.length ≤ i) :
    xs[i]? = none := by
  induction xs generalizing i with
  | nil => rfl
  | cons x tail ih =>
    cases i with
    | zero => cases h
    | succ i' => exact ih i' (Nat.le_of_succ_le_succ h)

/-- A successful `getElem?` lookup witnesses that the index is strictly in range.

Topic: memory ownership model -/
theorem lt_length_of_getElem?_some {α : Type} (xs : List α) (i : Nat) (v : α)
    (h : xs[i]? = some v) : i < xs.length := by
  induction xs generalizing i with
  | nil => cases h
  | cons x tail ih =>
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ i' => exact Nat.succ_lt_succ (ih i' h)

/-- Constructive proof that `(a == b) = true` implies `a = b` on `Nat`.

Topic: memory ownership model -/
theorem nat_eq_of_beq {a b : Nat} (h : (a == b) = true) : a = b :=
  of_decide_eq_true h

/-- Constructive reflexivity of `==` on `Nat`.

Topic: memory ownership model -/
theorem nat_beq_self (a : Nat) : (a == a) = true :=
  decide_eq_true rfl

/-- Constructive length law for list append.

Topic: memory ownership model -/
theorem length_append_eq {α : Type} (xs ys : List α) :
    (xs ++ ys).length = xs.length + ys.length := by
  induction xs with
  | nil =>
    change ys.length = 0 + ys.length
    rw [Nat.zero_add]
  | cons x tail ih =>
    change (tail ++ ys).length + 1 = (tail.length + 1) + ys.length
    rw [ih, Nat.add_right_comm]

/-- Constructive distributivity of `List.map` over `++`.

Topic: memory ownership model -/
theorem map_append_eq {α β : Type} (f : α → β) (xs ys : List α) :
    (xs ++ ys).map f = xs.map f ++ ys.map f := by
  induction xs with
  | nil => rfl
  | cons x tail ih =>
    change f x :: (tail ++ ys).map f = f x :: (tail.map f ++ ys.map f)
    rw [ih]

/-- Constructive proof that `(m == .free) = true` implies `m = .free`.

Topic: memory ownership model -/
theorem borrowMode_eq_free_of_beq {m : BorrowMode} (h : (m == .free) = true) : m = .free := by
  cases m with
  | free => rfl
  | shared _ => contradiction
  | exclusive _ => contradiction

/-- Helper connecting `List.contains` on `Nat` to propositional membership `∈`.

Topic: memory ownership model -/
theorem mem_of_contains_eq_true (xs : List Nat) (h : Nat) (hc : xs.contains h = true) :
    h ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons x tail ih =>
    change ((h == x) || tail.contains h) = true at hc
    cases heq : (h == x) with
    | true =>
      have hEq : h = x := nat_eq_of_beq heq
      rw [hEq]
      exact List.Mem.head tail
    | false =>
      rw [heq] at hc
      exact List.Mem.tail x (ih hc)

/-- Helper connecting propositional membership `∈` on `Nat` to `List.contains`.

Topic: memory ownership model -/
theorem contains_eq_true_of_mem (xs : List Nat) (h : Nat) (hm : h ∈ xs) :
    xs.contains h = true := by
  induction hm with
  | head tail =>
    change ((h == h) || tail.contains h) = true
    rw [nat_beq_self]
    rfl
  | @tail x tail _ ih =>
    change ((h == x) || tail.contains h) = true
    rw [ih]
    cases (h == x) <;> rfl

/-- Membership in `xs.filter p` entails both membership in `xs` and `p x = true`.

Topic: memory ownership model -/
theorem mem_of_mem_filter {α : Type} (xs : List α) (p : α → Bool) (x : α)
    (hm : x ∈ xs.filter p) : x ∈ xs ∧ p x = true := by
  induction xs with
  | nil => cases hm
  | cons y tail ih =>
    unfold List.filter at hm
    cases hp : p y with
    | true =>
      rw [hp] at hm
      cases hm with
      | head => exact ⟨List.Mem.head tail, hp⟩
      | tail _ htail =>
        have ⟨hm', hp'⟩ := ih htail
        exact ⟨List.Mem.tail y hm', hp'⟩
    | false =>
      rw [hp] at hm
      have ⟨hm', hp'⟩ := ih hm
      exact ⟨List.Mem.tail y hm', hp'⟩

/-- Filtering `xs` by `(· != h)` removes every occurrence of `h`.

Topic: memory ownership model -/
theorem not_mem_filter_neq (xs : List Nat) (h : Nat) :
    h ∉ xs.filter (· != h) := by
  intro hm
  have ⟨_, hp⟩ := mem_of_mem_filter xs (· != h) h hm
  have : (h != h) = false := by
    change (!(h == h)) = false
    rw [nat_beq_self]
    rfl
  rw [this] at hp
  contradiction

/-- A list with `isEmpty = false` is non-empty.

Topic: memory ownership model -/
theorem isEmpty_eq_false_ne_nil {α : Type} (xs : List α) (h : xs.isEmpty = false) :
    xs ≠ [] := by
  cases xs with
  | nil => contradiction
  | cons _ _ => intro heq; cases heq

/-- Inductive no-duplicate predicate over token lists so uniqueness invariants
stay purely constructive.

Topic: memory ownership model -/
inductive NoDup : List Nat → Prop where
  | nil : NoDup []
  | cons {x : Nat} {xs : List Nat} : x ∉ xs → NoDup xs → NoDup (x :: xs)

/-- Filtering preserves `NoDup`.

Topic: memory ownership model -/
theorem noDup_filter (xs : List Nat) (p : Nat → Bool) (h : NoDup xs) :
    NoDup (xs.filter p) := by
  induction h with
  | nil => exact NoDup.nil
  | @cons x tail hnot hnd ih =>
    unfold List.filter
    cases hp : p x with
    | true =>
      refine NoDup.cons ?_ ih
      intro hm
      exact hnot (mem_of_mem_filter tail p x hm).1
    | false => exact ih

/-- `liveBytes` distributes additively over list concatenation.

Topic: memory ownership model -/
theorem liveBytes_append (xs ys : List Slot) :
    liveBytes (xs ++ ys) = liveBytes xs + liveBytes ys := by
  induction xs with
  | nil =>
    change liveBytes ys = 0 + liveBytes ys
    rw [Nat.zero_add]
  | cons s tail ih =>
    cases s with
    | mk b p =>
      cases p with
      | dead => exact ih
      | live o m =>
        change b + liveBytes (tail ++ ys) = (b + liveBytes tail) + liveBytes ys
        rw [ih, Nat.add_assoc]

/-- `releasedBytes` distributes additively over list concatenation.

Topic: memory ownership model -/
theorem releasedBytes_append (xs ys : List Slot) :
    releasedBytes (xs ++ ys) = releasedBytes xs + releasedBytes ys := by
  induction xs with
  | nil =>
    change releasedBytes ys = 0 + releasedBytes ys
    rw [Nat.zero_add]
  | cons s tail ih =>
    cases s with
    | mk b p =>
      cases p with
      | dead =>
        change b + releasedBytes (tail ++ ys) = (b + releasedBytes tail) + releasedBytes ys
        rw [ih, Nat.add_assoc]
      | live o m => exact ih

/-- `allocatedBytes` distributes additively over list concatenation.

Topic: memory ownership model -/
theorem allocatedBytes_append (xs ys : List Slot) :
    allocatedBytes (xs ++ ys) = allocatedBytes xs + allocatedBytes ys := by
  induction xs with
  | nil =>
    change allocatedBytes ys = 0 + allocatedBytes ys
    rw [Nat.zero_add]
  | cons s tail ih =>
    change s.bytes + allocatedBytes (tail ++ ys) = (s.bytes + allocatedBytes tail) + allocatedBytes ys
    rw [ih, Nat.add_assoc]

/-- Updating a live slot to another live phase of identical byte size preserves `liveBytes`.

Topic: memory ownership model -/
theorem liveBytes_set_live_to_live (xs : List Slot) (k b o1 o2 : Nat) (m1 m2 : BorrowMode)
    (h : xs[k]? = some ⟨b, .live o1 m1⟩) :
    liveBytes (xs.set k ⟨b, .live o2 m2⟩) = liveBytes xs := by
  induction xs generalizing k with
  | nil => cases h
  | cons s tail ih =>
    cases k with
    | zero =>
      cases h
      rfl
    | succ k' =>
      cases s with
      | mk sb sp =>
        cases sp with
        | dead => exact ih k' h
        | live so sm =>
          change sb + liveBytes (tail.set k' ⟨b, .live o2 m2⟩) = sb + liveBytes tail
          rw [ih k' h]

/-- Updating a live slot to another live phase of identical byte size preserves `releasedBytes`.

Topic: memory ownership model -/
theorem releasedBytes_set_live_to_live (xs : List Slot) (k b o1 o2 : Nat) (m1 m2 : BorrowMode)
    (h : xs[k]? = some ⟨b, .live o1 m1⟩) :
    releasedBytes (xs.set k ⟨b, .live o2 m2⟩) = releasedBytes xs := by
  induction xs generalizing k with
  | nil => cases h
  | cons s tail ih =>
    cases k with
    | zero =>
      cases h
      rfl
    | succ k' =>
      cases s with
      | mk sb sp =>
        cases sp with
        | dead =>
          change sb + releasedBytes (tail.set k' ⟨b, .live o2 m2⟩) = sb + releasedBytes tail
          rw [ih k' h]
        | live so sm => exact ih k' h

/-- Updating a slot phase without altering its byte size preserves `allocatedBytes`.

Topic: memory ownership model -/
theorem allocatedBytes_set_same_bytes (xs : List Slot) (k b : Nat) (p1 p2 : Phase)
    (h : xs[k]? = some ⟨b, p1⟩) :
    allocatedBytes (xs.set k ⟨b, p2⟩) = allocatedBytes xs := by
  induction xs generalizing k with
  | nil => cases h
  | cons s tail ih =>
    cases k with
    | zero =>
      cases h
      rfl
    | succ k' =>
      change s.bytes + allocatedBytes (tail.set k' ⟨b, p2⟩) = s.bytes + allocatedBytes tail
      rw [ih k' h]

/-- Releasing a live slot of `b` bytes subtracts `b` from `liveBytes`.

Topic: memory ownership model -/
theorem liveBytes_set_live_to_dead (xs : List Slot) (k b o : Nat) (m : BorrowMode)
    (h : xs[k]? = some ⟨b, .live o m⟩) :
    liveBytes (xs.set k ⟨b, .dead⟩) + b = liveBytes xs := by
  induction xs generalizing k with
  | nil => cases h
  | cons s tail ih =>
    cases k with
    | zero =>
      cases h
      change liveBytes tail + b = b + liveBytes tail
      exact Nat.add_comm _ _
    | succ k' =>
      cases s with
      | mk sb sp =>
        cases sp with
        | dead => exact ih k' h
        | live so sm =>
          change (sb + liveBytes (tail.set k' ⟨b, .dead⟩)) + b = sb + liveBytes tail
          rw [Nat.add_assoc, ih k' h]

/-- Releasing a live slot of `b` bytes adds `b` to `releasedBytes`.

Topic: memory ownership model -/
theorem releasedBytes_set_live_to_dead (xs : List Slot) (k b o : Nat) (m : BorrowMode)
    (h : xs[k]? = some ⟨b, .live o m⟩) :
    releasedBytes (xs.set k ⟨b, .dead⟩) = releasedBytes xs + b := by
  induction xs generalizing k with
  | nil => cases h
  | cons s tail ih =>
    cases k with
    | zero =>
      cases h
      change b + releasedBytes tail = releasedBytes tail + b
      exact Nat.add_comm _ _
    | succ k' =>
      cases s with
      | mk sb sp =>
        cases sp with
        | dead =>
          change sb + releasedBytes (tail.set k' ⟨b, .dead⟩) = (sb + releasedBytes tail) + b
          rw [ih k' h, Nat.add_assoc]
        | live so sm => exact ih k' h

/-- If no index in `xs` holds a live slot, then `clean xs = true`.

Topic: memory ownership model -/
theorem clean_of_all_dead (xs : List Slot)
    (h : ∀ (i b o : Nat) (m : BorrowMode), xs[i]? ≠ some (Slot.mk b (.live o m))) :
    clean xs = true := by
  induction xs with
  | nil => rfl
  | cons s tail ih =>
    cases s with
    | mk b p =>
      cases p with
      | dead =>
        exact ih (fun i b' o' m' hi => h (i + 1) b' o' m' hi)
      | live o m =>
        exact False.elim (h 0 b o m rfl)

/-- Any live slot makes `clean xs = false`, witnessing an omitted cleanup / leak.

Topic: memory ownership model -/
theorem live_slot_not_clean (xs : List Slot) (i b o : Nat) (m : BorrowMode)
    (h : xs[i]? = some ⟨b, .live o m⟩) : clean xs = false := by
  induction xs generalizing i with
  | nil => cases h
  | cons s tail ih =>
    cases s with
    | mk sb sp =>
      cases sp with
      | dead =>
        cases i with
        | zero => cases h
        | succ i' => exact ih i' h
      | live so sm => rfl

/-- Any live slot with positive size contributes strictly positive `liveBytes`.

Topic: memory ownership model -/
theorem live_slot_positive_liveBytes (xs : List Slot) (i b o : Nat) (m : BorrowMode)
    (hb : 0 < b) (h : xs[i]? = some ⟨b, .live o m⟩) : 0 < liveBytes xs := by
  induction xs generalizing i with
  | nil => cases h
  | cons s tail ih =>
    cases s with
    | mk sb sp =>
      cases sp with
      | dead =>
        cases i with
        | zero => cases h
        | succ i' => exact ih i' h
      | live so sm =>
        cases i with
        | zero =>
          cases h
          change 0 < b + liveBytes tail
          exact Nat.lt_of_lt_of_le hb (Nat.le_add_right b (liveBytes tail))
        | succ i' =>
          change 0 < sb + liveBytes tail
          exact Nat.lt_of_lt_of_le (ih i' h) (Nat.le_add_left (liveBytes tail) sb)

/-! ## Inversion lemmas for `rawStep` -/

/-- Exact characterization of a successful `.alloc` step.

Topic: memory ownership model -/
theorem rawStep_alloc_some (s t : State) (bytes : Nat)
    (hs : rawStep s (.alloc bytes) = some t) :
    0 < bytes ∧ t = ⟨s.slots ++ [⟨bytes, .live s.next .free⟩], s.next + 1⟩ := by
  unfold rawStep at hs
  dsimp at hs
  split at hs
  next hpos =>
    cases hs
    exact ⟨hpos, rfl⟩
  next => cases hs

/-- Exact characterization of a successful `.move` step.

Topic: memory ownership model -/
theorem rawStep_move_some (s t : State) (i h : Nat)
    (hs : rawStep s (.move i h) = some t) :
    ∃ bytes,
      s.slots[i]? = some ⟨bytes, .live h .free⟩ ∧
      t = { slots := s.slots.set i ⟨bytes, .live s.next .free⟩, next := s.next + 1 } := by
  unfold rawStep at hs
  dsimp at hs
  cases hslot : s.slots[i]? with
  | none => rw [hslot] at hs; cases hs
  | some slot =>
    rw [hslot] at hs
    cases slot with
    | mk bytes phase =>
      cases phase with
      | dead => cases hs
      | live owner mode =>
        dsimp at hs
        cases ho : (owner == h) with
        | false => rw [ho] at hs; cases hs
        | true =>
          cases hm : (mode == .free) with
          | false => rw [ho, hm] at hs; cases hs
          | true =>
            rw [ho, hm] at hs
            cases hs
            have hEqO : owner = h := nat_eq_of_beq ho
            have hEqM : mode = .free := borrowMode_eq_free_of_beq hm
            rw [hEqO, hEqM]
            exact ⟨bytes, rfl, rfl⟩

/-- Exact characterization of a successful `.borrowShared` step.

Topic: memory ownership model -/
theorem rawStep_borrowShared_some (s t : State) (i h : Nat)
    (hs : rawStep s (.borrowShared i h) = some t) :
    ∃ bytes,
      (s.slots[i]? = some ⟨bytes, .live h .free⟩ ∧
        t = { slots := s.slots.set i ⟨bytes, .live h (.shared [s.next])⟩, next := s.next + 1 }) ∨
      (∃ ids, s.slots[i]? = some ⟨bytes, .live h (.shared ids)⟩ ∧
        t = { slots := s.slots.set i ⟨bytes, .live h (.shared (s.next :: ids))⟩, next := s.next + 1 }) := by
  unfold rawStep at hs
  dsimp at hs
  cases hslot : s.slots[i]? with
  | none => rw [hslot] at hs; cases hs
  | some slot =>
    rw [hslot] at hs
    cases slot with
    | mk bytes phase =>
      cases phase with
      | dead => cases hs
      | live owner mode =>
        dsimp at hs
        cases hne : (owner != h) with
        | true => rw [hne] at hs; cases hs
        | false =>
          rw [hne] at hs
          have hEqO : owner = h := by
            cases ho : (owner == h) with
            | true => exact nat_eq_of_beq ho
            | false =>
              change (!(owner == h)) = false at hne
              rw [ho] at hne
              contradiction
          cases mode with
          | exclusive _ => cases hs
          | free =>
            cases hs
            rw [hEqO]
            exact ⟨bytes, Or.inl ⟨rfl, rfl⟩⟩
          | shared ids =>
            cases hs
            rw [hEqO]
            exact ⟨bytes, Or.inr ⟨ids, rfl, rfl⟩⟩

/-- Exact characterization of a successful `.borrowMut` step.

Topic: memory ownership model -/
theorem rawStep_borrowMut_some (s t : State) (i h : Nat)
    (hs : rawStep s (.borrowMut i h) = some t) :
    ∃ bytes,
      s.slots[i]? = some ⟨bytes, .live h .free⟩ ∧
      t = { slots := s.slots.set i ⟨bytes, .live h (.exclusive s.next)⟩, next := s.next + 1 } := by
  unfold rawStep at hs
  dsimp at hs
  cases hslot : s.slots[i]? with
  | none => rw [hslot] at hs; cases hs
  | some slot =>
    rw [hslot] at hs
    cases slot with
    | mk bytes phase =>
      cases phase with
      | dead => cases hs
      | live owner mode =>
        dsimp at hs
        cases ho : (owner == h) with
        | false => rw [ho] at hs; cases hs
        | true =>
          cases hm : (mode == .free) with
          | false => rw [ho, hm] at hs; cases hs
          | true =>
            rw [ho, hm] at hs
            cases hs
            have hEqO : owner = h := nat_eq_of_beq ho
            have hEqM : mode = .free := borrowMode_eq_free_of_beq hm
            rw [hEqO, hEqM]
            exact ⟨bytes, rfl, rfl⟩

/-- Exact characterization of a successful `.endBorrow` step.

Topic: memory ownership model -/
theorem rawStep_endBorrow_some (s t : State) (i h : Nat)
    (hs : rawStep s (.endBorrow i h) = some t) :
    ∃ bytes owner,
      (s.slots[i]? = some ⟨bytes, .live owner (.exclusive h)⟩ ∧
        t = { slots := s.slots.set i ⟨bytes, .live owner .free⟩, next := s.next }) ∨
      (∃ ids, s.slots[i]? = some ⟨bytes, .live owner (.shared ids)⟩ ∧
        h ∈ ids ∧
        t = { slots := s.slots.set i ⟨bytes, .live owner (if (ids.filter (· != h)).isEmpty then .free else .shared (ids.filter (· != h)))⟩,
              next := s.next }) := by
  unfold rawStep at hs
  dsimp at hs
  cases hslot : s.slots[i]? with
  | none => rw [hslot] at hs; cases hs
  | some slot =>
    rw [hslot] at hs
    cases slot with
    | mk bytes phase =>
      cases phase with
      | dead => cases hs
      | live owner mode =>
        dsimp at hs
        cases mode with
        | free => cases hs
        | exclusive id =>
          dsimp at hs
          cases heq : (h == id) with
          | false => rw [heq] at hs; cases hs
          | true =>
            rw [heq] at hs
            cases hs
            have hid : h = id := nat_eq_of_beq heq
            rw [← hid]
            exact ⟨bytes, owner, Or.inl ⟨rfl, rfl⟩⟩
        | shared ids =>
          dsimp at hs
          cases hc : ids.contains h with
          | false => rw [hc] at hs; cases hs
          | true =>
            rw [hc] at hs
            cases hs
            exact ⟨bytes, owner, Or.inr ⟨ids, rfl, mem_of_contains_eq_true ids h hc, rfl⟩⟩

/-- Exact characterization of a successful `.read` step.

Topic: memory ownership model -/
theorem rawStep_read_some (s t : State) (i h offset width : Nat)
    (hs : rawStep s (.read i h offset width) = some t) :
    ∃ bytes owner mode,
      s.slots[i]? = some ⟨bytes, .live owner mode⟩ ∧
      canRead owner h mode = true ∧
      inBounds bytes offset width = true ∧
      t = s := by
  unfold rawStep at hs
  dsimp at hs
  cases hslot : s.slots[i]? with
  | none => rw [hslot] at hs; cases hs
  | some slot =>
    rw [hslot] at hs
    cases slot with
    | mk bytes phase =>
      cases phase with
      | dead => cases hs
      | live owner mode =>
        dsimp at hs
        cases hr : canRead owner h mode with
        | false => rw [hr] at hs; cases hs
        | true =>
          cases hb : inBounds bytes offset width with
          | false => rw [hr, hb] at hs; cases hs
          | true =>
            rw [hr, hb] at hs
            cases hs
            exact ⟨bytes, owner, mode, rfl, hr, hb, rfl⟩

/-- Exact characterization of a successful `.write` step.

Topic: memory ownership model -/
theorem rawStep_write_some (s t : State) (i h offset width : Nat)
    (hs : rawStep s (.write i h offset width) = some t) :
    ∃ bytes owner mode,
      s.slots[i]? = some ⟨bytes, .live owner mode⟩ ∧
      canWrite owner h mode = true ∧
      inBounds bytes offset width = true ∧
      t = s := by
  unfold rawStep at hs
  dsimp at hs
  cases hslot : s.slots[i]? with
  | none => rw [hslot] at hs; cases hs
  | some slot =>
    rw [hslot] at hs
    cases slot with
    | mk bytes phase =>
      cases phase with
      | dead => cases hs
      | live owner mode =>
        dsimp at hs
        cases hw : canWrite owner h mode with
        | false => rw [hw] at hs; cases hs
        | true =>
          cases hb : inBounds bytes offset width with
          | false => rw [hw, hb] at hs; cases hs
          | true =>
            rw [hw, hb] at hs
            cases hs
            exact ⟨bytes, owner, mode, rfl, hw, hb, rfl⟩

/-- Exact characterization of a successful `.release` step.

Topic: memory ownership model -/
theorem rawStep_release_some (s t : State) (i h : Nat)
    (hs : rawStep s (.release i h) = some t) :
    ∃ bytes,
      s.slots[i]? = some ⟨bytes, .live h .free⟩ ∧
      t = { slots := s.slots.set i ⟨bytes, .dead⟩, next := s.next } := by
  unfold rawStep at hs
  dsimp at hs
  cases hslot : s.slots[i]? with
  | none => rw [hslot] at hs; cases hs
  | some slot =>
    rw [hslot] at hs
    cases slot with
    | mk bytes phase =>
      cases phase with
      | dead => cases hs
      | live owner mode =>
        dsimp at hs
        cases ho : (owner == h) with
        | false => rw [ho] at hs; cases hs
        | true =>
          cases hm : (mode == .free) with
          | false => rw [ho, hm] at hs; cases hs
          | true =>
            rw [ho, hm] at hs
            cases hs
            have hEqO : owner = h := nat_eq_of_beq ho
            have hEqM : mode = .free := borrowMode_eq_free_of_beq hm
            rw [hEqO, hEqM]
            exact ⟨bytes, rfl, rfl⟩

/-! ## Determinism, monotonicity, tombstone permanence, and `WellFormed` preservation -/

/-- `rawStep` is a deterministic transition function.

Topic: memory ownership model -/
theorem rawStep_deterministic (s t1 t2 : State) (cmd : Command)
    (h1 : rawStep s cmd = some t1) (h2 : rawStep s cmd = some t2) : t1 = t2 := by
  rw [h1] at h2
  cases h2
  rfl

/-- `step` is deterministic: identical inputs yield a unique successor state.

Topic: memory ownership model -/
theorem step_deterministic (budget : Nat) (s t1 t2 : State) (cmd : Command)
    (h1 : step budget s cmd = some t1) (h2 : step budget s cmd = some t2) : t1 = t2 := by
  rw [h1] at h2
  cases h2
  rfl

/-- `run` is deterministic across arbitrary command sequences.

Topic: memory ownership model -/
theorem run_deterministic (budget : Nat) (s t1 t2 : State) (cmds : List Command)
    (h1 : run budget s cmds = some t1) (h2 : run budget s cmds = some t2) : t1 = t2 := by
  rw [h1] at h2
  cases h2
  rfl

/-- Fresh-token counter `next` is monotonically non-decreasing across `rawStep`.

Topic: memory ownership model -/
theorem rawStep_next_le (s t : State) (cmd : Command)
    (hs : rawStep s cmd = some t) : s.next ≤ t.next := by
  cases cmd with
  | alloc bytes =>
    have ⟨_, ht⟩ := rawStep_alloc_some s t bytes hs
    rw [ht]; exact Nat.le_succ s.next
  | move i h =>
    have ⟨_, _, ht⟩ := rawStep_move_some s t i h hs
    rw [ht]; exact Nat.le_succ s.next
  | borrowShared i h =>
    have ⟨_, hcase⟩ := rawStep_borrowShared_some s t i h hs
    cases hcase with
    | inl h1 => rw [h1.2]; exact Nat.le_succ s.next
    | inr h2 =>
      rcases h2 with ⟨_, _, ht⟩
      rw [ht]; exact Nat.le_succ s.next
  | borrowMut i h =>
    have ⟨_, _, ht⟩ := rawStep_borrowMut_some s t i h hs
    rw [ht]; exact Nat.le_succ s.next
  | endBorrow i h =>
    have ⟨_, _, hcase⟩ := rawStep_endBorrow_some s t i h hs
    cases hcase with
    | inl h1 => rw [h1.2]; exact Nat.le_refl s.next
    | inr h2 =>
      rcases h2 with ⟨_, _, _, ht⟩
      rw [ht]; exact Nat.le_refl s.next
  | read i h off w =>
    have ⟨_, _, _, _, _, _, ht⟩ := rawStep_read_some s t i h off w hs
    rw [ht]; exact Nat.le_refl s.next
  | write i h off w =>
    have ⟨_, _, _, _, _, _, ht⟩ := rawStep_write_some s t i h off w hs
    rw [ht]; exact Nat.le_refl s.next
  | release i h =>
    have ⟨_, _, ht⟩ := rawStep_release_some s t i h hs
    rw [ht]; exact Nat.le_refl s.next

/-- Slot table length is monotonically non-decreasing (tombstones are never popped).

Topic: memory ownership model -/
theorem rawStep_slots_length_le (s t : State) (cmd : Command)
    (hs : rawStep s cmd = some t) : s.slots.length ≤ t.slots.length := by
  cases cmd with
  | alloc bytes =>
    have ⟨_, ht⟩ := rawStep_alloc_some s t bytes hs
    rw [ht, length_append_eq]
    exact Nat.le_add_right s.slots.length 1
  | move i h =>
    have ⟨_, _, ht⟩ := rawStep_move_some s t i h hs
    rw [ht, length_set]; exact Nat.le_refl _
  | borrowShared i h =>
    have ⟨_, hcase⟩ := rawStep_borrowShared_some s t i h hs
    cases hcase with
    | inl h1 => rw [h1.2, length_set]; exact Nat.le_refl _
    | inr h2 =>
      rcases h2 with ⟨_, _, ht⟩
      rw [ht, length_set]; exact Nat.le_refl _
  | borrowMut i h =>
    have ⟨_, _, ht⟩ := rawStep_borrowMut_some s t i h hs
    rw [ht, length_set]; exact Nat.le_refl _
  | endBorrow i h =>
    have ⟨_, _, hcase⟩ := rawStep_endBorrow_some s t i h hs
    cases hcase with
    | inl h1 => rw [h1.2, length_set]; exact Nat.le_refl _
    | inr h2 =>
      rcases h2 with ⟨_, _, _, ht⟩
      rw [ht, length_set]; exact Nat.le_refl _
  | read i h off w =>
    have ⟨_, _, _, _, _, _, ht⟩ := rawStep_read_some s t i h off w hs
    rw [ht]; exact Nat.le_refl _
  | write i h off w =>
    have ⟨_, _, _, _, _, _, ht⟩ := rawStep_write_some s t i h off w hs
    rw [ht]; exact Nat.le_refl _
  | release i h =>
    have ⟨_, _, ht⟩ := rawStep_release_some s t i h hs
    rw [ht, length_set]; exact Nat.le_refl _

/-- Tombstone permanence across `rawStep`: once a slot is `.dead`, no subsequent
allocation or operation can revive it.

Topic: memory ownership model -/
theorem rawStep_dead_stays_dead (s t : State) (cmd : Command) (i b : Nat)
    (hs : rawStep s cmd = some t)
    (hdead : s.slots[i]? = some ⟨b, .dead⟩) :
    t.slots[i]? = some ⟨b, .dead⟩ := by
  have hi : i < s.slots.length := lt_length_of_getElem?_some s.slots i _ hdead
  cases cmd with
  | alloc bytes =>
    have ⟨_, ht⟩ := rawStep_alloc_some s t bytes hs
    rw [ht, getElem?_append_left s.slots _ i hi]
    exact hdead
  | move k h =>
    have ⟨_, hk, ht⟩ := rawStep_move_some s t k h hs
    have hne : i ≠ k := by
      intro heq; rw [← heq, hdead] at hk; cases hk
    rw [ht, getElem?_set_ne s.slots k i _ hne]
    exact hdead
  | borrowShared k h =>
    have ⟨_, hcase⟩ := rawStep_borrowShared_some s t k h hs
    cases hcase with
    | inl h1 =>
      have hne : i ≠ k := by intro heq; rw [← heq, hdead] at h1; cases h1.1
      rw [h1.2, getElem?_set_ne s.slots k i _ hne]; exact hdead
    | inr h2 =>
      rcases h2 with ⟨_, hk, ht⟩
      have hne : i ≠ k := by intro heq; rw [← heq, hdead] at hk; cases hk
      rw [ht, getElem?_set_ne s.slots k i _ hne]; exact hdead
  | borrowMut k h =>
    have ⟨_, hk, ht⟩ := rawStep_borrowMut_some s t k h hs
    have hne : i ≠ k := by intro heq; rw [← heq, hdead] at hk; cases hk
    rw [ht, getElem?_set_ne s.slots k i _ hne]; exact hdead
  | endBorrow k h =>
    have ⟨_, _, hcase⟩ := rawStep_endBorrow_some s t k h hs
    cases hcase with
    | inl h1 =>
      have hne : i ≠ k := by intro heq; rw [← heq, hdead] at h1; cases h1.1
      rw [h1.2, getElem?_set_ne s.slots k i _ hne]; exact hdead
    | inr h2 =>
      rcases h2 with ⟨_, hk, _, ht⟩
      have hne : i ≠ k := by intro heq; rw [← heq, hdead] at hk; cases hk
      rw [ht, getElem?_set_ne s.slots k i _ hne]; exact hdead
  | read k h off w =>
    have ⟨_, _, _, _, _, _, ht⟩ := rawStep_read_some s t k h off w hs
    rw [ht]; exact hdead
  | write k h off w =>
    have ⟨_, _, _, _, _, _, ht⟩ := rawStep_write_some s t k h off w hs
    rw [ht]; exact hdead
  | release k h =>
    have ⟨_, hk, ht⟩ := rawStep_release_some s t k h hs
    have hne : i ≠ k := by intro heq; rw [← heq, hdead] at hk; cases hk
    rw [ht, getElem?_set_ne s.slots k i _ hne]; exact hdead

/-- Unwrap `step` to extract the underlying `rawStep` transition.

Topic: memory ownership model -/
theorem rawStep_of_step (budget : Nat) (s t : State) (cmd : Command)
    (h : step budget s cmd = some t) : rawStep s cmd = some t := by
  unfold step at h
  cases hr : rawStep s cmd with
  | none => rw [hr] at h; cases h
  | some u =>
    rw [hr] at h
    dsimp at h
    split at h
    next => cases h; rfl
    next => cases h

/-- Tombstone permanence across arbitrary multi-step `run` traces.

Topic: memory ownership model -/
theorem run_dead_stays_dead (budget : Nat) (s t : State) (cmds : List Command) (i b : Nat)
    (hr : run budget s cmds = some t)
    (hdead : s.slots[i]? = some ⟨b, .dead⟩) :
    t.slots[i]? = some ⟨b, .dead⟩ := by
  induction cmds generalizing s with
  | nil => cases hr; exact hdead
  | cons cmd rest ih =>
    unfold run at hr
    cases hs : step budget s cmd with
    | none => rw [hs] at hr; cases hr
    | some u =>
      rw [hs] at hr
      have hraw := rawStep_of_step budget s u cmd hs
      exact ih u hr (rawStep_dead_stays_dead s u cmd i b hraw hdead)

/-- Return the list of active borrow token IDs held by a `BorrowMode`.

Topic: memory ownership model -/
def borrowTokens : BorrowMode → List Nat
  | .free => []
  | .shared ids => ids
  | .exclusive id => [id]

/-- Return all active token IDs (owner followed by active borrow tokens) in a slot.
Dead slots hold no active tokens.

Topic: memory ownership model -/
def slotTokens : Slot → List Nat
  | ⟨_, .dead⟩ => []
  | ⟨_, .live owner mode⟩ => owner :: borrowTokens mode

/-- Per-slot well-formedness invariant under fresh-token upper bound `next`.
Live slots have positive byte size, non-empty shared borrow lists, pairwise
distinct tokens (owner never collides with any borrow token), and every token
strictly below `next`.

Topic: memory ownership model -/
def SlotWellFormed (next : Nat) (slot : Slot) : Prop :=
  match slot.phase with
  | .dead => True
  | .live owner mode =>
      0 < slot.bytes ∧
      (match mode with | .shared [] => False | _ => True) ∧
      NoDup (owner :: borrowTokens mode) ∧
      ∀ tok, tok ∈ owner :: borrowTokens mode → tok < next

/-- Raising the fresh-token upper bound preserves `SlotWellFormed`.

Topic: memory ownership model -/
theorem slotWellFormed_mono (n1 n2 : Nat) (slot : Slot)
    (hle : n1 ≤ n2) (hwf : SlotWellFormed n1 slot) :
    SlotWellFormed n2 slot := by
  cases slot with
  | mk bytes phase =>
    cases phase with
    | dead => trivial
    | live owner mode =>
      rcases hwf with ⟨hb, hne, hnd, hlt⟩
      exact ⟨hb, hne, hnd, fun tok ht => Nat.lt_of_lt_of_le (hlt tok ht) hle⟩

/-- Global ownership and borrow well-formedness invariant for `State`.
Every slot satisfies `SlotWellFormed s.next`, and distinct slots carry pairwise
disjoint live token sets (ensuring single unique ownership per live allocation
and preventing token aliasing or forgery across slots).

Topic: memory ownership model -/
def WellFormed (s : State) : Prop :=
  (∀ (i : Nat) (slot : Slot), s.slots[i]? = some slot → SlotWellFormed s.next slot) ∧
  (∀ (i j : Nat) (si sj : Slot) (tok : Nat),
    s.slots[i]? = some si →
    s.slots[j]? = some sj →
    tok ∈ slotTokens si →
    tok ∈ slotTokens sj →
    i = j)

/-- The empty `initial` state trivially satisfies `WellFormed`.

Topic: memory ownership model -/
theorem wellFormed_initial : WellFormed initial := by
  constructor
  · intro i slot h; cases h
  · intro i j si sj tok h; cases h

/-- Helper: every token in a live slot of a `WellFormed` state is `< s.next`.

Topic: memory ownership model -/
theorem wellFormed_token_lt (s : State) (hwf : WellFormed s) (i : Nat) (slot : Slot) (tok : Nat)
    (hs : s.slots[i]? = some slot) (ht : tok ∈ slotTokens slot) : tok < s.next := by
  have hsw := hwf.1 i slot hs
  cases slot with
  | mk bytes phase =>
    cases phase with
    | dead => cases ht
    | live owner mode =>
      exact hsw.2.2.2 tok ht

/-- Helper: updating slot `k` with a well-formed slot whose tokens are either
from the previous slot `k` or equal to `s.next` preserves `WellFormed` when
`next` advances to `next' ≥ s.next` (with `s.next < next'` if `s.next` is used).

Topic: memory ownership model -/
theorem wellFormed_set_slot (s : State) (hwf : WellFormed s)
    (k : Nat) (oldSlot newSlot : Slot) (next' : Nat)
    (hnext : s.next ≤ next')
    (hold : s.slots[k]? = some oldSlot)
    (hnewWf : SlotWellFormed next' newSlot)
    (htoks : ∀ tok, tok ∈ slotTokens newSlot → tok ∈ slotTokens oldSlot ∨ tok = s.next) :
    WellFormed { slots := s.slots.set k newSlot, next := next' } := by
  have hklt : k < s.slots.length := lt_length_of_getElem?_some s.slots k oldSlot hold
  constructor
  · intro i slot hi
    cases decEq i k with
    | isTrue heq =>
      rw [heq, getElem?_set_eq s.slots k newSlot hklt] at hi
      cases hi
      exact hnewWf
    | isFalse hne =>
      rw [getElem?_set_ne s.slots k i newSlot hne] at hi
      exact slotWellFormed_mono s.next next' slot hnext (hwf.1 i slot hi)
  · intro i j si sj tok hi hj hti htj
    cases decEq i k with
    | isTrue hik =>
      rw [hik, getElem?_set_eq s.slots k newSlot hklt] at hi
      cases hi
      cases decEq j k with
      | isTrue hjk => rw [hik, hjk]
      | isFalse hjk =>
        rw [getElem?_set_ne s.slots k j newSlot hjk] at hj
        cases htoks tok hti with
        | inl holdTok =>
          exact False.elim (hjk (hwf.2 k j oldSlot sj tok hold hj holdTok htj).symm)
        | inr hEqNext =>
          have hlt := wellFormed_token_lt s hwf j sj tok hj htj
          rw [hEqNext] at hlt
          exact False.elim (Nat.lt_irrefl s.next hlt)
    | isFalse hik =>
      rw [getElem?_set_ne s.slots k i newSlot hik] at hi
      cases decEq j k with
      | isTrue hjk =>
        rw [hjk, getElem?_set_eq s.slots k newSlot hklt] at hj
        cases hj
        cases htoks tok htj with
        | inl holdTok =>
          exact False.elim (hik (hwf.2 i k si oldSlot tok hi hold hti holdTok))
        | inr hEqNext =>
          have hlt := wellFormed_token_lt s hwf i si tok hi hti
          rw [hEqNext] at hlt
          exact False.elim (Nat.lt_irrefl s.next hlt)
      | isFalse hjk =>
        rw [getElem?_set_ne s.slots k j newSlot hjk] at hj
        exact hwf.2 i j si sj tok hi hj hti htj

/-- Inductive preservation of `WellFormed` across every primitive `Command`
in `rawStep`.

Topic: memory ownership model -/
theorem rawStep_preserves_wellFormed (s t : State) (cmd : Command)
    (hwf : WellFormed s) (hs : rawStep s cmd = some t) : WellFormed t := by
  cases cmd with
  | alloc bytes =>
    have ⟨hpos, ht⟩ := rawStep_alloc_some s t bytes hs
    rw [ht]
    constructor
    · intro i slot hi
      cases Nat.lt_or_ge i s.slots.length with
      | inl hlt =>
        rw [getElem?_append_left s.slots _ i hlt] at hi
        exact slotWellFormed_mono s.next (s.next + 1) slot (Nat.le_succ _) (hwf.1 i slot hi)
      | inr hge =>
        cases Nat.eq_or_lt_of_le hge with
        | inl heq =>
          rw [← heq, getElem?_append_right_singleton] at hi
          cases hi
          refine ⟨hpos, trivial, NoDup.cons (fun hm => by cases hm) NoDup.nil, ?_⟩
          intro tok hm
          cases hm with
          | head => exact Nat.lt_succ_self s.next
          | tail _ htail => cases htail
        | inr hgt =>
          have hlen : (s.slots ++ [Slot.mk bytes (.live s.next .free)]).length ≤ i := by
            rw [length_append_eq]
            exact hgt
          rw [getElem?_none_of_ge _ i hlen] at hi
          cases hi
    · intro i j si sj tok hi hj hti htj
      cases Nat.lt_or_ge i s.slots.length with
      | inl hilt =>
        rw [getElem?_append_left s.slots _ i hilt] at hi
        cases Nat.lt_or_ge j s.slots.length with
        | inl hjlt =>
          rw [getElem?_append_left s.slots _ j hjlt] at hj
          exact hwf.2 i j si sj tok hi hj hti htj
        | inr hjge =>
          cases Nat.eq_or_lt_of_le hjge with
          | inl hjeq =>
            rw [← hjeq, getElem?_append_right_singleton] at hj
            cases hj
            cases htj with
            | head =>
              have hlt := wellFormed_token_lt s hwf i si s.next hi hti
              exact False.elim (Nat.lt_irrefl s.next hlt)
            | tail _ htail => cases htail
          | inr hjgt =>
            have hlen : (s.slots ++ [Slot.mk bytes (.live s.next .free)]).length ≤ j := by
              rw [length_append_eq]; exact hjgt
            rw [getElem?_none_of_ge _ j hlen] at hj; cases hj
      | inr hige =>
        cases Nat.eq_or_lt_of_le hige with
        | inl hieq =>
          rw [← hieq, getElem?_append_right_singleton] at hi
          cases hi
          cases Nat.lt_or_ge j s.slots.length with
          | inl hjlt =>
            rw [getElem?_append_left s.slots _ j hjlt] at hj
            cases hti with
            | head =>
              have hlt := wellFormed_token_lt s hwf j sj s.next hj htj
              exact False.elim (Nat.lt_irrefl s.next hlt)
            | tail _ htail => cases htail
          | inr hjge =>
            cases Nat.eq_or_lt_of_le hjge with
            | inl hjeq => rw [← hieq, ← hjeq]
            | inr hjgt =>
              have hlen : (s.slots ++ [Slot.mk bytes (.live s.next .free)]).length ≤ j := by
                rw [length_append_eq]; exact hjgt
              rw [getElem?_none_of_ge _ j hlen] at hj; cases hj
        | inr higt =>
          have hlen : (s.slots ++ [Slot.mk bytes (.live s.next .free)]).length ≤ i := by
            rw [length_append_eq]; exact higt
          rw [getElem?_none_of_ge _ i hlen] at hi; cases hi
  | move k h =>
    have ⟨bytes, hk, ht⟩ := rawStep_move_some s t k h hs
    have hsw := hwf.1 k _ hk
    rw [ht]
    refine wellFormed_set_slot s hwf k ⟨bytes, .live h .free⟩ ⟨bytes, .live s.next .free⟩ (s.next + 1)
      (Nat.le_succ _) hk ?_ ?_
    · refine ⟨hsw.1, trivial, NoDup.cons (fun hm => by cases hm) NoDup.nil, ?_⟩
      intro tok hm
      cases hm with
      | head => exact Nat.lt_succ_self s.next
      | tail _ htail => cases htail
    · intro tok hm
      cases hm with
      | head => exact Or.inr rfl
      | tail _ htail => cases htail
  | borrowShared k h =>
    have ⟨bytes, hcase⟩ := rawStep_borrowShared_some s t k h hs
    cases hcase with
    | inl h1 =>
      have hk := h1.1
      have hsw := hwf.1 k _ hk
      have hhlt : h < s.next := hsw.2.2.2 h (List.Mem.head [])
      rw [h1.2]
      refine wellFormed_set_slot s hwf k ⟨bytes, .live h .free⟩
        ⟨bytes, .live h (.shared [s.next])⟩ (s.next + 1) (Nat.le_succ _) hk ?_ ?_
      · refine ⟨hsw.1, trivial, ?_, ?_⟩
        · refine NoDup.cons ?_ (NoDup.cons (fun hm => by cases hm) NoDup.nil)
          intro hm
          cases hm with
          | head => exact Nat.lt_irrefl _ hhlt
          | tail _ htail => cases htail
        · intro tok hm
          cases hm with
          | head => exact Nat.lt_trans hhlt (Nat.lt_succ_self s.next)
          | tail _ hm2 =>
            cases hm2 with
            | head => exact Nat.lt_succ_self s.next
            | tail _ htail => cases htail
      · intro tok hm
        cases hm with
        | head => exact Or.inl (List.Mem.head [])
        | tail _ hm2 =>
          cases hm2 with
          | head => exact Or.inr rfl
          | tail _ htail => cases htail
    | inr h2 =>
      rcases h2 with ⟨ids, hk, ht⟩
      have hsw := hwf.1 k _ hk
      have hltOld := hsw.2.2.2
      have hndOld := hsw.2.2.1
      cases hndOld with
      | cons hnotIn hndIds =>
        have hhlt : h < s.next := hltOld h (List.Mem.head ids)
        rw [ht]
        refine wellFormed_set_slot s hwf k ⟨bytes, .live h (.shared ids)⟩
          ⟨bytes, .live h (.shared (s.next :: ids))⟩ (s.next + 1) (Nat.le_succ _) hk ?_ ?_
        · refine ⟨hsw.1, trivial, ?_, ?_⟩
          · refine NoDup.cons ?_ (NoDup.cons ?_ hndIds)
            · intro hm
              cases hm with
              | head => exact Nat.lt_irrefl _ hhlt
              | tail _ hm2 => exact hnotIn hm2
            · intro hm
              have hlt := hltOld s.next (List.Mem.tail h hm)
              exact Nat.lt_irrefl s.next hlt
          · intro tok hm
            cases hm with
            | head => exact Nat.lt_trans hhlt (Nat.lt_succ_self s.next)
            | tail _ hm2 =>
              cases hm2 with
              | head => exact Nat.lt_succ_self s.next
              | tail _ hm3 =>
                exact Nat.lt_trans (hltOld tok (List.Mem.tail h hm3)) (Nat.lt_succ_self s.next)
        · intro tok hm
          cases hm with
          | head => exact Or.inl (List.Mem.head ids)
          | tail _ hm2 =>
            cases hm2 with
            | head => exact Or.inr rfl
            | tail _ hm3 => exact Or.inl (List.Mem.tail h hm3)
  | borrowMut k h =>
    have ⟨bytes, hk, ht⟩ := rawStep_borrowMut_some s t k h hs
    have hsw := hwf.1 k _ hk
    have hhlt : h < s.next := hsw.2.2.2 h (List.Mem.head [])
    rw [ht]
    refine wellFormed_set_slot s hwf k ⟨bytes, .live h .free⟩
      ⟨bytes, .live h (.exclusive s.next)⟩ (s.next + 1) (Nat.le_succ _) hk ?_ ?_
    · refine ⟨hsw.1, trivial, ?_, ?_⟩
      · refine NoDup.cons ?_ (NoDup.cons (fun hm => by cases hm) NoDup.nil)
        intro hm
        cases hm with
        | head => exact Nat.lt_irrefl _ hhlt
        | tail _ htail => cases htail
      · intro tok hm
        cases hm with
        | head => exact Nat.lt_trans hhlt (Nat.lt_succ_self s.next)
        | tail _ hm2 =>
          cases hm2 with
          | head => exact Nat.lt_succ_self s.next
          | tail _ htail => cases htail
    · intro tok hm
      cases hm with
      | head => exact Or.inl (List.Mem.head [])
      | tail _ hm2 =>
        cases hm2 with
        | head => exact Or.inr rfl
        | tail _ htail => cases htail
  | endBorrow k h =>
    have ⟨bytes, owner, hcase⟩ := rawStep_endBorrow_some s t k h hs
    cases hcase with
    | inl h1 =>
      have hk := h1.1
      have hsw := hwf.1 k _ hk
      rw [h1.2]
      refine wellFormed_set_slot s hwf k ⟨bytes, .live owner (.exclusive h)⟩
        ⟨bytes, .live owner .free⟩ s.next (Nat.le_refl _) hk ?_ ?_
      · refine ⟨hsw.1, trivial, NoDup.cons (fun hm => by cases hm) NoDup.nil, ?_⟩
        intro tok hm
        cases hm with
        | head => exact hsw.2.2.2 owner (List.Mem.head [h])
        | tail _ htail => cases htail
      · intro tok hm
        cases hm with
        | head => exact Or.inl (List.Mem.head [h])
        | tail _ htail => cases htail
    | inr h2 =>
      rcases h2 with ⟨ids, hk, _, ht⟩
      have hsw := hwf.1 k _ hk
      have hndOld := hsw.2.2.1
      cases hndOld with
      | cons hnotIn hndIds =>
        rw [ht]
        cases hempty : (ids.filter (· != h)).isEmpty with
        | true =>
          dsimp
          refine wellFormed_set_slot s hwf k ⟨bytes, .live owner (.shared ids)⟩
            ⟨bytes, .live owner .free⟩ s.next (Nat.le_refl _) hk ?_ ?_
          · refine ⟨hsw.1, trivial, NoDup.cons (fun hm => by cases hm) NoDup.nil, ?_⟩
            intro tok hm
            cases hm with
            | head => exact hsw.2.2.2 owner (List.Mem.head ids)
            | tail _ htail => cases htail
          · intro tok hm
            cases hm with
            | head => exact Or.inl (List.Mem.head ids)
            | tail _ htail => cases htail
        | false =>
          dsimp
          have hneNil : ids.filter (· != h) ≠ [] := isEmpty_eq_false_ne_nil _ hempty
          refine wellFormed_set_slot s hwf k ⟨bytes, .live owner (.shared ids)⟩
            ⟨bytes, .live owner (.shared (ids.filter (· != h)))⟩ s.next (Nat.le_refl _) hk ?_ ?_
          · refine ⟨hsw.1, ?_, ?_, ?_⟩
            · cases hfilt : ids.filter (· != h) with
              | nil => exact False.elim (hneNil hfilt)
              | cons _ _ => trivial
            · refine NoDup.cons ?_ (noDup_filter ids (· != h) hndIds)
              intro hm
              exact hnotIn (mem_of_mem_filter ids (· != h) owner hm).1
            · intro tok hm
              cases hm with
              | head => exact hsw.2.2.2 owner (List.Mem.head ids)
              | tail _ hm2 =>
                exact hsw.2.2.2 tok (List.Mem.tail owner (mem_of_mem_filter ids (· != h) tok hm2).1)
          · intro tok hm
            cases hm with
            | head => exact Or.inl (List.Mem.head ids)
            | tail _ hm2 =>
              exact Or.inl (List.Mem.tail owner (mem_of_mem_filter ids (· != h) tok hm2).1)
  | read k h off w =>
    have ⟨_, _, _, _, _, _, ht⟩ := rawStep_read_some s t k h off w hs
    rw [ht]; exact hwf
  | write k h off w =>
    have ⟨_, _, _, _, _, _, ht⟩ := rawStep_write_some s t k h off w hs
    rw [ht]; exact hwf
  | release k h =>
    have ⟨bytes, hk, ht⟩ := rawStep_release_some s t k h hs
    rw [ht]
    refine wellFormed_set_slot s hwf k ⟨bytes, .live h .free⟩ ⟨bytes, .dead⟩ s.next
      (Nat.le_refl _) hk trivial ?_
    intro tok hm
    cases hm

/-- Budget-checked `step` preserves `WellFormed`.

Topic: memory ownership model -/
theorem step_preserves_wellFormed (budget : Nat) (s t : State) (cmd : Command)
    (hwf : WellFormed s) (h : step budget s cmd = some t) : WellFormed t :=
  rawStep_preserves_wellFormed s t cmd hwf (rawStep_of_step budget s t cmd h)

/-- Multi-step `run` preserves `WellFormed` from any well-formed starting state.

Topic: memory ownership model -/
theorem run_preserves_wellFormed (budget : Nat) (s t : State) (cmds : List Command)
    (hwf : WellFormed s) (h : run budget s cmds = some t) : WellFormed t := by
  induction cmds generalizing s with
  | nil => cases h; exact hwf
  | cons cmd rest ih =>
    unfold run at h
    cases hs : step budget s cmd with
    | none => rw [hs] at h; cases h
    | some u =>
      rw [hs] at h
      exact ih u (step_preserves_wellFormed budget s u cmd hwf hs) h

/-! ## Single-owner lifecycle, transfer revocation, and borrow exclusivity theorems -/

/-- Single-owner uniqueness: in any `WellFormed` state, no two distinct live
slots can share the same owner token (ownership cannot be copied or duplicated).

Topic: memory ownership model -/
theorem unique_owner_per_token (s : State) (hwf : WellFormed s)
    (i j bi bj owner : Nat) (mi mj : BorrowMode)
    (hi : s.slots[i]? = some ⟨bi, .live owner mi⟩)
    (hj : s.slots[j]? = some ⟨bj, .live owner mj⟩) : i = j :=
  hwf.2 i j _ _ owner hi hj (List.Mem.head _) (List.Mem.head _)

/-- In a `WellFormed` state, no active borrow token equals its slot's owner token.

Topic: memory ownership model -/
theorem borrow_not_owner (s : State) (hwf : WellFormed s)
    (i b owner tok : Nat) (mode : BorrowMode)
    (hi : s.slots[i]? = some ⟨b, .live owner mode⟩)
    (ht : tok ∈ borrowTokens mode) : tok ≠ owner := by
  have hnd := (hwf.1 i _ hi).2.2.1
  cases hnd with
  | cons hnotIn _ =>
    intro heq
    rw [heq] at ht
    exact hnotIn ht

/-- In a `WellFormed` state, an exclusive borrow token is strictly distinct
from its slot's owner token.

Topic: memory ownership model -/
theorem exclusive_id_ne_owner (s : State) (hwf : WellFormed s)
    (i b owner id : Nat)
    (hi : s.slots[i]? = some ⟨b, .live owner (.exclusive id)⟩) : id ≠ owner :=
  borrow_not_owner s hwf i b owner id (.exclusive id) hi (List.Mem.head [])

/-- In a `WellFormed` state, no active borrow token of any slot can collide with
the owner token of any live slot.

Topic: memory ownership model -/
theorem borrow_not_any_owner (s : State) (hwf : WellFormed s)
    (i j bi bj ownerI ownerJ tok : Nat) (mi mj : BorrowMode)
    (hi : s.slots[i]? = some ⟨bi, .live ownerI mi⟩)
    (hj : s.slots[j]? = some ⟨bj, .live ownerJ mj⟩)
    (ht : tok ∈ borrowTokens mi) : tok ≠ ownerJ := by
  intro heq
  rw [heq] at ht
  have hij := hwf.2 i j _ _ ownerJ hi hj (List.Mem.tail ownerI ht) (List.Mem.head _)
  rw [hij] at hi
  rw [hi] at hj
  cases hj
  exact borrow_not_owner s hwf j bi ownerI ownerI mi hi ht rfl

/-- Allocation appends a fresh unique-owner live slot and updates payload byte
accounting additively without modifying released bytes.

Topic: memory ownership model -/
theorem alloc_lifecycle_and_accounting (s t : State) (bytes : Nat)
    (hs : rawStep s (.alloc bytes) = some t) :
    0 < bytes ∧
    t.slots[s.slots.length]? = some ⟨bytes, .live s.next .free⟩ ∧
    t.next = s.next + 1 ∧
    liveBytes t.slots = liveBytes s.slots + bytes ∧
    allocatedBytes t.slots = allocatedBytes s.slots + bytes ∧
    releasedBytes t.slots = releasedBytes s.slots := by
  have ⟨hpos, ht⟩ := rawStep_alloc_some s t bytes hs
  rw [ht]
  refine ⟨hpos, getElem?_append_right_singleton s.slots _, rfl, ?_, ?_, ?_⟩
  · rw [liveBytes_append]; change liveBytes s.slots + (bytes + 0) = liveBytes s.slots + bytes; rw [Nat.add_zero]
  · rw [allocatedBytes_append]; change allocatedBytes s.slots + (bytes + 0) = allocatedBytes s.slots + bytes; rw [Nat.add_zero]
  · rw [releasedBytes_append]; change releasedBytes s.slots + 0 = releasedBytes s.slots; rw [Nat.add_zero]

/-- Moving an unborrowed owned slot transfers ownership to a strictly fresh
token `s.next ≠ old`, preserves all byte accounting totals, and immediately
revokes `old` for read, write, move, borrow, and release.

Topic: memory ownership model -/
theorem move_transfers_and_revokes (s t : State) (i old : Nat)
    (hwf : WellFormed s) (hs : rawStep s (.move i old) = some t) :
    s.next ≠ old ∧
    (∃ bytes, t.slots[i]? = some ⟨bytes, .live s.next .free⟩) ∧
    liveBytes t.slots = liveBytes s.slots ∧
    releasedBytes t.slots = releasedBytes s.slots ∧
    allocatedBytes t.slots = allocatedBytes s.slots ∧
    (∀ off w, rawStep t (.read i old off w) = none) ∧
    (∀ off w, rawStep t (.write i old off w) = none) ∧
    rawStep t (.move i old) = none ∧
    rawStep t (.borrowShared i old) = none ∧
    rawStep t (.borrowMut i old) = none ∧
    rawStep t (.release i old) = none := by
  have ⟨bytes, hk, ht⟩ := rawStep_move_some s t i old hs
  have hlt : old < s.next := wellFormed_token_lt s hwf i _ old hk (List.Mem.head [])
  have hne : s.next ≠ old := fun heq => Nat.lt_irrefl old (heq ▸ hlt)
  have hlti : i < s.slots.length := lt_length_of_getElem?_some s.slots i _ hk
  have htSlot : t.slots[i]? = some ⟨bytes, .live s.next .free⟩ := by
    rw [ht]; exact getElem?_set_eq s.slots i _ hlti
  have hbeqFalse : (s.next == old) = false := by
    cases hq : (s.next == old) with
    | false => rfl
    | true => exact False.elim (hne (nat_eq_of_beq hq))
  refine ⟨hne, ⟨bytes, htSlot⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht]; exact liveBytes_set_live_to_live s.slots i bytes old s.next .free .free hk
  · rw [ht]; exact releasedBytes_set_live_to_live s.slots i bytes old s.next .free .free hk
  · rw [ht]; exact allocatedBytes_set_same_bytes s.slots i bytes (.live old .free) (.live s.next .free) hk
  · intro off w
    unfold rawStep; dsimp; rw [htSlot]; dsimp
    change (if (s.next == old) && inBounds bytes off w then some t else none) = none
    rw [hbeqFalse]; rfl
  · intro off w
    unfold rawStep; dsimp; rw [htSlot]; dsimp
    change (if (s.next == old) && inBounds bytes off w then some t else none) = none
    rw [hbeqFalse]; rfl
  · unfold rawStep; dsimp; rw [htSlot]; dsimp
    rw [hbeqFalse]; rfl
  · unfold rawStep; dsimp; rw [htSlot]; dsimp
    have hbne : (s.next != old) = true := by
      change (!(s.next == old)) = true; rw [hbeqFalse]; rfl
    rw [hbne]; rfl
  · unfold rawStep; dsimp; rw [htSlot]; dsimp
    rw [hbeqFalse]; rfl
  · unfold rawStep; dsimp; rw [htSlot]; dsimp
    rw [hbeqFalse]; rfl

/-- Any operation targeting a dead (released) slot is rejected.

Topic: memory ownership model -/
theorem dead_slot_rejects_ops (s : State) (i b h off w : Nat)
    (hdead : s.slots[i]? = some ⟨b, .dead⟩) :
    rawStep s (.read i h off w) = none ∧
    rawStep s (.write i h off w) = none ∧
    rawStep s (.move i h) = none ∧
    rawStep s (.borrowShared i h) = none ∧
    rawStep s (.borrowMut i h) = none ∧
    rawStep s (.endBorrow i h) = none ∧
    rawStep s (.release i h) = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (unfold rawStep; dsimp; rw [hdead]; rfl)

/-- Releasing a live unborrowed slot marks it permanently `.dead`, moves its
bytes from `liveBytes` into `releasedBytes` without altering `allocatedBytes`,
decreases `liveBytes`, and rejects every subsequent operation on that slot.

Topic: memory ownership model -/
theorem release_consumes_once (s t : State) (i h : Nat)
    (hs : rawStep s (.release i h) = some t) :
    ∃ bytes,
      s.slots[i]? = some ⟨bytes, .live h .free⟩ ∧
      t.slots[i]? = some ⟨bytes, .dead⟩ ∧
      liveBytes t.slots + bytes = liveBytes s.slots ∧
      releasedBytes t.slots = releasedBytes s.slots + bytes ∧
      allocatedBytes t.slots = allocatedBytes s.slots ∧
      liveBytes t.slots ≤ liveBytes s.slots ∧
      (∀ h' off w,
        rawStep t (.read i h' off w) = none ∧
        rawStep t (.write i h' off w) = none ∧
        rawStep t (.move i h') = none ∧
        rawStep t (.borrowShared i h') = none ∧
        rawStep t (.borrowMut i h') = none ∧
        rawStep t (.endBorrow i h') = none ∧
        rawStep t (.release i h') = none) := by
  have ⟨bytes, hk, ht⟩ := rawStep_release_some s t i h hs
  have hlti : i < s.slots.length := lt_length_of_getElem?_some s.slots i _ hk
  have htDead : t.slots[i]? = some ⟨bytes, .dead⟩ := by
    rw [ht]; exact getElem?_set_eq s.slots i _ hlti
  have hlive : liveBytes t.slots + bytes = liveBytes s.slots := by
    rw [ht]; exact liveBytes_set_live_to_dead s.slots i bytes h .free hk
  refine ⟨bytes, hk, htDead, hlive, ?_, ?_, ?_, ?_⟩
  · rw [ht]; exact releasedBytes_set_live_to_dead s.slots i bytes h .free hk
  · rw [ht]; exact allocatedBytes_set_same_bytes s.slots i bytes (.live h .free) .dead hk
  · rw [← hlive]; exact Nat.le_add_right (liveBytes t.slots) bytes
  · intro h' off w
    exact dead_slot_rejects_ops t i bytes h' off w htDead

/-- Releasing a slot from a state already within `budget` always succeeds under
`step budget` (cleanup can never fail due to budget overflow).

Topic: memory ownership model -/
theorem release_within_budget (budget : Nat) (s t : State) (i h : Nat)
    (hb : liveBytes s.slots ≤ budget) (hs : rawStep s (.release i h) = some t) :
    step budget s (.release i h) = some t := by
  have ⟨_, _, _, _, _, _, hle, _⟩ := release_consumes_once s t i h hs
  unfold step
  rw [hs]
  exact if_pos (Nat.le_trans hle hb)

/-- Ending a borrow preserves `liveBytes`, `releasedBytes`, and `allocatedBytes`.

Topic: memory ownership model -/
theorem endBorrow_preserves_accounting (s t : State) (i h : Nat)
    (hs : rawStep s (.endBorrow i h) = some t) :
    liveBytes t.slots = liveBytes s.slots ∧
    releasedBytes t.slots = releasedBytes s.slots ∧
    allocatedBytes t.slots = allocatedBytes s.slots := by
  have ⟨bytes, owner, hcase⟩ := rawStep_endBorrow_some s t i h hs
  cases hcase with
  | inl h1 =>
    rw [h1.2]
    exact ⟨liveBytes_set_live_to_live s.slots i bytes owner owner (.exclusive h) .free h1.1,
           releasedBytes_set_live_to_live s.slots i bytes owner owner (.exclusive h) .free h1.1,
           allocatedBytes_set_same_bytes s.slots i bytes (.live owner (.exclusive h)) (.live owner .free) h1.1⟩
  | inr h2 =>
    rcases h2 with ⟨ids, hk, _, ht⟩
    rw [ht]
    exact ⟨liveBytes_set_live_to_live s.slots i bytes owner owner (.shared ids) _ hk,
           releasedBytes_set_live_to_live s.slots i bytes owner owner (.shared ids) _ hk,
           allocatedBytes_set_same_bytes s.slots i bytes (.live owner (.shared ids)) _ hk⟩

/-- Ending a borrow from a state within `budget` always succeeds under `step budget`.

Topic: memory ownership model -/
theorem endBorrow_within_budget (budget : Nat) (s t : State) (i h : Nat)
    (hb : liveBytes s.slots ≤ budget) (hs : rawStep s (.endBorrow i h) = some t) :
    step budget s (.endBorrow i h) = some t := by
  have ⟨hlive, _, _⟩ := endBorrow_preserves_accounting s t i h hs
  unfold step
  rw [hs]
  dsimp
  rw [hlive]
  exact if_pos hb

/-- Shared borrows allow both the owner and every active shared borrow handle to read.

Topic: memory ownership model -/
theorem shared_allows_owner_and_borrower_read (owner h : Nat) (ids : List Nat)
    (hm : h ∈ ids) :
    canRead owner owner (.shared ids) = true ∧
    canRead owner h (.shared ids) = true := by
  constructor
  · change ((owner == owner) || ids.contains owner) = true
    rw [nat_beq_self]; rfl
  · change ((owner == h) || ids.contains h) = true
    rw [contains_eq_true_of_mem ids h hm]
    cases (owner == h) <;> rfl

/-- During a shared borrow, neither the owner nor any handle may write.

Topic: memory ownership model -/
theorem shared_blocks_write_step (s : State) (i b owner h off w : Nat) (ids : List Nat)
    (hi : s.slots[i]? = some ⟨b, .live owner (.shared ids)⟩) :
    rawStep s (.write i h off w) = none := by
  unfold rawStep; dsimp; rw [hi]; rfl

/-- Under an exclusive borrow, ONLY the exclusive borrow token `id` holds read
or write permission.

Topic: memory ownership model -/
theorem exclusive_grants_sole_permission (owner h id : Nat) :
    (canRead owner h (.exclusive id) = true → h = id) ∧
    (canWrite owner h (.exclusive id) = true → h = id) := by
  constructor
  · intro hr
    exact (nat_eq_of_beq hr).symm
  · intro hw
    exact (nat_eq_of_beq hw).symm

/-- In a `WellFormed` state, an active exclusive borrow suspends BOTH reads and
writes by the slot's owner until the exclusive borrow ends.

Topic: memory ownership model -/
theorem exclusive_blocks_owner_access (s : State) (hwf : WellFormed s)
    (i b owner id off w : Nat)
    (hi : s.slots[i]? = some ⟨b, .live owner (.exclusive id)⟩) :
    rawStep s (.read i owner off w) = none ∧
    rawStep s (.write i owner off w) = none := by
  have hne : id ≠ owner := exclusive_id_ne_owner s hwf i b owner id hi
  have hbf : (id == owner) = false := by
    cases hq : (id == owner) with
    | false => rfl
    | true => exact False.elim (hne (nat_eq_of_beq hq))
  constructor
  · unfold rawStep; dsimp; rw [hi]; dsimp
    change (if (id == owner) && inBounds b off w then some s else none) = none
    rw [hbf]; rfl
  · unfold rawStep; dsimp; rw [hi]; dsimp
    change (if (id == owner) && inBounds b off w then some s else none) = none
    rw [hbf]; rfl

/-- Conflicting borrow rejection: a shared borrow cannot be created while an
exclusive borrow is active.

Topic: memory ownership model -/
theorem borrowShared_rejects_exclusive (s : State) (i b owner id h : Nat)
    (hi : s.slots[i]? = some ⟨b, .live owner (.exclusive id)⟩) :
    rawStep s (.borrowShared i h) = none := by
  unfold rawStep; dsimp; rw [hi]; dsimp
  cases (owner != h) <;> rfl

/-- Conflicting borrow rejection: a mutable borrow cannot be created while
shared borrows are active.

Topic: memory ownership model -/
theorem borrowMut_rejects_shared (s : State) (i b owner h : Nat) (ids : List Nat)
    (hi : s.slots[i]? = some ⟨b, .live owner (.shared ids)⟩) :
    rawStep s (.borrowMut i h) = none := by
  unfold rawStep; dsimp; rw [hi]; dsimp
  cases (owner == h) <;> rfl

/-- Conflicting borrow rejection: an aliased second mutable borrow cannot be
created while an exclusive borrow is active.

Topic: memory ownership model -/
theorem borrowMut_rejects_exclusive (s : State) (i b owner id h : Nat)
    (hi : s.slots[i]? = some ⟨b, .live owner (.exclusive id)⟩) :
    rawStep s (.borrowMut i h) = none := by
  unfold rawStep; dsimp; rw [hi]; dsimp
  cases (owner == h) <;> rfl

/-- Non-escaping borrow invariant: any active borrow (shared or exclusive) blocks
both `.move` and `.release`, so a borrow can never outlive its owner or survive
ownership transfer.

Topic: memory ownership model -/
theorem active_borrow_blocks_move_and_release (s : State) (i b owner h : Nat) (mode : BorrowMode)
    (hne : mode ≠ .free)
    (hi : s.slots[i]? = some ⟨b, .live owner mode⟩) :
    rawStep s (.move i h) = none ∧ rawStep s (.release i h) = none := by
  cases mode with
  | free => exact False.elim (hne rfl)
  | shared ids =>
    constructor <;> (unfold rawStep; dsimp; rw [hi]; dsimp; cases (owner == h) <;> rfl)
  | exclusive id =>
    constructor <;> (unfold rawStep; dsimp; rw [hi]; dsimp; cases (owner == h) <;> rfl)

/-- Non-forging invariant: in a `WellFormed` state, an active borrow token can
never perform `.move` or `.release` on its borrowed slot.

Topic: memory ownership model -/
theorem borrow_cannot_move_or_release (s : State) (hwf : WellFormed s)
    (i b owner tok : Nat) (mode : BorrowMode)
    (hi : s.slots[i]? = some ⟨b, .live owner mode⟩)
    (ht : tok ∈ borrowTokens mode) :
    rawStep s (.move i tok) = none ∧ rawStep s (.release i tok) = none := by
  have hne : tok ≠ owner := borrow_not_owner s hwf i b owner tok mode hi ht
  have hbf : (owner == tok) = false := by
    cases hq : (owner == tok) with
    | false => rfl
    | true => exact False.elim (hne (nat_eq_of_beq hq).symm)
  constructor <;> (unfold rawStep; dsimp; rw [hi]; dsimp; rw [hbf]; rfl)

/-- Ending an exclusive borrow restores `.free` mode and immediately rejects a
duplicate `endBorrow` on the same token.

Topic: memory ownership model -/
theorem endBorrow_exclusive_rejects_double_end (s t : State) (i b owner id : Nat)
    (hi : s.slots[i]? = some ⟨b, .live owner (.exclusive id)⟩)
    (he : rawStep s (.endBorrow i id) = some t) :
    t.slots[i]? = some ⟨b, .live owner .free⟩ ∧
    rawStep t (.endBorrow i id) = none := by
  have ⟨bytes, owner', hcase⟩ := rawStep_endBorrow_some s t i id he
  cases hcase with
  | inl h1 =>
    rw [hi] at h1
    cases h1.1
    have hlti : i < s.slots.length := lt_length_of_getElem?_some s.slots i _ hi
    have htSlot : t.slots[i]? = some ⟨b, .live owner .free⟩ := by
      rw [h1.2]; exact getElem?_set_eq s.slots i _ hlti
    refine ⟨htSlot, ?_⟩
    unfold rawStep; dsimp; rw [htSlot]; rfl
  | inr h2 =>
    rcases h2 with ⟨_, hk, _, _⟩
    rw [hi] at hk; cases hk

/-- Ending a shared borrow removes that token so a duplicate `endBorrow` on the
same token is rejected.

Topic: memory ownership model -/
theorem endBorrow_shared_rejects_double_end (s t : State) (i b owner id : Nat) (ids : List Nat)
    (hi : s.slots[i]? = some ⟨b, .live owner (.shared ids)⟩)
    (he : rawStep s (.endBorrow i id) = some t) :
    rawStep t (.endBorrow i id) = none := by
  have ⟨bytes, owner', hcase⟩ := rawStep_endBorrow_some s t i id he
  cases hcase with
  | inl h1 => rw [hi] at h1; cases h1.1
  | inr h2 =>
    rcases h2 with ⟨ids', hk, _, ht⟩
    rw [hi] at hk
    cases hk
    have hlti : i < s.slots.length := lt_length_of_getElem?_some s.slots i _ hi
    have htSlot : t.slots[i]? = some ⟨b, .live owner
        (if (ids.filter (· != id)).isEmpty then .free else .shared (ids.filter (· != id)))⟩ := by
      rw [ht]; exact getElem?_set_eq s.slots i _ hlti
    unfold rawStep; dsimp; rw [htSlot]; dsimp
    cases hempty : (ids.filter (· != id)).isEmpty with
    | true => rfl
    | false =>
      dsimp
      have hnc : (ids.filter (· != id)).contains id = false := by
        cases hc : (ids.filter (· != id)).contains id with
        | false => rfl
        | true =>
          exact False.elim (not_mem_filter_neq ids id (mem_of_contains_eq_true _ id hc))
      rw [hnc]; rfl

/-- Any out-of-bounds or zero-width access fails `inBounds` and is rejected for
both `.read` and `.write`.

Topic: memory ownership model -/
theorem invalid_bounds_rejected (s : State) (i b owner h offset width : Nat) (mode : BorrowMode)
    (hi : s.slots[i]? = some ⟨b, .live owner mode⟩)
    (hbad : width = 0 ∨ b < offset + width) :
    rawStep s (.read i h offset width) = none ∧
    rawStep s (.write i h offset width) = none := by
  have hbf : inBounds b offset width = false := by
    unfold inBounds
    cases hd : decide (0 < width ∧ offset + width ≤ b) with
    | false => rfl
    | true =>
      have ⟨hw, hle⟩ := of_decide_eq_true hd
      cases hbad with
      | inl hz => rw [hz] at hw; cases hw
      | inr hgt => exact False.elim (Nat.not_lt_of_ge hle hgt)
  constructor
  · unfold rawStep; dsimp; rw [hi]; dsimp; rw [hbf]
    cases canRead owner h mode <;> rfl
  · unfold rawStep; dsimp; rw [hi]; dsimp; rw [hbf]
    cases canWrite owner h mode <;> rfl

/-! ## Explicit acquisition `Result`, checked size arithmetic, and alignment -/

/-- Architectural 64-bit unsigned address/size upper bound (`2^64`).
Used by `checkedAllocSize` and `checkedAlignUp` to reject size overflow without
wraparound.

Topic: memory ownership model -/
def u64Limit : Nat := 18446744073709551616

/-- Checked multiplication for allocation size `count * elemSize`.
Rejects zero sizes and any mathematical product `≥ 2^64`.

Topic: memory ownership model -/
def checkedAllocSize (count elemSize : Nat) : Option Nat :=
  let total := count * elemSize
  if 0 < total && total < u64Limit then some total else none

/-- Checked upward alignment of `bytes` to a positive alignment `align` within
`u64Limit`, rejecting zero alignment, zero size, or 64-bit overflow.

Topic: memory ownership model -/
def checkedAlignUp (bytes align : Nat) : Option Nat :=
  if align == 0 || bytes == 0 then none
  else
    let q := (bytes + align - 1) / align
    let aligned := align * q
    if decide (bytes ≤ aligned ∧ aligned < bytes + align ∧ aligned < u64Limit) then
      some aligned
    else none

/-- Typed acquisition failure reasons for `tryAlloc`.

Topic: memory ownership model -/
inductive AcquireError where
  | zeroSize
  | sizeOverflow
  | allocatorUnavailable
  | budgetExceeded
  deriving DecidableEq

/-- Explicit typed Result of a fallible resource acquisition, preserving the
prior `State` unchanged on every failure path.

Topic: memory ownership model -/
inductive AcquireOutcome where
  | ok (state : State) (slot : Nat) (owner : Nat)
  | err (reason : AcquireError) (state : State)
  deriving DecidableEq

/-- Fallible checked resource acquisition over `step budget`.
Checks positive size, 64-bit overflow, allocator availability, and live-byte
budget before allocating a fresh owned slot.

Topic: memory ownership model -/
def tryAlloc (budget : Nat) (avail : Bool) (count elemSize : Nat) (s : State) : AcquireOutcome :=
  let total := count * elemSize
  if total == 0 then
    .err .zeroSize s
  else if u64Limit ≤ total then
    .err .sizeOverflow s
  else if !avail then
    .err .allocatorUnavailable s
  else
    match step budget s (.alloc total) with
    | some t => .ok t s.slots.length s.next
    | none => .err .budgetExceeded s

/-- Soundness of `checkedAllocSize`: accepted sizes are strictly positive and
fit without wraparound below `u64Limit`.

Topic: memory ownership model -/
theorem checkedAllocSize_sound (count elemSize n : Nat)
    (h : checkedAllocSize count elemSize = some n) :
    n = count * elemSize ∧ 0 < n ∧ n < u64Limit := by
  unfold checkedAllocSize at h
  dsimp at h
  cases hpos : decide (0 < count * elemSize) with
  | false =>
    change (if decide (0 < count * elemSize) && decide (count * elemSize < u64Limit) then _ else _) = _ at h
    rw [hpos] at h; cases h
  | true =>
    cases hlt : decide (count * elemSize < u64Limit) with
    | false =>
      change (if decide (0 < count * elemSize) && decide (count * elemSize < u64Limit) then _ else _) = _ at h
      rw [hpos, hlt] at h; cases h
    | true =>
      change (if decide (0 < count * elemSize) && decide (count * elemSize < u64Limit) then _ else _) = _ at h
      rw [hpos, hlt] at h
      cases h
      exact ⟨rfl, of_decide_eq_true hpos, of_decide_eq_true hlt⟩

/-- `checkedAllocSize` rejects any product that overflows `U64`.

Topic: memory ownership model -/
theorem checkedAllocSize_overflow_rejected (count elemSize : Nat)
    (hov : u64Limit ≤ count * elemSize) :
    checkedAllocSize count elemSize = none := by
  unfold checkedAllocSize
  dsimp
  have hltf : decide (count * elemSize < u64Limit) = false := by
    cases hd : decide (count * elemSize < u64Limit) with
    | false => rfl
    | true => exact False.elim (Nat.not_lt_of_ge hov (of_decide_eq_true hd))
  change (if decide (0 < count * elemSize) && decide (count * elemSize < u64Limit) then _ else _) = none
  rw [hltf]
  cases decide (0 < count * elemSize) <;> rfl

/-- Soundness of `checkedAlignUp`: every accepted aligned size is positive,
within `[bytes, bytes + align)`, an exact multiple of `align`, and strictly
below `u64Limit`.

Topic: memory ownership model -/
theorem checkedAlignUp_sound (bytes align r : Nat)
    (h : checkedAlignUp bytes align = some r) :
    0 < align ∧ bytes ≤ r ∧ r < bytes + align ∧ (∃ q, r = align * q) ∧ r < u64Limit := by
  unfold checkedAlignUp at h
  cases ha : (align == 0) with
  | true => rw [ha] at h; cases h
  | false =>
    cases hb : (bytes == 0) with
    | true => rw [ha, hb] at h; cases h
    | false =>
      rw [ha, hb] at h
      dsimp at h
      have haPos : 0 < align := by
        cases align with
        | zero => contradiction
        | succ _ => exact Nat.zero_lt_succ _
      cases hc : decide (bytes ≤ align * ((bytes + align - 1) / align) ∧
                         align * ((bytes + align - 1) / align) < bytes + align ∧
                         align * ((bytes + align - 1) / align) < u64Limit) with
      | false => rw [hc] at h; cases h
      | true =>
        rw [hc] at h
        cases h
        have ⟨hle, hltAdd, hltLim⟩ := of_decide_eq_true hc
        exact ⟨haPos, hle, hltAdd, ⟨(bytes + align - 1) / align, rfl⟩, hltLim⟩

/-- Any acquisition failure leaves the prior `State` completely unchanged
(no leaked slots, no mutated live bytes, and no advanced token counter).

Topic: memory ownership model -/
theorem tryAlloc_err_preserves_state (budget : Nat) (avail : Bool) (c e : Nat)
    (s t : State) (reason : AcquireError)
    (h : tryAlloc budget avail c e s = .err reason t) : t = s := by
  unfold tryAlloc at h
  dsimp at h
  split at h
  · cases h; rfl
  · split at h
    · cases h; rfl
    · split at h
      · cases h; rfl
      · cases hstep : step budget s (.alloc (c * e)) with
        | some u => rw [hstep] at h; cases h
        | none => rw [hstep] at h; cases h; rfl

/-- Successful `tryAlloc` agrees with `step budget`, preserves `WellFormed`,
respects `budget`, and avoids 64-bit size overflow.

Topic: memory ownership model -/
theorem tryAlloc_ok_sound (budget : Nat) (avail : Bool) (c e : Nat)
    (s t : State) (idx tok : Nat)
    (hwf : WellFormed s)
    (h : tryAlloc budget avail c e s = .ok t idx tok) :
    step budget s (.alloc (c * e)) = some t ∧
    idx = s.slots.length ∧
    tok = s.next ∧
    WellFormed t ∧
    liveBytes t.slots ≤ budget ∧
    0 < c * e ∧
    c * e < u64Limit := by
  unfold tryAlloc at h
  dsimp at h
  split at h
  · cases h
  · next hnz =>
    split at h
    · cases h
    · next hnotOv =>
      split at h
      · cases h
      · cases hstep : step budget s (.alloc (c * e)) with
        | none => rw [hstep] at h; cases h
        | some u =>
          rw [hstep] at h
          cases h
          have hpos : 0 < c * e := by
            cases hce : c * e with
            | zero =>
              have : (c * e == 0) = true := by rw [hce]; rfl
              exact False.elim (hnz this)
            | succ _ => exact Nat.zero_lt_succ _
          exact ⟨rfl, rfl, rfl,
            step_preserves_wellFormed budget s t (.alloc (c * e)) hwf hstep,
            step_budget budget s t (.alloc (c * e)) hstep,
            hpos, Nat.lt_of_not_le hnotOv⟩

/-- Explicit negative theorem: `tryAlloc` rejects integer overflow in size
calculation with `.err .sizeOverflow s`.

Topic: memory ownership model -/
theorem tryAlloc_overflow_rejected (budget : Nat) (avail : Bool) (c e : Nat) (s : State)
    (hpos : 0 < c * e) (hov : u64Limit ≤ c * e) :
    tryAlloc budget avail c e s = .err .sizeOverflow s := by
  unfold tryAlloc
  dsimp
  have hnz : (c * e == 0) = false := by
    cases hce : c * e with
    | zero => rw [hce] at hpos; cases hpos
    | succ _ => rfl
  rw [if_neg (by rw [hnz]; intro h; cases h), if_pos hov]

/-- Explicit negative theorem: `tryAlloc` rejects unavailable allocation
explicitly with `.err .allocatorUnavailable s`.

Topic: memory ownership model -/
theorem tryAlloc_unavailable_rejected (budget c e : Nat) (s : State)
    (hpos : 0 < c * e) (hlt : c * e < u64Limit) :
    tryAlloc budget false c e s = .err .allocatorUnavailable s := by
  unfold tryAlloc
  dsimp
  have hnz : (c * e == 0) = false := by
    cases hce : c * e with
    | zero => rw [hce] at hpos; cases hpos
    | succ _ => rfl
  rw [if_neg (by rw [hnz]; intro h; cases h), if_neg (Nat.not_le_of_gt hlt)]

/-! ## Deterministic scoped cleanup, nested regions, early exit, and borrow-escape checks -/

/-- A single resource obligation owned or borrowed within a lexical scope frame.
Frames are ordered LIFO (most recently acquired at the head) so deterministic
scope unwinding ends borrows before releasing owners.

Topic: memory ownership scoped cleanup -/
inductive ScopeEntry where
  | owned (slot owner : Nat)
  | borrow (slot token : Nat)
  deriving DecidableEq

/-- Explicit scope/function termination kind, covering normal exit as well as
early return, failure propagation, and cancellation.

Topic: memory ownership scoped cleanup -/
inductive ExitKind where
  | normal
  | earlyReturn
  | failure
  | cancelled
  deriving DecidableEq

/-- Structured lexical-scope execution state built directly over `State`.
`frames` is the stack of nested scopes (head = innermost), and `transferredOut`
tracks resources explicitly transferred to a surviving outer owner.

Topic: memory ownership scoped cleanup -/
structure ScopeState where
  mem : State
  frames : List (List ScopeEntry)
  transferredOut : List (Nat × Nat)
  deriving DecidableEq

/-- Result of executing a scoped operation sequence: either still active inside
scopes or cleanly exited (normally or early) after deterministic unwinding.

Topic: memory ownership scoped cleanup -/
inductive ScopeResult where
  | active (st : ScopeState)
  | exited (kind : ExitKind) (mem : State) (transferredOut : List (Nat × Nat))
  deriving DecidableEq

/-- Lower a `ScopeEntry` obligation into its exact primitive cleanup `Command`.

Topic: memory ownership scoped cleanup -/
def cleanupCommand : ScopeEntry → Command
  | .owned slot owner => .release slot owner
  | .borrow slot token => .endBorrow slot token

/-- Deterministic LIFO cleanup command sequence for one scope frame.

Topic: memory ownership scoped cleanup -/
def unwindCommands (frame : List ScopeEntry) : List Command :=
  frame.map cleanupCommand

/-- Deterministic innermost-to-outermost cleanup sequence across all active
lexical scopes (used on early return, failure, and cancellation).

Topic: memory ownership scoped cleanup -/
def unwindAllCommands (frames : List (List ScopeEntry)) : List Command :=
  (frames.map unwindCommands).flatten

/-- Test whether a scope frame owns `slot` (used to block escaping borrows).

Topic: memory ownership scoped cleanup -/
def frameOwnsSlot (frame : List ScopeEntry) (slot : Nat) : Bool :=
  frame.any fun entry =>
    match entry with
    | .owned s _ => s == slot
    | .borrow _ _ => false

/-- Test whether any enclosing scope frame in `frames` owns `slot` (used to
verify that a returned borrow remains strictly bounded by a surviving outer owner).

Topic: memory ownership scoped cleanup -/
def framesOwnSlot (frames : List (List ScopeEntry)) (slot : Nat) : Bool :=
  frames.any fun frame => frameOwnsSlot frame slot

/-- Remove the first exact matching `ScopeEntry` from a frame, failing (`none`)
if the obligation is absent (preventing duplicate manual release/end).

Topic: memory ownership scoped cleanup -/
def removeEntry (target : ScopeEntry) : List ScopeEntry → Option (List ScopeEntry)
  | [] => none
  | e :: rest =>
    if e == target then some rest
    else do
      let rest' ← removeEntry target rest
      some (e :: rest')

/-- Replace an `.owned slot oldOwner` entry with `.owned slot newOwner` inside
a frame upon in-scope move.

Topic: memory ownership scoped cleanup -/
def updateOwnerEntry (slot oldOwner newOwner : Nat) : List ScopeEntry → Option (List ScopeEntry)
  | [] => none
  | e :: rest =>
    if e == .owned slot oldOwner then some (.owned slot newOwner :: rest)
    else do
      let rest' ← updateOwnerEntry slot oldOwner newOwner rest
      some (e :: rest')

/-- Structured scoped-region operations over `ScopeState`.

Topic: memory ownership scoped cleanup -/
inductive ScopedOp where
  | enterScope
  | allocLocal (bytes : Nat)
  | moveLocal (slot handle : Nat)
  | borrowSharedLocal (slot handle : Nat)
  | borrowMutLocal (slot handle : Nat)
  | endBorrowLocal (slot handle : Nat)
  | readLocal (slot handle offset width : Nat)
  | writeLocal (slot handle offset width : Nat)
  | releaseLocal (slot handle : Nat)
  | transferToParent (slot handle : Nat)
  | transferOut (slot handle : Nat)
  | returnBorrow (slot handle : Nat)
  | exitScope
  | earlyExit (kind : ExitKind)
  deriving DecidableEq

/-- Initial empty scoped state with no open frames and no transfers.

Topic: memory ownership scoped cleanup -/
def initialScope : ScopeState := ⟨initial, [], []⟩

/-- Unwind all active frames deterministically and produce a terminated
`ScopeResult` tagged with `kind`.

Topic: memory ownership scoped cleanup -/
def earlyExitAll (budget : Nat) (kind : ExitKind) (st : ScopeState) : Option ScopeResult := do
  let finalMem ← run budget st.mem (unwindAllCommands st.frames)
  some (.exited kind finalMem st.transferredOut)

/-- Execute a single structured scoped operation under `budget`.
Rejects escaping borrows (`returnBorrow` of a slot owned by the current frame),
duplicate manual cleanup, and any transition rejected by `step budget`.

Topic: memory ownership scoped cleanup -/
def scopedStep (budget : Nat) (st : ScopeState) (op : ScopedOp) : Option ScopeResult :=
  match op with
  | .enterScope =>
    some (.active { st with frames := [] :: st.frames })
  | .allocLocal bytes =>
    match st.frames with
    | [] => none
    | top :: rest => do
      let mem' ← step budget st.mem (.alloc bytes)
      let entry := ScopeEntry.owned st.mem.slots.length st.mem.next
      some (.active { st with mem := mem', frames := (entry :: top) :: rest })
  | .moveLocal slot handle =>
    match st.frames with
    | [] => none
    | top :: rest => do
      let top' ← updateOwnerEntry slot handle st.mem.next top
      let mem' ← step budget st.mem (.move slot handle)
      some (.active { st with mem := mem', frames := top' :: rest })
  | .borrowSharedLocal slot handle =>
    match st.frames with
    | [] => none
    | top :: rest => do
      let mem' ← step budget st.mem (.borrowShared slot handle)
      let entry := ScopeEntry.borrow slot st.mem.next
      some (.active { st with mem := mem', frames := (entry :: top) :: rest })
  | .borrowMutLocal slot handle =>
    match st.frames with
    | [] => none
    | top :: rest => do
      let mem' ← step budget st.mem (.borrowMut slot handle)
      let entry := ScopeEntry.borrow slot st.mem.next
      some (.active { st with mem := mem', frames := (entry :: top) :: rest })
  | .endBorrowLocal slot handle =>
    match st.frames with
    | [] => none
    | top :: rest => do
      let top' ← removeEntry (.borrow slot handle) top
      let mem' ← step budget st.mem (.endBorrow slot handle)
      some (.active { st with mem := mem', frames := top' :: rest })
  | .readLocal slot handle offset width =>
    match st.frames with
    | [] => none
    | _ => do
      let mem' ← step budget st.mem (.read slot handle offset width)
      some (.active { st with mem := mem' })
  | .writeLocal slot handle offset width =>
    match st.frames with
    | [] => none
    | _ => do
      let mem' ← step budget st.mem (.write slot handle offset width)
      some (.active { st with mem := mem' })
  | .releaseLocal slot handle =>
    match st.frames with
    | [] => none
    | top :: rest => do
      let top' ← removeEntry (.owned slot handle) top
      let mem' ← step budget st.mem (.release slot handle)
      some (.active { st with mem := mem', frames := top' :: rest })
  | .transferToParent slot handle =>
    match st.frames with
    | top :: parent :: rest => do
      let top' ← removeEntry (.owned slot handle) top
      let mem' ← step budget st.mem (.move slot handle)
      let moved := ScopeEntry.owned slot st.mem.next
      some (.active { st with mem := mem', frames := top' :: (moved :: parent) :: rest })
    | _ => none
  | .transferOut slot handle =>
    match st.frames with
    | [top] => do
      let top' ← removeEntry (.owned slot handle) top
      let mem' ← step budget st.mem (.move slot handle)
      some (.active { mem := mem', frames := [top'], transferredOut := (slot, st.mem.next) :: st.transferredOut })
    | _ => none
  | .returnBorrow slot handle =>
    match st.frames with
    | top :: parent :: rest =>
      -- A borrow of a slot owned by the exiting frame cannot outlive that frame.
      if frameOwnsSlot top slot then none
      -- Only an active borrow of a slot owned by an enclosing outer frame may
      -- be transferred into the parent frame's cleanup obligation list.
      else if framesOwnSlot (parent :: rest) slot then do
        let top' ← removeEntry (.borrow slot handle) top
        some (.active { st with frames := top' :: (.borrow slot handle :: parent) :: rest })
      else none
    | _ => none
  | .exitScope =>
    match st.frames with
    | [] => none
    | top :: rest => do
      let mem' ← run budget st.mem (unwindCommands top)
      match rest with
      | [] => some (.exited .normal mem' st.transferredOut)
      | _ => some (.active { st with mem := mem', frames := rest })
  | .earlyExit kind =>
    match st.frames with
    | [] => none
    | _ => earlyExitAll budget kind st

/-- Execute a finite list of `ScopedOp` steps; once `.earlyExit` or final
`.exitScope` terminates execution, subsequent operations are not executed.

Topic: memory ownership scoped cleanup -/
def runScoped (budget : Nat) (st : ScopeState) : List ScopedOp → Option ScopeResult
  | [] => some (.active st)
  | op :: rest => do
    let res ← scopedStep budget st op
    match res with
    | .active st' => runScoped budget st' rest
    | .exited kind mem xfer =>
      if rest.isEmpty then some (.exited kind mem xfer) else none

/-- Unwinding any list of `ScopeEntry` obligations preserves `WellFormed`.

Topic: memory ownership scoped cleanup -/
theorem unwind_preserves_wellFormed (budget : Nat) (s t : State) (entries : List ScopeEntry)
    (hwf : WellFormed s) (hr : run budget s (unwindCommands entries) = some t) :
    WellFormed t :=
  run_preserves_wellFormed budget s t (unwindCommands entries) hwf hr

/-- Unwinding any list of `ScopeEntry` obligations stays within `budget` at
every intermediate step and never increases `liveBytes`.

Topic: memory ownership scoped cleanup -/
theorem unwind_preserves_budget_and_nonincreasing (budget : Nat) (s t : State)
    (entries : List ScopeEntry)
    (hb : liveBytes s.slots ≤ budget)
    (hr : run budget s (unwindCommands entries) = some t) :
    boundedTrace budget s (unwindCommands entries) ∧
    liveBytes t.slots ≤ liveBytes s.slots := by
  refine ⟨run_bounded budget s t (unwindCommands entries) hb hr, ?_⟩
  induction entries generalizing s with
  | nil => cases hr; exact Nat.le_refl _
  | cons e rest ih =>
    change run budget s (cleanupCommand e :: unwindCommands rest) = some t at hr
    unfold run at hr
    cases hs : step budget s (cleanupCommand e) with
    | none => rw [hs] at hr; cases hr
    | some u =>
      rw [hs] at hr
      have hraw := rawStep_of_step budget s u (cleanupCommand e) hs
      have hle : liveBytes u.slots ≤ liveBytes s.slots := by
        cases e with
        | owned slot owner =>
          let ⟨_, _, _, _, _, _, hle, _⟩ := release_consumes_once s u slot owner hraw
          exact hle
        | borrow slot tok =>
          rw [(endBorrow_preserves_accounting s u slot tok hraw).1]
          exact Nat.le_refl _
      have hrest := ih u (Nat.le_trans hle hb) hr
      exact Nat.le_trans hrest hle

/-- Every single cleanup step (`.release` or `.endBorrow`) preserves slot table
length and never introduces a new live slot or alters an untouched slot's owner.

Topic: memory ownership scoped cleanup -/
theorem cleanupStep_live_source (s u : State) (e : ScopeEntry) (i bytes owner : Nat)
    (mode : BorrowMode)
    (hraw : rawStep s (cleanupCommand e) = some u)
    (hi : u.slots[i]? = some ⟨bytes, .live owner mode⟩) :
    (∃ mode', s.slots[i]? = some ⟨bytes, .live owner mode'⟩) ∧
    e ≠ .owned i owner := by
  cases e with
  | owned k h =>
    have ⟨kb, hk, hu⟩ := rawStep_release_some s u k h hraw
    have hklt : k < s.slots.length := lt_length_of_getElem?_some s.slots k _ hk
    cases decEq i k with
    | isTrue hik =>
      rw [hu, hik, getElem?_set_eq s.slots k _ hklt] at hi
      cases hi
    | isFalse hik =>
      rw [hu, getElem?_set_ne s.slots k i _ hik] at hi
      exact ⟨⟨mode, hi⟩, fun heq => by cases heq; exact hik rfl⟩
  | borrow k tok =>
    have ⟨kb, ko, hcase⟩ := rawStep_endBorrow_some s u k tok hraw
    cases hcase with
    | inl h1 =>
      have hklt : k < s.slots.length := lt_length_of_getElem?_some s.slots k _ h1.1
      cases decEq i k with
      | isTrue hik =>
        rw [h1.2, hik, getElem?_set_eq s.slots k _ hklt] at hi
        cases hi
        rw [hik]
        exact ⟨⟨.exclusive tok, h1.1⟩, fun heq => by cases heq⟩
      | isFalse hik =>
        rw [h1.2, getElem?_set_ne s.slots k i _ hik] at hi
        exact ⟨⟨mode, hi⟩, fun heq => by cases heq⟩
    | inr h2 =>
      rcases h2 with ⟨ids, hk, _, hu⟩
      have hklt : k < s.slots.length := lt_length_of_getElem?_some s.slots k _ hk
      cases decEq i k with
      | isTrue hik =>
        rw [hu, hik, getElem?_set_eq s.slots k _ hklt] at hi
        cases hi
        rw [hik]
        exact ⟨⟨.shared ids, hk⟩, fun heq => by cases heq⟩
      | isFalse hik =>
        rw [hu, getElem?_set_ne s.slots k i _ hik] at hi
        exact ⟨⟨mode, hi⟩, fun heq => by cases heq⟩

/-- Core deterministic cleanup completeness theorem: if every live slot in `s`
has its `.owned i owner` obligation in `entries` and unwinding succeeds, then
every slot in `t` is dead (`clean t.slots = true`), `liveBytes t.slots = 0`,
and `allocatedBytes t.slots = releasedBytes t.slots`.

Topic: memory ownership scoped cleanup -/
theorem unwind_cleans_covered (budget : Nat) (s t : State) (entries : List ScopeEntry)
    (hcov : ∀ i b owner mode, s.slots[i]? = some ⟨b, .live owner mode⟩ → ScopeEntry.owned i owner ∈ entries)
    (hr : run budget s (unwindCommands entries) = some t) :
    clean t.slots = true ∧
    liveBytes t.slots = 0 ∧
    allocatedBytes t.slots = releasedBytes t.slots := by
  have hclean : clean t.slots = true := by
    induction entries generalizing s with
    | nil =>
      cases hr
      refine clean_of_all_dead t.slots ?_
      intro i b owner mode hi
      cases hcov i b owner mode hi
    | cons e rest ih =>
      change run budget s (cleanupCommand e :: unwindCommands rest) = some t at hr
      unfold run at hr
      cases hs : step budget s (cleanupCommand e) with
      | none => rw [hs] at hr; cases hr
      | some u =>
        rw [hs] at hr
        have hraw := rawStep_of_step budget s u (cleanupCommand e) hs
        refine ih u ?_ hr
        intro i b owner mode hui
        have ⟨⟨mode', hsi⟩, hne⟩ := cleanupStep_live_source s u e i b owner mode hraw hui
        cases hcov i b owner mode' hsi with
        | head => exact False.elim (hne rfl)
        | tail _ hmem => exact hmem
  exact ⟨hclean, clean_live_zero t.slots hclean, clean_accounted t.slots hclean⟩

/-- Helper relating `unwindAllCommands frames` to `unwindCommands frames.flatten`.

Topic: memory ownership scoped cleanup -/
theorem unwindAllCommands_eq_flatten (frames : List (List ScopeEntry)) :
    unwindAllCommands frames = unwindCommands frames.flatten := by
  induction frames with
  | nil => rfl
  | cons f rest ih =>
    unfold unwindAllCommands unwindCommands at ih ⊢
    change f.map cleanupCommand ++ (rest.map (List.map cleanupCommand)).flatten =
      (f ++ rest.flatten).map cleanupCommand
    rw [map_append_eq, ih]

/-- Early-exit / failure / cancellation cleanup completeness: unwinding all
active lexical scopes discharges every local live obligation deterministically,
producing a clean, zero-live-byte, budget-bounded, well-formed final state.

Topic: memory ownership scoped cleanup -/
theorem earlyExit_cleans_all_local_obligations (budget : Nat) (kind : ExitKind)
    (st : ScopeState) (t : State)
    (hwf : WellFormed st.mem)
    (hb : liveBytes st.mem.slots ≤ budget)
    (hcov : ∀ i b owner mode, st.mem.slots[i]? = some ⟨b, .live owner mode⟩ →
      ScopeEntry.owned i owner ∈ st.frames.flatten)
    (he : earlyExitAll budget kind st = some (.exited kind t st.transferredOut)) :
    clean t.slots = true ∧
    liveBytes t.slots = 0 ∧
    allocatedBytes t.slots = releasedBytes t.slots ∧
    WellFormed t ∧
    boundedTrace budget st.mem (unwindAllCommands st.frames) := by
  unfold earlyExitAll at he
  cases hr : run budget st.mem (unwindAllCommands st.frames) with
  | none => rw [hr] at he; cases he
  | some u =>
    rw [hr] at he
    cases he
    have hrFlat : run budget st.mem (unwindCommands st.frames.flatten) = some t := by
      rw [← unwindAllCommands_eq_flatten]; exact hr
    have ⟨hclean, hzero, hacc⟩ := unwind_cleans_covered budget st.mem t st.frames.flatten hcov hrFlat
    exact ⟨hclean, hzero, hacc,
      run_preserves_wellFormed budget st.mem t _ hwf hr,
      run_bounded budget st.mem t _ hb hr⟩

/-- Early exit is deterministic across all exit kinds (`normal`, `earlyReturn`,
`failure`, `cancelled`).

Topic: memory ownership scoped cleanup -/
theorem earlyExit_deterministic (budget : Nat) (kind : ExitKind)
    (st : ScopeState) (r1 r2 : ScopeResult)
    (h1 : earlyExitAll budget kind st = some r1)
    (h2 : earlyExitAll budget kind st = some r2) : r1 = r2 := by
  rw [h1] at h2
  cases h2
  rfl

/-- Extract the underlying heap `State` from either an active or exited `ScopeResult`.

Topic: memory ownership scoped cleanup -/
def scopeResultMem : ScopeResult → State
  | .active st => st.mem
  | .exited _ mem _ => mem

/-- Every single `scopedStep` preserves `WellFormed` on the underlying `State`.

Topic: memory ownership scoped cleanup -/
theorem scopedStep_preserves_wellFormed (budget : Nat) (st : ScopeState)
    (op : ScopedOp) (res : ScopeResult)
    (hwf : WellFormed st.mem)
    (hs : scopedStep budget st op = some res) :
    WellFormed (scopeResultMem res) := by
  cases op with
  | enterScope =>
    cases hs; exact hwf
  | allocLocal bytes =>
    dsimp only [scopedStep] at hs
    cases hfr : st.frames with
    | nil => rw [hfr] at hs; cases hs
    | cons top rest =>
      rw [hfr] at hs; dsimp only [Bind.bind, Option.bind] at hs
      cases hst : step budget st.mem (.alloc bytes) with
      | none => rw [hst] at hs; cases hs
      | some m' =>
        rw [hst] at hs; cases hs
        exact step_preserves_wellFormed budget st.mem m' (.alloc bytes) hwf hst
  | moveLocal slot handle =>
    dsimp only [scopedStep] at hs
    cases hfr : st.frames with
    | nil => rw [hfr] at hs; cases hs
    | cons top rest =>
      rw [hfr] at hs; dsimp only [Bind.bind, Option.bind] at hs
      cases hu : updateOwnerEntry slot handle st.mem.next top with
      | none => rw [hu] at hs; cases hs
      | some top' =>
        rw [hu] at hs; dsimp only [Bind.bind, Option.bind] at hs
        cases hst : step budget st.mem (.move slot handle) with
        | none => rw [hst] at hs; cases hs
        | some m' =>
          rw [hst] at hs; cases hs
          exact step_preserves_wellFormed budget st.mem m' (.move slot handle) hwf hst
  | borrowSharedLocal slot handle =>
    dsimp only [scopedStep] at hs
    cases hfr : st.frames with
    | nil => rw [hfr] at hs; cases hs
    | cons top rest =>
      rw [hfr] at hs; dsimp only [Bind.bind, Option.bind] at hs
      cases hst : step budget st.mem (.borrowShared slot handle) with
      | none => rw [hst] at hs; cases hs
      | some m' =>
        rw [hst] at hs; cases hs
        exact step_preserves_wellFormed budget st.mem m' (.borrowShared slot handle) hwf hst
  | borrowMutLocal slot handle =>
    dsimp only [scopedStep] at hs
    cases hfr : st.frames with
    | nil => rw [hfr] at hs; cases hs
    | cons top rest =>
      rw [hfr] at hs; dsimp only [Bind.bind, Option.bind] at hs
      cases hst : step budget st.mem (.borrowMut slot handle) with
      | none => rw [hst] at hs; cases hs
      | some m' =>
        rw [hst] at hs; cases hs
        exact step_preserves_wellFormed budget st.mem m' (.borrowMut slot handle) hwf hst
  | endBorrowLocal slot handle =>
    dsimp only [scopedStep] at hs
    cases hfr : st.frames with
    | nil => rw [hfr] at hs; cases hs
    | cons top rest =>
      rw [hfr] at hs; dsimp only [Bind.bind, Option.bind] at hs
      cases hr : removeEntry (.borrow slot handle) top with
      | none => rw [hr] at hs; cases hs
      | some top' =>
        rw [hr] at hs; dsimp only [Bind.bind, Option.bind] at hs
        cases hst : step budget st.mem (.endBorrow slot handle) with
        | none => rw [hst] at hs; cases hs
        | some m' =>
          rw [hst] at hs; cases hs
          exact step_preserves_wellFormed budget st.mem m' (.endBorrow slot handle) hwf hst
  | readLocal slot handle offset width =>
    dsimp only [scopedStep] at hs
    cases hfr : st.frames with
    | nil => rw [hfr] at hs; cases hs
    | cons top rest =>
      rw [hfr] at hs; dsimp only [Bind.bind, Option.bind] at hs
      cases hst : step budget st.mem (.read slot handle offset width) with
      | none => rw [hst] at hs; cases hs
      | some m' =>
        rw [hst] at hs; cases hs
        exact step_preserves_wellFormed budget st.mem m' (.read slot handle offset width) hwf hst
  | writeLocal slot handle offset width =>
    dsimp only [scopedStep] at hs
    cases hfr : st.frames with
    | nil => rw [hfr] at hs; cases hs
    | cons top rest =>
      rw [hfr] at hs; dsimp only [Bind.bind, Option.bind] at hs
      cases hst : step budget st.mem (.write slot handle offset width) with
      | none => rw [hst] at hs; cases hs
      | some m' =>
        rw [hst] at hs; cases hs
        exact step_preserves_wellFormed budget st.mem m' (.write slot handle offset width) hwf hst
  | releaseLocal slot handle =>
    dsimp only [scopedStep] at hs
    cases hfr : st.frames with
    | nil => rw [hfr] at hs; cases hs
    | cons top rest =>
      rw [hfr] at hs; dsimp only [Bind.bind, Option.bind] at hs
      cases hr : removeEntry (.owned slot handle) top with
      | none => rw [hr] at hs; cases hs
      | some top' =>
        rw [hr] at hs; dsimp only [Bind.bind, Option.bind] at hs
        cases hst : step budget st.mem (.release slot handle) with
        | none => rw [hst] at hs; cases hs
        | some m' =>
          rw [hst] at hs; cases hs
          exact step_preserves_wellFormed budget st.mem m' (.release slot handle) hwf hst
  | transferToParent slot handle =>
    dsimp only [scopedStep] at hs
    cases hfr : st.frames with
    | nil => rw [hfr] at hs; cases hs
    | cons top rest =>
      cases rest with
      | nil => rw [hfr] at hs; cases hs
      | cons parent rest' =>
        rw [hfr] at hs; dsimp only [Bind.bind, Option.bind] at hs
        cases hr : removeEntry (.owned slot handle) top with
        | none => rw [hr] at hs; cases hs
        | some top' =>
          rw [hr] at hs; dsimp only [Bind.bind, Option.bind] at hs
          cases hst : step budget st.mem (.move slot handle) with
          | none => rw [hst] at hs; cases hs
          | some m' =>
            rw [hst] at hs; cases hs
            exact step_preserves_wellFormed budget st.mem m' (.move slot handle) hwf hst
  | transferOut slot handle =>
    dsimp only [scopedStep] at hs
    cases hfr : st.frames with
    | nil => rw [hfr] at hs; cases hs
    | cons top rest =>
      cases rest with
      | cons _ _ => rw [hfr] at hs; cases hs
      | nil =>
        rw [hfr] at hs; dsimp only [Bind.bind, Option.bind] at hs
        cases hr : removeEntry (.owned slot handle) top with
        | none => rw [hr] at hs; cases hs
        | some top' =>
          rw [hr] at hs; dsimp only [Bind.bind, Option.bind] at hs
          cases hst : step budget st.mem (.move slot handle) with
          | none => rw [hst] at hs; cases hs
          | some m' =>
            rw [hst] at hs; cases hs
            exact step_preserves_wellFormed budget st.mem m' (.move slot handle) hwf hst
  | returnBorrow slot handle =>
    dsimp only [scopedStep] at hs
    cases hfr : st.frames with
    | nil => rw [hfr] at hs; cases hs
    | cons top rest =>
      cases rest with
      | nil => rw [hfr] at hs; cases hs
      | cons parent rest' =>
        rw [hfr] at hs; dsimp only [Bind.bind, Option.bind] at hs
        cases ho : frameOwnsSlot top slot with
        | true => rw [ho] at hs; cases hs
        | false =>
          rw [ho] at hs
          cases hp : framesOwnSlot (parent :: rest') slot with
          | false => rw [hp] at hs; cases hs
          | true =>
            rw [hp] at hs
            cases hr : removeEntry (.borrow slot handle) top with
            | none => rw [hr] at hs; cases hs
            | some top' =>
              rw [hr] at hs; cases hs; exact hwf
  | exitScope =>
    dsimp only [scopedStep] at hs
    cases hfr : st.frames with
    | nil => rw [hfr] at hs; cases hs
    | cons top rest =>
      rw [hfr] at hs; dsimp only [Bind.bind, Option.bind] at hs
      cases hrun : run budget st.mem (unwindCommands top) with
      | none => rw [hrun] at hs; cases hs
      | some m' =>
        rw [hrun] at hs; dsimp only [Bind.bind, Option.bind] at hs
        cases rest with
        | nil =>
          cases hs
          exact unwind_preserves_wellFormed budget st.mem m' top hwf hrun
        | cons _ _ =>
          cases hs
          exact unwind_preserves_wellFormed budget st.mem m' top hwf hrun
  | earlyExit kind =>
    dsimp only [scopedStep] at hs
    cases hfr : st.frames with
    | nil => rw [hfr] at hs; cases hs
    | cons top rest =>
      rw [hfr] at hs; dsimp only [earlyExitAll, Bind.bind, Option.bind] at hs
      cases hrun : run budget st.mem (unwindAllCommands st.frames) with
      | none => rw [hrun] at hs; cases hs
      | some m' =>
        rw [hrun] at hs; cases hs
        exact run_preserves_wellFormed budget st.mem m' _ hwf hrun

/-- Multi-step `runScoped` preserves `WellFormed` from any well-formed state.

Topic: memory ownership scoped cleanup -/
theorem runScoped_preserves_wellFormed (budget : Nat) (st : ScopeState)
    (ops : List ScopedOp) (res : ScopeResult)
    (hwf : WellFormed st.mem)
    (hr : runScoped budget st ops = some res) :
    WellFormed (scopeResultMem res) := by
  induction ops generalizing st with
  | nil => cases hr; exact hwf
  | cons op rest ih =>
    unfold runScoped at hr
    cases hs : scopedStep budget st op with
    | none => rw [hs] at hr; cases hr
    | some mid =>
      rw [hs] at hr; dsimp at hr
      have hwfMid := scopedStep_preserves_wellFormed budget st op mid hwf hs
      cases mid with
      | active st' => exact ih st' hwfMid hr
      | exited kind mem xfer =>
        cases he : rest.isEmpty with
        | false => rw [he] at hr; cases hr
        | true => rw [he] at hr; cases hr; exact hwfMid

/-- Explicit negative theorem: attempting to return/escape a borrow of a slot
owned by the exiting scope frame is always rejected (borrow cannot outlive owner).

Topic: memory ownership scoped cleanup -/
theorem returnBorrow_rejects_local_owner (budget : Nat) (st : ScopeState)
    (top : List ScopeEntry) (rest : List (List ScopeEntry)) (slot handle : Nat)
    (hfr : st.frames = top :: rest)
    (howns : frameOwnsSlot top slot = true) :
    scopedStep budget st (.returnBorrow slot handle) = none := by
  unfold scopedStep
  rw [hfr]
  cases rest with
  | nil => rfl
  | cons parent rest' =>
    dsimp
    rw [howns]
    rfl

/-- Explicit negative theorem: attempting to return/escape a borrow out of the
outermost top-level scope frame is always rejected.

Topic: memory ownership scoped cleanup -/
theorem returnBorrow_rejects_outermost_escape (budget : Nat) (st : ScopeState)
    (top : List ScopeEntry) (slot handle : Nat)
    (hfr : st.frames = [top]) :
    scopedStep budget st (.returnBorrow slot handle) = none := by
  unfold scopedStep
  rw [hfr]

/-! ## Per-resource-class conservation accounting (`acquired = released + transferred_out + live_local`) -/

/-- Resource classes governed by `MEMORY_MODEL.md`.

Topic: memory ownership accounting -/
inductive ResourceClass where
  | buffer
  | file
  | socket
  | threadHandle
  | lock
  | device
  deriving DecidableEq

/-- Obligation disposition of a tracked resource acquisition on a path.

Topic: memory ownership accounting -/
inductive Disposition where
  | released
  | transferredOut
  | liveLocal
  deriving DecidableEq

/-- Resource-class ledger entry tracking class, payload byte size, and current
obligation disposition.

Topic: memory ownership accounting -/
structure ResourceRecord where
  rclass : ResourceClass
  bytes : Nat
  disp : Disposition
  deriving DecidableEq

/-- Count all records belonging to resource class `c`.

Topic: memory ownership accounting -/
def acquiredCount (c : ResourceClass) : List ResourceRecord → Nat
  | [] => 0
  | r :: rs => (if r.rclass == c then 1 else 0) + acquiredCount c rs

/-- Count records in class `c` with disposition `d`.

Topic: memory ownership accounting -/
def dispCount (c : ResourceClass) (d : Disposition) : List ResourceRecord → Nat
  | [] => 0
  | r :: rs => (if r.rclass == c && r.disp == d then 1 else 0) + dispCount c d rs

/-- Sum payload bytes of all acquired records in resource class `c`.

Topic: memory ownership accounting -/
def acquiredClassBytes (c : ResourceClass) : List ResourceRecord → Nat
  | [] => 0
  | r :: rs => (if r.rclass == c then r.bytes else 0) + acquiredClassBytes c rs

/-- Sum payload bytes of records in class `c` with disposition `d`.

Topic: memory ownership accounting -/
def dispClassBytes (c : ResourceClass) (d : Disposition) : List ResourceRecord → Nat
  | [] => 0
  | r :: rs => (if r.rclass == c && r.disp == d then r.bytes else 0) + dispClassBytes c d rs

/-- Per-class count conservation law from `MEMORY_MODEL.md`:
`acquired = released + transferred_out + live_local`.

Topic: memory ownership accounting -/
theorem class_count_ledger (c : ResourceClass) (rs : List ResourceRecord) :
    acquiredCount c rs =
      dispCount c .released rs + dispCount c .transferredOut rs + dispCount c .liveLocal rs := by
  induction rs with
  | nil => rfl
  | cons r tail ih =>
    unfold acquiredCount dispCount
    cases hc : (r.rclass == c) with
    | false =>
      dsimp
      rw [Nat.zero_add, Nat.zero_add, Nat.zero_add, Nat.zero_add]
      exact ih
    | true =>
      cases hd : r.disp with
      | released =>
        change 1 + acquiredCount c tail =
          ((1 + dispCount c .released tail) + (0 + dispCount c .transferredOut tail)) + (0 + dispCount c .liveLocal tail)
        rw [Nat.zero_add, Nat.zero_add, ih, Nat.add_assoc, Nat.add_assoc, ← Nat.add_assoc 1]
      | transferredOut =>
        change 1 + acquiredCount c tail =
          ((0 + dispCount c .released tail) + (1 + dispCount c .transferredOut tail)) + (0 + dispCount c .liveLocal tail)
        rw [Nat.zero_add, Nat.zero_add, ih]
        rw [← Nat.add_assoc, Nat.add_left_comm 1 (dispCount c .released tail) (dispCount c .transferredOut tail)]
      | liveLocal =>
        change 1 + acquiredCount c tail =
          ((0 + dispCount c .released tail) + (0 + dispCount c .transferredOut tail)) + (1 + dispCount c .liveLocal tail)
        rw [Nat.zero_add, Nat.zero_add, ih]
        exact Nat.add_left_comm 1 (dispCount c .released tail + dispCount c .transferredOut tail) (dispCount c .liveLocal tail)

/-- Per-class size-preserving byte conservation law from `MEMORY_MODEL.md`:
`acquired_bytes = released_bytes + transferred_out_bytes + live_local_bytes`.

Topic: memory ownership accounting -/
theorem class_bytes_ledger (c : ResourceClass) (rs : List ResourceRecord) :
    acquiredClassBytes c rs =
      dispClassBytes c .released rs + dispClassBytes c .transferredOut rs + dispClassBytes c .liveLocal rs := by
  induction rs with
  | nil => rfl
  | cons r tail ih =>
    unfold acquiredClassBytes dispClassBytes
    cases hc : (r.rclass == c) with
    | false =>
      dsimp
      rw [Nat.zero_add, Nat.zero_add, Nat.zero_add, Nat.zero_add]
      exact ih
    | true =>
      cases hd : r.disp with
      | released =>
        change r.bytes + acquiredClassBytes c tail =
          ((r.bytes + dispClassBytes c .released tail) + (0 + dispClassBytes c .transferredOut tail)) + (0 + dispClassBytes c .liveLocal tail)
        rw [Nat.zero_add, Nat.zero_add, ih, Nat.add_assoc, Nat.add_assoc, ← Nat.add_assoc r.bytes]
      | transferredOut =>
        change r.bytes + acquiredClassBytes c tail =
          ((0 + dispClassBytes c .released tail) + (r.bytes + dispClassBytes c .transferredOut tail)) + (0 + dispClassBytes c .liveLocal tail)
        rw [Nat.zero_add, Nat.zero_add, ih]
        rw [← Nat.add_assoc, Nat.add_left_comm r.bytes (dispClassBytes c .released tail) (dispClassBytes c .transferredOut tail)]
      | liveLocal =>
        change r.bytes + acquiredClassBytes c tail =
          ((0 + dispClassBytes c .released tail) + (0 + dispClassBytes c .transferredOut tail)) + (r.bytes + dispClassBytes c .liveLocal tail)
        rw [Nat.zero_add, Nat.zero_add, ih]
        exact Nat.add_left_comm r.bytes (dispClassBytes c .released tail + dispClassBytes c .transferredOut tail) (dispClassBytes c .liveLocal tail)

/-- When local live obligations for class `c` are empty on scope exit, all
acquired resources of class `c` are accounted for as released or transferred out.

Topic: memory ownership accounting -/
theorem class_scope_exit_accounting (c : ResourceClass) (rs : List ResourceRecord)
    (hcnt : dispCount c .liveLocal rs = 0)
    (hbyt : dispClassBytes c .liveLocal rs = 0) :
    acquiredCount c rs = dispCount c .released rs + dispCount c .transferredOut rs ∧
    acquiredClassBytes c rs = dispClassBytes c .released rs + dispClassBytes c .transferredOut rs := by
  constructor
  · rw [class_count_ledger c rs, hcnt, Nat.add_zero]
  · rw [class_bytes_ledger c rs, hbyt, Nat.add_zero]

/-- Transferring ownership via `.move` does NOT release the underlying slot:
the slot remains live (`clean t.slots = false`), `liveBytes` stays positive,
and `releasedBytes` does not increase.

Topic: memory ownership accounting -/
theorem transfer_does_not_release (s t : State) (i old : Nat)
    (hwf : WellFormed s) (hs : rawStep s (.move i old) = some t) :
    clean t.slots = false ∧
    0 < liveBytes t.slots ∧
    releasedBytes t.slots = releasedBytes s.slots := by
  have ⟨bytes, hk, ht⟩ := rawStep_move_some s t i old hs
  have hpos : 0 < bytes := (hwf.1 i _ hk).1
  have hlti : i < s.slots.length := lt_length_of_getElem?_some s.slots i _ hk
  have htSlot : t.slots[i]? = some ⟨bytes, .live s.next .free⟩ := by
    rw [ht]; exact getElem?_set_eq s.slots i _ hlti
  refine ⟨live_slot_not_clean t.slots i bytes s.next .free htSlot,
          live_slot_positive_liveBytes t.slots i bytes s.next .free hpos htSlot, ?_⟩
  rw [ht]
  exact releasedBytes_set_live_to_live s.slots i bytes old s.next .free .free hk

/-! ## Nested resource ownership hierarchy and strong-cycle rejection -/

/-- Directed strong-ownership edge recording that `parent` owns nested `child`.

Topic: memory ownership hierarchy -/
structure OwnershipEdge where
  child : Nat
  parent : Nat
  deriving DecidableEq

/-- Strict creation-rank discipline: a child slot may only be owned by an
strictly older parent slot (`parent < child`), forbidding strong ownership cycles.

Topic: memory ownership hierarchy -/
def RankOrdered (edges : List OwnershipEdge) : Prop :=
  ∀ e, e ∈ edges → e.parent < e.child

/-- Positive-length directed ownership path from `src` toward ancestors `dst`.

Topic: memory ownership hierarchy -/
inductive HasPath (edges : List OwnershipEdge) : Nat → Nat → Prop where
  | step {a b : Nat} : OwnershipEdge.mk a b ∈ edges → HasPath edges a b
  | trans {a b c : Nat} : OwnershipEdge.mk a b ∈ edges → HasPath edges b c → HasPath edges a c

/-- Checked child attachment into an ownership hierarchy: admits `parent < child`
and rejects any edge that could form a self-cycle or mutual ownership cycle.

Topic: memory ownership hierarchy -/
def attachChild (edges : List OwnershipEdge) (child parent : Nat) : Option (List OwnershipEdge) :=
  if parent < child then some (OwnershipEdge.mk child parent :: edges) else none

/-- Every positive-length path in a `RankOrdered` graph strictly decreases node rank.

Topic: memory ownership hierarchy -/
theorem rankOrdered_path_lt (edges : List OwnershipEdge) (ho : RankOrdered edges)
    {a b : Nat} (hp : HasPath edges a b) : b < a := by
  induction hp with
  | @step x y hmem => exact ho ⟨x, y⟩ hmem
  | @trans x y z hmem _ ih => exact Nat.lt_trans ih (ho ⟨x, y⟩ hmem)

/-- Acyclicity theorem: a `RankOrdered` ownership graph admits no strong
ownership cycle of any length (`¬ HasPath edges a a`).

Topic: memory ownership hierarchy -/
theorem rankOrdered_acyclic (edges : List OwnershipEdge) (ho : RankOrdered edges) (a : Nat) :
    ¬ HasPath edges a a := by
  intro hcyc
  exact Nat.lt_irrefl a (rankOrdered_path_lt edges ho hcyc)

/-- `attachChild` preserves `RankOrdered` and therefore preserves acyclicity.

Topic: memory ownership hierarchy -/
theorem attachChild_preserves_rankOrdered (edges edges' : List OwnershipEdge) (child parent : Nat)
    (ho : RankOrdered edges) (ha : attachChild edges child parent = some edges') :
    RankOrdered edges' := by
  unfold attachChild at ha
  split at ha
  next hlt =>
    cases ha
    intro e hm
    cases hm with
    | head => exact hlt
    | tail _ htail => exact ho e htail
  next => cases ha

/-- Self-ownership cycle `(a -> a)` is always rejected by `attachChild`.

Topic: memory ownership hierarchy -/
theorem attachChild_rejects_self_cycle (edges : List OwnershipEdge) (a : Nat) :
    attachChild edges a a = none := by
  unfold attachChild
  exact if_neg (Nat.lt_irrefl a)

/-- Mutual strong-ownership cycle `(child -> parent)` followed by `(parent -> child)`
is always rejected by `attachChild`.

Topic: memory ownership hierarchy -/
theorem attachChild_rejects_mutual_cycle (edges edges1 : List OwnershipEdge) (child parent : Nat)
    (h1 : attachChild edges child parent = some edges1) :
    attachChild edges1 parent child = none := by
  unfold attachChild at h1 ⊢
  split at h1
  next hlt =>
    exact if_neg (Nat.not_lt_of_ge (Nat.le_of_lt hlt))
  next => cases h1

/-! ## Concrete positive and negative acceptance fixtures -/

/-- Positive fixture: unique allocation, owner write/read, and clean release.

Topic: tests -/
theorem pos_unique_alloc_read_write_release :
    ∃ t,
      run 16 initial [.alloc 16, .write 0 0 0 8, .read 0 0 8 8, .release 0 0] = some t ∧
      clean t.slots = true ∧
      liveBytes t.slots = 0 ∧
      allocatedBytes t.slots = releasedBytes t.slots :=
  ⟨_, rfl, rfl, rfl, rfl⟩

/-- Positive fixture: ownership move to fresh owner token, write via new owner,
and clean release.

Topic: tests -/
theorem pos_move_lifecycle :
    ∃ t,
      run 32 initial [.alloc 32, .move 0 0, .write 0 1 0 32, .read 0 1 0 32, .release 0 1] = some t ∧
      clean t.slots = true ∧
      liveBytes t.slots = 0 :=
  ⟨_, rfl, rfl, rfl⟩

/-- Positive fixture: two concurrent shared borrows (with owner read), release
of both shared borrows, exclusive mutable borrow, write/read, end, and release.

Topic: tests -/
theorem pos_shared_and_exclusive_borrows :
    ∃ t,
      run 64 initial [
        .alloc 32,
        .borrowShared 0 0,
        .borrowShared 0 0,
        .read 0 0 0 16,
        .read 0 1 0 16,
        .read 0 2 16 16,
        .endBorrow 0 1,
        .endBorrow 0 2,
        .borrowMut 0 0,
        .write 0 3 0 32,
        .read 0 3 0 32,
        .endBorrow 0 3,
        .release 0 0
      ] = some t ∧
      clean t.slots = true ∧
      liveBytes t.slots = 0 :=
  ⟨_, rfl, rfl, rfl⟩

/-- Positive fixture: nested scopes where inner scope borrows an outer slot,
allocates a local slot, transfers a second inner slot to the parent scope,
and deterministically unwinds both inner and outer scopes to a clean state.

Topic: tests -/
theorem pos_nested_scope_and_parent_transfer :
    ∃ mem,
      runScoped 64 initialScope [
        .enterScope,
        .allocLocal 16,
        .enterScope,
        .borrowSharedLocal 0 0,
        .readLocal 0 1 0 16,
        .allocLocal 8,
        .allocLocal 12,
        .transferToParent 2 3,
        .exitScope,
        .writeLocal 0 0 0 16,
        .writeLocal 2 4 0 12,
        .exitScope
      ] = some (.exited .normal mem []) ∧
      clean mem.slots = true ∧
      liveBytes mem.slots = 0 ∧
      allocatedBytes mem.slots = releasedBytes mem.slots :=
  ⟨_, rfl, rfl, rfl, rfl⟩

/-- Positive fixture: early-exit failure inside a nested scope with active
borrows and multiple live resources deterministically unwinds all frames to a
clean zero-live-byte state.

Topic: tests -/
theorem pos_early_exit_failure_cleanup :
    ∃ mem,
      runScoped 64 initialScope [
        .enterScope,
        .allocLocal 16,
        .enterScope,
        .borrowSharedLocal 0 0,
        .allocLocal 24,
        .borrowMutLocal 1 2,
        .writeLocal 1 3 0 24,
        .earlyExit .failure
      ] = some (.exited .failure mem []) ∧
      clean mem.slots = true ∧
      liveBytes mem.slots = 0 ∧
      allocatedBytes mem.slots = releasedBytes mem.slots :=
  ⟨_, rfl, rfl, rfl, rfl⟩

/-- Positive fixture: inner scope safely returns a borrow of an outer-owned
slot to the parent scope, where the parent deterministically ends the borrow
before releasing the owner.

Topic: tests -/
theorem pos_return_outer_borrow_to_parent :
    ∃ mem,
      runScoped 64 initialScope [
        .enterScope,
        .allocLocal 16,
        .enterScope,
        .borrowSharedLocal 0 0,
        .readLocal 0 1 0 16,
        .returnBorrow 0 1,
        .exitScope,
        .readLocal 0 1 0 8,
        .exitScope
      ] = some (.exited .normal mem []) ∧
      clean mem.slots = true ∧
      liveBytes mem.slots = 0 :=
  ⟨_, rfl, rfl, rfl⟩

/-- Positive fixture: explicit transfer-out records the surviving transferred
owner separately while locally owned obligations still clean up deterministically,
preserving per-class conservation accounting (`acquired = released + transferredOut + liveLocal`).

Topic: tests -/
theorem pos_transfer_out_accounting :
    ∃ mem,
      runScoped 64 initialScope [
        .enterScope,
        .allocLocal 16,
        .allocLocal 24,
        .transferOut 1 1,
        .exitScope
      ] = some (.exited .normal mem [(1, 2)]) ∧
      releasedBytes mem.slots = 16 ∧
      liveBytes mem.slots = 24 ∧
      allocatedBytes mem.slots = 40 :=
  ⟨_, rfl, rfl, rfl, rfl⟩

/-- Positive fixture: checked allocation via `tryAlloc` and alignment via `checkedAlignUp`.

Topic: tests -/
theorem pos_checked_alloc_and_align :
    checkedAlignUp 13 8 = some 16 ∧
    (∃ t, tryAlloc 64 true 4 8 initial = .ok t 0 0 ∧ liveBytes t.slots = 32) :=
  ⟨rfl, ⟨_, rfl, rfl⟩⟩

/-- Negative fixture: use-after-move read through stale owner handle is rejected.

Topic: tests -/
theorem neg_use_after_move_read :
    run 16 initial [.alloc 8, .move 0 0, .read 0 0 0 4] = none := rfl

/-- Negative fixture: use-after-move write through stale owner handle is rejected.

Topic: tests -/
theorem neg_use_after_move_write :
    run 16 initial [.alloc 8, .move 0 0, .write 0 0 0 4] = none := rfl

/-- Negative fixture: use-after-move release through stale owner handle is rejected.

Topic: tests -/
theorem neg_use_after_move_release :
    run 16 initial [.alloc 8, .move 0 0, .release 0 0] = none := rfl

/-- Negative fixture: use-after-release read is rejected.

Topic: tests -/
theorem neg_use_after_release :
    run 16 initial [.alloc 8, .release 0 0, .read 0 0 0 1] = none := rfl

/-- Negative fixture: reallocating after release does not revive the old handle.

Topic: tests -/
theorem neg_realloc_does_not_revive_old_handle :
    run 16 initial [.alloc 8, .release 0 0, .alloc 8, .read 0 0 0 1] = none := rfl

/-- Negative fixture: aliased mutable borrow on an exclusively borrowed slot is rejected.

Topic: tests -/
theorem neg_aliased_mut_borrow :
    run 16 initial [.alloc 8, .borrowMut 0 0, .borrowMut 0 0] = none := rfl

/-- Negative fixture: creating a mutable borrow while a shared borrow is active is rejected.

Topic: tests -/
theorem neg_shared_then_mut_borrow :
    run 16 initial [.alloc 8, .borrowShared 0 0, .borrowMut 0 0] = none := rfl

/-- Negative fixture: creating a shared borrow while a mutable borrow is active is rejected.

Topic: tests -/
theorem neg_mut_then_shared_borrow :
    run 16 initial [.alloc 8, .borrowMut 0 0, .borrowShared 0 0] = none := rfl

/-- Negative fixture: releasing an owner while a borrow is still active (borrow
outliving owner) is rejected.

Topic: tests -/
theorem neg_borrow_outlives_release :
    run 16 initial [.alloc 8, .borrowShared 0 0, .release 0 0] = none := rfl

/-- Negative fixture: moving an owner while a borrow is still active is rejected.

Topic: tests -/
theorem neg_borrow_outlives_move :
    run 16 initial [.alloc 8, .borrowMut 0 0, .move 0 0] = none := rfl

/-- Negative fixture: attempting to escape/return a borrow of a locally owned
slot across a lexical scope boundary is rejected.

Topic: tests -/
theorem neg_borrow_escape_from_scope :
    runScoped 32 initialScope [
      .enterScope,
      .enterScope,
      .allocLocal 8,
      .borrowSharedLocal 0 0,
      .returnBorrow 0 1
    ] = none := rfl

/-- Negative fixture: attempting to escape a borrow out of the outermost scope
is rejected.

Topic: tests -/
theorem neg_borrow_escape_outermost :
    runScoped 32 initialScope [
      .enterScope,
      .allocLocal 8,
      .borrowSharedLocal 0 0,
      .returnBorrow 0 1
    ] = none := rfl

/-- Negative fixture: double cleanup (releasing the same slot twice) is rejected.

Topic: tests -/
theorem neg_double_release :
    run 16 initial [.alloc 8, .release 0 0, .release 0 0] = none := rfl

/-- Negative fixture: double cleanup in a scoped frame (`releaseLocal` twice) is rejected.

Topic: tests -/
theorem neg_double_release_scoped :
    runScoped 16 initialScope [
      .enterScope,
      .allocLocal 8,
      .releaseLocal 0 0,
      .releaseLocal 0 0
    ] = none := rfl

/-- Negative fixture: double cleanup of an exclusive borrow (`endBorrow` twice) is rejected.

Topic: tests -/
theorem neg_double_endBorrow :
    run 16 initial [.alloc 8, .borrowMut 0 0, .endBorrow 0 1, .endBorrow 0 1] = none := rfl

/-- Negative fixture: omitted cleanup leaves `clean = false` and nonzero `liveBytes`.

Topic: tests -/
theorem neg_omitted_cleanup_leaked :
    ∃ t,
      run 16 initial [.alloc 8] = some t ∧
      clean t.slots = false ∧
      liveBytes t.slots = 8 :=
  ⟨_, rfl, rfl, rfl⟩

/-- Negative fixture: abandoning a nested scope on a failure path without
unwinding leaves unreleased live obligations (`clean = false`, `liveBytes = 40`).

Topic: tests -/
theorem neg_unaccounted_failure_path_leaked :
    ∃ st,
      runScoped 64 initialScope [
        .enterScope,
        .allocLocal 16,
        .enterScope,
        .allocLocal 24
      ] = some (.active st) ∧
      clean st.mem.slots = false ∧
      liveBytes st.mem.slots = 40 :=
  ⟨_, rfl, rfl, rfl⟩

/-- Negative fixture: allocation exceeding the live payload budget is rejected.

Topic: tests -/
theorem neg_budget_exceeded_alloc :
    tryAlloc 8 true 1 9 initial = .err .budgetExceeded initial := rfl

/-- Negative fixture: exiting a trace with a moved but unreleased slot still
fails clean closure (`clean = false`, `liveBytes > 0`).

Topic: tests -/
theorem neg_unaccounted_transfer_not_clean :
    ∃ t,
      run 16 initial [.alloc 8, .move 0 0] = some t ∧
      clean t.slots = false ∧
      liveBytes t.slots = 8 ∧
      releasedBytes t.slots = 0 :=
  ⟨_, rfl, rfl, rfl, rfl⟩

/-- Negative fixture: writing through a shared borrow token is rejected.

Topic: tests -/
theorem neg_write_through_shared_borrow :
    run 16 initial [.alloc 8, .borrowShared 0 0, .write 0 1 0 1] = none := rfl

/-- Negative fixture: owner writing while a shared borrow is active is rejected.

Topic: tests -/
theorem neg_owner_write_during_shared_borrow :
    run 16 initial [.alloc 8, .borrowShared 0 0, .write 0 0 0 1] = none := rfl

/-- Negative fixture: owner reading while an exclusive borrow is active is rejected.

Topic: tests -/
theorem neg_owner_read_during_exclusive_borrow :
    run 16 initial [.alloc 8, .borrowMut 0 0, .read 0 0 0 1] = none := rfl

/-- Negative fixture: borrow token attempting to forge release of owner slot is rejected.

Topic: tests -/
theorem neg_borrow_forges_release :
    run 16 initial [.alloc 8, .borrowShared 0 0, .release 0 1] = none := rfl

/-- Negative fixture: out-of-bounds read is rejected.

Topic: tests -/
theorem neg_out_of_bounds_read :
    run 16 initial [.alloc 8, .read 0 0 7 2] = none := rfl

/-- Negative fixture: zero-width write is rejected.

Topic: tests -/
theorem neg_zero_width_write :
    run 16 initial [.alloc 8, .write 0 0 0 0] = none := rfl

/-- Negative fixture: 64-bit integer overflow in allocation size calculation is rejected.

Topic: tests -/
theorem neg_size_overflow_alloc :
    tryAlloc u64Limit true 4294967296 4294967296 initial = .err .sizeOverflow initial := rfl

/-- Negative fixture: overflow-sized offset in read access is rejected without wrapping.

Topic: tests -/
theorem neg_offset_overflow_read :
    run u64Limit initial [.alloc 8, .read 0 0 18446744073709551615 2] = none := rfl

/-- Negative fixture: self-ownership cycle is rejected.

Topic: tests -/
theorem neg_self_cycle_rejected :
    attachChild [] 0 0 = none := rfl

/-- Negative fixture: mutual strong ownership cycle (`0 -> 1` and `1 -> 0`) is rejected.

Topic: tests -/
theorem neg_mutual_cycle_rejected :
    (do let g1 ← attachChild [] 1 0; attachChild g1 0 1) = none := rfl

/-- Composition law for `run`: executing concatenated command lists equals
running the prefix and continuing from the resulting state.

Topic: memory ownership control-flow cleanup -/
theorem run_append (budget : Nat) (s : State) (xs ys : List Command) :
    run budget s (xs ++ ys) =
      match run budget s xs with
      | none => none
      | some mid => run budget mid ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons cmd rest ih =>
    change (Option.bind (step budget s cmd) (fun next => run budget next (rest ++ ys))) =
      match Option.bind (step budget s cmd) (fun next => run budget next rest) with
      | none => none
      | some mid => run budget mid ys
    cases hs : step budget s cmd with
    | none => rfl
    | some next => exact ih next

/-- Conditional branching execution over `NiyamMemory.Command` traces: selects
`thenCmds` when `cond = true` and `elseCmds` when `cond = false`.

Topic: memory ownership control-flow cleanup -/
def runBranch (budget : Nat) (s : State) (cond : Bool)
    (thenCmds elseCmds : List Command) : Option State :=
  if cond then run budget s thenCmds else run budget s elseCmds

/-- Deterministic conditional branch cleanup: if both branches succeed from a
well-formed, within-budget state and terminate with `clean = true`, then
`runBranch` succeeds for every Boolean condition with `WellFormed`, prefix
budget preservation, zero live bytes, and exact byte conservation.

Topic: memory ownership control-flow cleanup -/
theorem branch_cleanup_deterministic (budget : Nat) (s tThen tElse : State)
    (cond : Bool) (thenCmds elseCmds : List Command)
    (hwf : WellFormed s) (hb : liveBytes s.slots ≤ budget)
    (ht : run budget s thenCmds = some tThen) (hct : clean tThen.slots = true)
    (he : run budget s elseCmds = some tElse) (hce : clean tElse.slots = true) :
    ∃ t, runBranch budget s cond thenCmds elseCmds = some t ∧
      WellFormed t ∧
      boundedTrace budget s (if cond then thenCmds else elseCmds) ∧
      clean t.slots = true ∧
      liveBytes t.slots = 0 ∧
      allocatedBytes t.slots = releasedBytes t.slots := by
  cases cond with
  | true =>
    exact ⟨tThen, ht, run_preserves_wellFormed budget s tThen thenCmds hwf ht,
      run_bounded budget s tThen thenCmds hb ht, hct,
      clean_live_zero tThen.slots hct, clean_accounted tThen.slots hct⟩
  | false =>
    exact ⟨tElse, he, run_preserves_wellFormed budget s tElse elseCmds hwf he,
      run_bounded budget s tElse elseCmds hb he, hce,
      clean_live_zero tElse.slots hce, clean_accounted tElse.slots hce⟩

/-- Bounded repeated execution of a loop-body command sequence `k` times,
failing closed if any iteration violates ownership, borrowing, bounds, or budget.

Topic: memory ownership control-flow cleanup -/
def runRepeat (budget : Nat) (body : List Command) : Nat → State → Option State
  | 0, s => some s
  | k + 1, s =>
    match run budget s body with
    | none => none
    | some next => runRepeat budget body k next

/-- Deterministic bounded-loop cleanup: if every iteration body preserves clean
well-formed bounded states, then repeating it any finite `k` times succeeds,
preserves `WellFormed`, stays within `budget`, and leaves `clean = true` with
zero live bytes and exact byte accounting.

Topic: memory ownership control-flow cleanup -/
theorem repeat_cleanup_deterministic (budget : Nat) (body : List Command)
    (hstep : ∀ s, WellFormed s → liveBytes s.slots ≤ budget → clean s.slots = true →
      ∃ t, run budget s body = some t ∧ clean t.slots = true) :
    ∀ k s, WellFormed s → liveBytes s.slots ≤ budget → clean s.slots = true →
      ∃ t, runRepeat budget body k s = some t ∧
        WellFormed t ∧ liveBytes t.slots ≤ budget ∧
        clean t.slots = true ∧ liveBytes t.slots = 0 ∧
        allocatedBytes t.slots = releasedBytes t.slots := by
  intro k
  induction k with
  | zero =>
    intro s hwf hb hc
    exact ⟨s, rfl, hwf, hb, hc, clean_live_zero s.slots hc, clean_accounted s.slots hc⟩
  | succ k ih =>
    intro s hwf hb hc
    obtain ⟨mid, hrun, hcm⟩ := hstep s hwf hb hc
    have hwfMid : WellFormed mid := run_preserves_wellFormed budget s mid body hwf hrun
    have hzeroMid : liveBytes mid.slots = 0 := clean_live_zero mid.slots hcm
    have hbMid : liveBytes mid.slots ≤ budget := hzeroMid.symm ▸ Nat.zero_le budget
    obtain ⟨fin, hrep, hwfFin, hbFin, hcFin, hzFin, haFin⟩ := ih mid hwfMid hbMid hcm
    refine ⟨fin, ?_, hwfFin, hbFin, hcFin, hzFin, haFin⟩
    change (match run budget s body with | none => none | some next => runRepeat budget body k next) = some fin
    rw [hrun]
    exact hrep

/-- Negative fixture: asymmetric conditional cleanup where the `then` branch
releases both mappings while the `else` branch leaks the second mapping fails
the clean-exit predicate with positive live bytes.

Topic: tests -/
theorem neg_asymmetric_branch_leaked :
    ∃ s, run 32 initial [.alloc 8, .alloc 8] = some s ∧
      (∃ tThen, runBranch 32 s true [.release 1 1, .release 0 0] [.release 0 0] = some tThen ∧
        clean tThen.slots = true) ∧
      (∃ tElse, runBranch 32 s false [.release 1 1, .release 0 0] [.release 0 0] = some tElse ∧
        clean tElse.slots = false ∧ 0 < liveBytes tElse.slots) := by
  exact ⟨⟨[⟨8, .live 0 .free⟩, ⟨8, .live 1 .free⟩], 2⟩, rfl,
    ⟨⟨[⟨8, .dead⟩, ⟨8, .dead⟩], 2⟩, rfl, rfl⟩,
    ⟨⟨[⟨8, .dead⟩, ⟨8, .live 1 .free⟩], 2⟩, rfl, rfl, by decide⟩⟩

/-- Negative fixture: a loop body that allocates without releasing leaks live
bytes on every iteration and is never clean after positive iterations.

Topic: tests -/
theorem neg_loop_iteration_leak :
    ∃ t, runRepeat 32 [.alloc 8] 2 initial = some t ∧
      clean t.slots = false ∧ liveBytes t.slots = 16 := by
  exact ⟨⟨[⟨8, .live 0 .free⟩, ⟨8, .live 1 .free⟩], 2⟩, rfl, rfl, rfl⟩

#print axioms run_append
#print axioms branch_cleanup_deterministic
#print axioms repeat_cleanup_deterministic
#print axioms neg_asymmetric_branch_leaked
#print axioms neg_loop_iteration_leak
#print axioms length_set
#print axioms getElem?_set_eq
#print axioms getElem?_set_ne
#print axioms getElem?_append_left
#print axioms getElem?_append_right_singleton
#print axioms getElem?_none_of_ge
#print axioms lt_length_of_getElem?_some
#print axioms nat_eq_of_beq
#print axioms nat_beq_self
#print axioms length_append_eq
#print axioms map_append_eq
#print axioms borrowMode_eq_free_of_beq
#print axioms mem_of_contains_eq_true
#print axioms contains_eq_true_of_mem
#print axioms mem_of_mem_filter
#print axioms not_mem_filter_neq
#print axioms isEmpty_eq_false_ne_nil
#print axioms noDup_filter
#print axioms liveBytes_append
#print axioms releasedBytes_append
#print axioms allocatedBytes_append
#print axioms liveBytes_set_live_to_live
#print axioms releasedBytes_set_live_to_live
#print axioms allocatedBytes_set_same_bytes
#print axioms liveBytes_set_live_to_dead
#print axioms releasedBytes_set_live_to_dead
#print axioms clean_of_all_dead
#print axioms live_slot_not_clean
#print axioms live_slot_positive_liveBytes
#print axioms rawStep_alloc_some
#print axioms rawStep_move_some
#print axioms rawStep_borrowShared_some
#print axioms rawStep_borrowMut_some
#print axioms rawStep_endBorrow_some
#print axioms rawStep_read_some
#print axioms rawStep_write_some
#print axioms rawStep_release_some
#print axioms rawStep_deterministic
#print axioms step_deterministic
#print axioms run_deterministic
#print axioms rawStep_next_le
#print axioms rawStep_slots_length_le
#print axioms rawStep_dead_stays_dead
#print axioms rawStep_of_step
#print axioms run_dead_stays_dead
#print axioms slotWellFormed_mono
#print axioms wellFormed_initial
#print axioms wellFormed_token_lt
#print axioms wellFormed_set_slot
#print axioms rawStep_preserves_wellFormed
#print axioms step_preserves_wellFormed
#print axioms run_preserves_wellFormed
#print axioms unique_owner_per_token
#print axioms borrow_not_owner
#print axioms exclusive_id_ne_owner
#print axioms borrow_not_any_owner
#print axioms alloc_lifecycle_and_accounting
#print axioms move_transfers_and_revokes
#print axioms dead_slot_rejects_ops
#print axioms release_consumes_once
#print axioms release_within_budget
#print axioms endBorrow_preserves_accounting
#print axioms endBorrow_within_budget
#print axioms shared_allows_owner_and_borrower_read
#print axioms shared_blocks_write_step
#print axioms exclusive_grants_sole_permission
#print axioms exclusive_blocks_owner_access
#print axioms borrowShared_rejects_exclusive
#print axioms borrowMut_rejects_shared
#print axioms borrowMut_rejects_exclusive
#print axioms active_borrow_blocks_move_and_release
#print axioms borrow_cannot_move_or_release
#print axioms endBorrow_exclusive_rejects_double_end
#print axioms endBorrow_shared_rejects_double_end
#print axioms invalid_bounds_rejected
#print axioms checkedAllocSize_sound
#print axioms checkedAllocSize_overflow_rejected
#print axioms checkedAlignUp_sound
#print axioms tryAlloc_err_preserves_state
#print axioms tryAlloc_ok_sound
#print axioms tryAlloc_overflow_rejected
#print axioms tryAlloc_unavailable_rejected
#print axioms unwind_preserves_wellFormed
#print axioms unwind_preserves_budget_and_nonincreasing
#print axioms cleanupStep_live_source
#print axioms unwind_cleans_covered
#print axioms unwindAllCommands_eq_flatten
#print axioms earlyExit_cleans_all_local_obligations
#print axioms earlyExit_deterministic
#print axioms scopedStep_preserves_wellFormed
#print axioms runScoped_preserves_wellFormed
#print axioms returnBorrow_rejects_local_owner
#print axioms returnBorrow_rejects_outermost_escape
#print axioms class_count_ledger
#print axioms class_bytes_ledger
#print axioms class_scope_exit_accounting
#print axioms transfer_does_not_release
#print axioms rankOrdered_path_lt
#print axioms rankOrdered_acyclic
#print axioms attachChild_preserves_rankOrdered
#print axioms attachChild_rejects_self_cycle
#print axioms attachChild_rejects_mutual_cycle
#print axioms pos_unique_alloc_read_write_release
#print axioms pos_move_lifecycle
#print axioms pos_shared_and_exclusive_borrows
#print axioms pos_nested_scope_and_parent_transfer
#print axioms pos_early_exit_failure_cleanup
#print axioms pos_return_outer_borrow_to_parent
#print axioms pos_transfer_out_accounting
#print axioms pos_checked_alloc_and_align
#print axioms neg_use_after_move_read
#print axioms neg_use_after_move_write
#print axioms neg_use_after_move_release
#print axioms neg_use_after_release
#print axioms neg_realloc_does_not_revive_old_handle
#print axioms neg_aliased_mut_borrow
#print axioms neg_shared_then_mut_borrow
#print axioms neg_mut_then_shared_borrow
#print axioms neg_borrow_outlives_release
#print axioms neg_borrow_outlives_move
#print axioms neg_borrow_escape_from_scope
#print axioms neg_borrow_escape_outermost
#print axioms neg_double_release
#print axioms neg_double_release_scoped
#print axioms neg_double_endBorrow
#print axioms neg_omitted_cleanup_leaked
#print axioms neg_unaccounted_failure_path_leaked
#print axioms neg_budget_exceeded_alloc
#print axioms neg_unaccounted_transfer_not_clean
#print axioms neg_write_through_shared_borrow
#print axioms neg_owner_write_during_shared_borrow
#print axioms neg_owner_read_during_exclusive_borrow
#print axioms neg_borrow_forges_release
#print axioms neg_out_of_bounds_read
#print axioms neg_zero_width_write
#print axioms neg_size_overflow_alloc
#print axioms neg_offset_overflow_read
#print axioms neg_self_cycle_rejected
#print axioms neg_mutual_cycle_rejected
end NiyamMemory
