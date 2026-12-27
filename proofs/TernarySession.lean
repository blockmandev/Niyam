import Std

namespace TernarySession

-- Abstract coordinator: sent counts dispatched token epochs, completed
-- counts epochs in which every row shard returned, emitted counts outputs.
structure State where
  sent : Nat
  completed : Nat
  emitted : Nat

def invariant (s : State) : Prop :=
  s.emitted ≤ s.completed ∧ s.completed ≤ s.sent ∧ s.sent ≤ s.emitted + 1

inductive Step : State → State → Prop
  | dispatch (s : State) (h : s.sent = s.emitted) :
      Step s { s with sent := s.sent + 1 }
  | join (s : State) (h : s.completed < s.sent) :
      Step s { s with completed := s.completed + 1 }
  | emit (s : State) (h : s.emitted < s.completed) :
      Step s { s with emitted := s.emitted + 1 }

theorem initial : invariant ⟨0,0,0⟩ :=
  ⟨Nat.le_refl 0, Nat.le_refl 0, Nat.zero_le 1⟩

theorem preserves (s t : State) (hs : invariant s) (step : Step s t) :
    invariant t := by
  rcases hs with ⟨h1,h2,h3⟩
  cases step with
  | dispatch h =>
    exact ⟨h1, Nat.le_trans h2 (Nat.le_succ _),
      Nat.le_of_eq (congrArg (fun n => n+1) h)⟩
  | join h =>
    exact ⟨Nat.le_trans h1 (Nat.le_succ _), Nat.succ_le_of_lt h, h3⟩
  | emit h =>
    exact ⟨Nat.succ_le_of_lt h, h2, Nat.le_trans h3 (Nat.le_succ _)⟩

inductive Trace : State → State → Prop
  | refl (s : State) : Trace s s
  | next {s t u : State} : Trace s t → Step t u → Trace s u

theorem trace_preserves (s t : State) (hs : invariant s) (h : Trace s t) :
    invariant t := by
  induction h with
  | refl => exact hs
  | next _ step ih => exact preserves _ _ ih step

theorem one_in_flight (s : State) (h : invariant s) : s.sent - s.emitted ≤ 1 := by
  rcases h with ⟨_,_,h3⟩
  exact Nat.sub_le_iff_le_add.mpr (Nat.le_trans h3 (Nat.le_of_eq (Nat.add_comm _ _)))

theorem next_dispatch_after_join (s : State) (h : invariant s)
    (ready : s.sent = s.emitted) : s.completed = s.emitted := by
  rcases h with ⟨h1,h2,_⟩
  exact Nat.le_antisymm (ready ▸ h2) h1

-- Immediately before emission, the completed epoch is exactly the
-- next token, not an older or later token.
theorem emit_next (s : State) (h : invariant s)
    (ready : s.emitted < s.completed) :
    s.completed = s.emitted + 1 ∧ s.sent = s.completed := by
  rcases h with ⟨h1,h2,h3⟩
  have lo : s.emitted + 1 ≤ s.completed := Nat.succ_le_of_lt ready
  have eq : s.completed = s.emitted + 1 := Nat.le_antisymm (Nat.le_trans h2 h3) lo
  exact ⟨eq, Nat.le_antisymm (eq ▸ h3) h2⟩
  
-- The coordinator cannot move backwards or emit a later token first.
theorem step_emitted_monotone (s t : State) (h : Step s t) :
    s.emitted ≤ t.emitted := by
  cases h with
  | dispatch _ => exact Nat.le_refl _
  | join _ => exact Nat.le_refl _
  | emit _ => exact Nat.le_succ _

theorem trace_emitted_monotone (s t : State) (h : Trace s t) :
    s.emitted ≤ t.emitted := by
  induction h with
  | refl => exact Nat.le_refl _
  | next _ step ih => exact Nat.le_trans ih (step_emitted_monotone _ _ step)

#print axioms initial
#print axioms preserves
#print axioms trace_preserves
#print axioms one_in_flight
#print axioms next_dispatch_after_join
#print axioms emit_next
#print axioms step_emitted_monotone
#print axioms trace_emitted_monotone
end TernarySession
