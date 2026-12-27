import Std

namespace TernaryTune

-- Abstract candidate: encoded bytes and measured score. Feature filtering
-- and stable tie-breaking are trusted implementation details.
structure Candidate where
  bytes : Nat
  score : Nat
  deriving DecidableEq

def eligible (cap : Nat) (c : Candidate) : Prop := cap = 0 ∨ c.bytes ≤ cap
instance (cap : Nat) (c : Candidate) : Decidable (eligible cap c) :=
  inferInstanceAs (Decidable (cap = 0 ∨ c.bytes ≤ cap))

def pick (a b : Candidate) : Candidate :=
  if a.score ≤ b.score then a else b

theorem pick_member (a b : Candidate) : pick a b = a ∨ pick a b = b := by
  unfold pick
  split <;> simp

theorem pick_eligible (cap : Nat) (a b : Candidate)
    (ha : eligible cap a) (hb : eligible cap b) : eligible cap (pick a b) := by
  rcases pick_member a b with h | h <;> rw [h] <;> assumption

theorem pick_score_left (a b : Candidate) : (pick a b).score ≤ a.score := by
  unfold pick
  split
  · exact Nat.le_refl _
  · omega

theorem pick_score_right (a b : Candidate) : (pick a b).score ≤ b.score := by
  unfold pick
  split
  · assumption
  · exact Nat.le_refl _

def best (cap : Nat) : List Candidate → Option Candidate
  | [] => none
  | c :: cs =>
    if eligible cap c then
      match best cap cs with
      | none => some c
      | some b => some (pick c b)
    else best cap cs

theorem best_eligible (cap : Nat) (cs : List Candidate) (b : Candidate)
    (h : best cap cs = some b) : eligible cap b := by
  induction cs generalizing b with
  | nil => simp [best] at h
  | cons c cs ih =>
    simp only [best] at h
    split at h
    next hc =>
      split at h
      next he => simp at h; subst b; exact hc
      next d he => simp at h; subst b; exact pick_eligible cap c d hc (ih d he)
    next _ => exact ih b h

theorem none_ineligible (cap : Nat) (cs : List Candidate) (c : Candidate)
    (h : best cap cs = none) (hm : c ∈ cs) : ¬ eligible cap c := by
  induction cs with
  | nil => simp at hm
  | cons a cs ih =>
    simp only [best] at h
    simp only [List.mem_cons] at hm
    split at h
    · split at h <;> contradiction
    next ha =>
      rcases hm with rfl | hm
      · exact ha
      · exact ih h hm

theorem best_min (cap : Nat) (cs : List Candidate) (b c : Candidate)
    (h : best cap cs = some b) (hm : c ∈ cs) (hc : eligible cap c) :
    b.score ≤ c.score := by
  induction cs generalizing b with
  | nil => simp at hm
  | cons a cs ih =>
    simp only [best] at h
    simp only [List.mem_cons] at hm
    split at h
    next ha =>
      split at h
      next he =>
        simp at h; subst b
        rcases hm with rfl | hm
        · exact Nat.le_refl _
        · exact False.elim (none_ineligible cap cs c he hm hc)
      next d he =>
        simp at h; subst b
        rcases hm with rfl | hm
        · exact pick_score_left c d
        · exact Nat.le_trans (pick_score_right a d) (ih d he hm)
    next ha =>
      rcases hm with rfl | hm
      · contradiction
      · exact ih b h hm

#print axioms pick_member
#print axioms pick_eligible
#print axioms pick_score_left
#print axioms pick_score_right
#print axioms best_eligible
#print axioms none_ineligible
#print axioms best_min
end TernaryTune
