-- Append to ExecutionGraph.lean (shared partition/rank model).
-- Abstract fork/join row semantics; not verification of Rust/OS/ISA.
namespace TernaryParallel
open NiyamExecutionGraph

def edge (workers a b : Nat) : Prop :=
  (a = 0 ∧ 0 < b ∧ b ≤ workers) ∨
  (0 < a ∧ a ≤ workers ∧ b = workers+1)

theorem fork_join_ranked (workers : Nat) : Ranked id (edge workers) := by
  intro a b h
  rcases h with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩
  · subst a; exact h2
  · subst b; exact Nat.lt_succ_of_le h2

theorem fork_join_acyclic (workers a : Nat) : ¬ Path (edge workers) a a :=
  ranked_acyclic id (edge workers) (fork_join_ranked workers) a

theorem row_cover (rows workers x : Nat) (hw : 0 < workers) (hx : x < rows) :
    ∃ i, i < workers ∧ boundary 0 rows workers i ≤ x ∧
      x < boundary 0 rows workers (i+1) := by
  exact partition_cover 0 rows workers x hw (Nat.zero_le x) (by simpa using hx)

theorem row_unique (rows workers i j x : Nat) (hw : 0 < workers)
    (hi1 : boundary 0 rows workers i ≤ x)
    (hi2 : x < boundary 0 rows workers (i+1))
    (hj1 : boundary 0 rows workers j ≤ x)
    (hj2 : x < boundary 0 rows workers (j+1)) : i=j := by
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact False.elim (Nat.not_lt_of_ge hj1 (partition_disjoint 0 rows workers i j x hw h hi2))
  · exact h
  · exact False.elim (Nat.not_lt_of_ge hi1 (partition_disjoint 0 rows workers j i x hw h hj2))

-- Prefix offsets model cumulative sizes of validated compressed rows.
def offset (size : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => offset size n + size n

theorem offset_mono (size : Nat → Nat) (a b : Nat) (h : a ≤ b) :
    offset size a ≤ offset size b := by
  induction b with
  | zero => have e : a=0 := Nat.eq_zero_of_le_zero h; subst a; exact Nat.le_refl _
  | succ b ih =>
    by_cases h' : a ≤ b
    · exact Nat.le_trans (ih h') (Nat.le_add_right _ _)
    · have e : a=b+1 := Nat.le_antisymm h (Nat.succ_le_of_lt (Nat.lt_of_not_ge h'))
      subst a; exact Nat.le_refl _

theorem byte_disjoint (size : Nat → Nat) (rows workers i j x : Nat)
    (hw : 0 < workers) (hij : i < j)
    (hx : x < offset size (boundary 0 rows workers (i+1))) :
    x < offset size (boundary 0 rows workers j) :=
  Nat.lt_of_lt_of_le hx (offset_mono size _ _ (boundary_monotone 0 rows workers _ _ hw hij))

def writeRange (lo hi : Nat) (f old : Nat → Int) (x : Nat) : Int :=
  if lo ≤ x ∧ x < hi then f x else old x

theorem writes_commute (lo hi lo2 hi2 : Nat) (h : hi ≤ lo2)
    (f g old : Nat → Int) (x : Nat) :
    writeRange lo hi f (writeRange lo2 hi2 g old) x =
    writeRange lo2 hi2 g (writeRange lo hi f old) x := by
  unfold writeRange
  by_cases h1 : lo ≤ x ∧ x < hi
  · have h2 : ¬ (lo2 ≤ x ∧ x < hi2) := fun h2 => Nat.not_lt_of_ge (Nat.le_trans h h2.1) h1.2
    simp [h1,h2]
  · simp [h1]

-- A join that has finished every shard and satisfies its local exact
-- row contract is pointwise equal to the single-worker result.
theorem joined_exact (rows workers : Nat) (hw : 0 < workers)
    (f joined : Nat → Int)
    (localExact : ∀ i, i < workers → ∀ x,
      boundary 0 rows workers i ≤ x → x < boundary 0 rows workers (i+1) →
      joined x = f x)
    (x : Nat) (hx : x < rows) : joined x = f x := by
  obtain ⟨i,hi,hlo,hhi⟩ := row_cover rows workers x hw hx
  exact localExact i hi x hlo hhi

theorem bounded_partition_multiply (rows workers : Nat)
    (hr : rows ≤ 8192) (hw : workers ≤ 64) : rows*workers ≤ 524288 :=
  Nat.mul_le_mul hr hw

#print axioms fork_join_ranked
#print axioms fork_join_acyclic
#print axioms row_cover
#print axioms row_unique
#print axioms offset_mono
#print axioms byte_disjoint
#print axioms writes_commute
#print axioms joined_exact
#print axioms bounded_partition_multiply
end TernaryParallel
