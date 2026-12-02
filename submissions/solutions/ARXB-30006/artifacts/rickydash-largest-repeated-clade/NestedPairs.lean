import Std

namespace NestedPairs

/-- An equal pair of nonleaf shape occurrences has an interval of minimal thresholds.
Multiplicity allows the sum to group identical shapes. -/
structure Span where
  child : Nat
  parent : Nat
  copies : Nat
  proper : child < parent

def active (m : Nat) (s : Span) : Nat :=
  if s.child < m ∧ m ≤ s.parent then s.copies else 0

def atParent (m : Nat) (s : Span) : Nat := if s.parent = m then s.copies else 0
def atChild (m : Nat) (s : Span) : Nat := if s.child = m then s.copies else 0

theorem single_balance (m : Nat) (s : Span) :
    active m s + atChild m s = active (m+1) s + atParent m s := by
  have h := s.proper
  unfold active atChild atParent
  split <;> split <;> split <;> split <;> omega

/-- Exact conservation of equal pairs when the threshold crosses a single size. -/
theorem pair_balance (m : Nat) (spans : List Span) :
    (spans.map (active m)).sum + (spans.map (atChild m)).sum =
    (spans.map (active (m+1))).sum + (spans.map (atParent m)).sum := by
  induction spans with
  | nil => rfl
  | cons s xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hs := single_balance m s
    omega

#print axioms pair_balance

end NestedPairs
