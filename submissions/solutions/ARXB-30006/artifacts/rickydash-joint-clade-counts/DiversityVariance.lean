import Std

namespace DiversityVariance

inductive Tree where
  | leaf : Tree
  | node : Tree → Tree → Tree
  deriving Repr

open Tree

def leaves : Tree → Nat
  | leaf => 1
  | node l r => leaves l + leaves r

def hasSize (j : Nat) : Tree → Prop
  | leaf => False
  | node l r => leaves l + leaves r = j ∨ hasSize j l ∨ hasSize j r

def pairSide (t : Tree) := node (node leaf leaf) t
def chainSide (t : Tree) := node leaf (node leaf t)

theorem size_bound {j : Nat} (t : Tree) (h : hasSize j t) : j ≤ leaves t := by
  induction t with
  | leaf => exact False.elim h
  | node l r il ir =>
    change leaves l + leaves r = j ∨ hasSize j l ∨ hasSize j r at h
    change j ≤ leaves l + leaves r
    rcases h with h | h | h
    · omega
    · have := il h
      omega
    · have := ir h
      omega

/-- A change from a cherry to two successive leaves can introduce only the
intermediate size, away from size two. -/
theorem switch_support (t : Tree) (j : Nat) (away : j ≠ 2) :
    hasSize j (chainSide t) ↔ hasSize j (pairSide t) ∨ j = leaves t + 1 := by
  simp [pairSide, chainSide, hasSize, leaves]
  grind

/-- Both choices retain the same root size. -/
theorem equal_mass (t : Tree) : leaves (pairSide t) = leaves (chainSide t) := by
  change (1 + 1) + leaves t = 1 + (1 + leaves t)
  omega

theorem local_absence (t : Tree) (h : 2 < leaves t) :
    ¬ hasSize (leaves t + 1) (pairSide t) ∧ hasSize (leaves t + 1) (chainSide t) := by
  have below : ¬ hasSize (leaves t + 1) t := by
    intro hs
    have := size_bound t hs
    omega
  simp [pairSide, chainSide, hasSize, leaves, below]
  grind

#print axioms local_absence
#print axioms switch_support

end DiversityVariance
