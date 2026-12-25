import Std

namespace RealizedProfile

def signSquare : List Rat → Rat → Rat
  | [], s => s^2
  | x :: xs, s => (signSquare xs (s+x) + signSquare xs (s-x))/2

def squareSum : List Rat → Rat
  | [] => 0
  | x :: xs => x^2 + squareSum xs

/-- Mean squared signed projection, with a deterministic starting offset. -/
theorem signed_projection (xs : List Rat) (s : Rat) :
    signSquare xs s = s^2 + squareSum xs := by
  induction xs generalizing s with
  | nil =>
    simp only [signSquare, squareSum]
    grind
  | cons x xs ih =>
    simp only [signSquare, squareSum, ih]
    grind

def heavy (u : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if u < x then 1 else 0) + heavy u xs

/-- Among the larger clade sizes, each highly occupied size uses at least u
occurrences from their total count. -/
theorem high_multiplicity_cost (u : Nat) (counts : List Nat) :
    u * heavy u counts ≤ counts.sum := by
  induction counts with
  | nil => simp [heavy]
  | cons x xs ih =>
    by_cases h : u < x
    · simp [heavy, h, Nat.mul_add]
      omega
    · simp [heavy, h]
      omega

#print axioms signed_projection
#print axioms high_multiplicity_cost

end RealizedProfile
