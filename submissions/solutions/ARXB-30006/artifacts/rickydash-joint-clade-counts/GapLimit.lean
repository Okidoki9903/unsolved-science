import Std

namespace GapLimit

/-- Pascal coefficients written as integers for alternating inclusion-exclusion. -/
def choose : Nat → Nat → Int
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, k+1 => choose n k + choose n (k+1)

def truncatedSum (n : Nat) : Nat → Int
  | 0 => 1
  | k+1 => truncatedSum n k + (-1 : Int)^(k+1) * choose n (k+1)

theorem choose_nonneg (n k : Nat) : 0 ≤ choose n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [choose]
  | succ n ih =>
    cases k with
    | zero => simp [choose]
    | succ k =>
      simp only [choose]
      have h := ih k
      have g := ih (k+1)
      omega

/-- When there is at least one hole, the truncated alternating sum has
exactly the sign of its truncation order. -/
theorem alternating_identity (n k : Nat) :
    truncatedSum (n+1) k = (-1 : Int)^k * choose n k := by
  induction k with
  | zero =>
    cases n <;> simp [truncatedSum, choose]
  | succ k ih =>
    simp only [truncatedSum, choose, ih, Int.pow_succ]
    grind

theorem fourth_and_fifth (n : Nat) :
    truncatedSum (n+1) 5 ≤ 0 ∧ 0 ≤ truncatedSum (n+1) 4 := by
  rw [alternating_identity, alternating_identity]
  have h := choose_nonneg n 5
  have g := choose_nonneg n 4
  change (-1 : Int) * choose n 5 ≤ 0 ∧ 0 ≤ (1 : Int) * choose n 4
  omega

#print axioms fourth_and_fifth

end GapLimit
