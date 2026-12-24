import Mathlib

namespace DirectedWalkCount
def total : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | n+2 => 2*total (n+1)+total n
def tails : ℕ → ℕ × ℕ
  | 0 => (1,0)
  | n+1 => let q := tails n; (q.1+q.2, 2*q.1+q.2)
theorem categories (n : ℕ) :
    (tails n).1 + (tails n).2 = total n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h₀ h₁ =>
    change ((tails (n+1)).1+(tails (n+1)).2)+(2*(tails (n+1)).1+(tails (n+1)).2) =
      2*total (n+1)+total n
    have ht : (tails (n+1)).1 = (tails n).1+(tails n).2 := rfl
    omega
end DirectedWalkCount
