import Mathlib

namespace SquareProgression
def classes : List ℕ := [0,1,4,9,16,25,33,36]
def possible (x : ℕ) : Bool := classes.contains (x%48)
theorem all_squares : (List.range 48).all (fun x => possible (x*x)) = true := by decide
theorem all_gaps : (List.range 48).all (fun d =>
    (List.range 48).all (fun a => !(possible a && possible (a+d) && possible (a+2*d)) ||
      d == 0 || d == 24)) = true := by decide
theorem residue_square (x : ℕ) : x*x%48=(x%48*(x%48))%48 := Nat.mul_mod x x 48
end SquareProgression
