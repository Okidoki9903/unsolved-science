import Std

namespace DiversityCorrection

structure Split where
  weight : Rat
  left : Rat
  right : Rat

def weighted (f : Split → Rat) : List Split → Rat
  | [] => 0
  | x :: xs => x.weight * f x + weighted f xs

/-- Expansion before applying the parent mean recurrence. The two residuals may be signed. -/
theorem expand_children (xs : List Split) (t : Rat) :
    weighted (fun x => (1+x.left*t)*(1+x.right*t)) xs =
      weighted (fun _ => 1) xs + weighted (fun x => x.left+x.right) xs * t +
      weighted (fun x => x.left*x.right) xs * t^2 := by
  induction xs with
  | nil => simp only [weighted]; grind
  | cons x xs ih =>
    simp only [weighted]
    rw [ih]
    grind

/-- With total split mass one and the correct parent mean, only the quadratic
sibling term survives in the compensated generating function. -/
theorem sibling_remainder (xs : List Split) (parent t : Rat)
    (mass : weighted (fun _ => 1) xs = 1)
    (means : weighted (fun x => x.left+x.right) xs = parent) :
    weighted (fun x => (1+x.left*t)*(1+x.right*t)) xs - (1+parent*t) =
      weighted (fun x => x.left*x.right) xs * t^2 := by
  rw [expand_children, mass, means]
  grind

#print axioms sibling_remainder

end DiversityCorrection
