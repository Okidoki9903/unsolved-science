import Std

namespace MultiplicityFractions

structure TreeValue where
  mass : Rat
  diversity : Rat
  fraction : Rat

def integrate (f : TreeValue → Rat) : List TreeValue → Rat
  | [] => 0
  | x :: xs => x.mass * f x + integrate f xs

/-- Centering the diversity weight gives the numerator of the sampling bias. -/
theorem diversity_weight_bias (xs : List TreeValue) (mean : Rat) :
    integrate (fun x => (x.diversity - mean) * x.fraction) xs =
       integrate (fun x => x.diversity * x.fraction) xs -
       mean * integrate (fun x => x.fraction) xs := by
  induction xs with
  | nil =>
    simp only [integrate]
    grind
  | cons x xs ih =>
    simp only [integrate]
    rw [ih]
    grind

/-- The common linear coefficient cancels. A quarter remains at second order
in the relative doubleton fraction, before changing logarithmic scale. -/
theorem doubleton_second_order (a b t : Rat) :
    (1 + a*t + b*t^2) * (1 + t^2/4) -
       (1 + a*t + (b + 1/4)*t^2) = (a*t^3 + b*t^4)/4 := by
  grind

#print axioms diversity_weight_bias
#print axioms doubleton_second_order

end MultiplicityFractions
