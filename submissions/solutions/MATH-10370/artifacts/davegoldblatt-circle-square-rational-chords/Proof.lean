import Mathlib

namespace RationalCircle
theorem chord_squared (a b c d : ℚ) (h : a^2+b^2=1) (g : c^2+d^2=1) :
    ((a^2-b^2)-(c^2-d^2))^2+(2*a*b-2*c*d)^2=4*(b*c-a*d)^2 := by
  have hh : a^2+b^2-(c^2+d^2)=0 := by linarith
  linear_combination (a^2+b^2-(c^2+d^2))*hh
theorem stereographic_unit (t : ℚ) :
    ((1-t^2)/(1+t^2))^2+(2*t/(1+t^2))^2=1 := by
  have h : 1+t^2 ≠ 0 := by positivity
  field_simp
  ring
end RationalCircle
