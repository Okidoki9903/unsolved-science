import Mathlib

namespace BinomialCriticalPoint
theorem secant (A B h : ℂ) (d : ℕ) (hd : 2 ≤ d)
    (hc : (d:ℂ)*A*h^(d-1) = -B) :
    (d:ℂ)*(A*h^d+B*h) = ((d:ℂ)-1)*(B*h) := by
  have he : d = (d-1)+1 := by omega
  have hpow : h^d = h^(d-1)*h := by conv_lhs => rw [he, pow_succ]
  rw [hpow]
  linear_combination h*hc
end BinomialCriticalPoint
