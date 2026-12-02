import Mathlib

namespace OddPellCoefficients
def oddPower (a b : ℤ) : ℕ → ℤ × ℤ
  | 0 => (a,b)
  | n+1 =>
    let q := oddPower a b n
    (q.1*(a^2+2*b^2)+2*q.2*(2*a*b),q.1*(2*a*b)+q.2*(a^2+2*b^2))
theorem divides_constant (a b : ℤ) (n : ℕ) : a ∣ (oddPower a b n).1 := by
  induction n with
  | zero => exact dvd_refl _
  | succ n ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨v*(a^2+2*b^2)+4*(oddPower a b n).2*b, ?_⟩
    change (oddPower a b n).1*(a^2+2*b^2)+2*(oddPower a b n).2*(2*a*b)=_
    rw [hv]
    ring
end OddPellCoefficients
