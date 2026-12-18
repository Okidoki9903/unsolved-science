import Mathlib

namespace DifferenceSetFiber
theorem vanishing_parameters {F : Type*} [Field F] (k l : F)
    (horder : k - l = 0) (hcount : k * (k-1) = -l) : k=0 ∧ l=0 := by
  have he : k=l := sub_eq_zero.mp horder
  subst l
  have hk : k*k=0 := by linear_combination hcount
  exact ⟨(mul_eq_zero.mp hk).elim id id,(mul_eq_zero.mp hk).elim id id⟩
end DifferenceSetFiber
