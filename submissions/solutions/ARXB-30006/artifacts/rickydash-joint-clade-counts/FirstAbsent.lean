import Std

namespace FirstAbsent

/-- Base expansion of the product from the two high and low limbs. -/
theorem expand_limbs (u a b c d : Nat) :
    (a*u+b)*(c*u+d) = (a*c)*(u*u) + (a*d+b*c)*u + b*d := by
  simp only [Nat.add_mul, Nat.mul_add]
  ac_rfl

/-- Exact carry identity for the base used by verify_first_absent.py. -/
theorem carry (a b c : Nat) :
    (a*1152921504606846976 + b*1073741824 + c) / 1152921504606846976 =
    a + (b + c / 1073741824) / 1073741824 := by
  omega

theorem product_floor (x y : Nat) :
    let u := 1073741824
    let a := x / u
    let b := x % u
    let c := y / u
    let d := y % u
    x*y / 1152921504606846976 = a*c + (a*d+b*c + b*d/u)/u := by
  dsimp
  have hx : (x/1073741824)*1073741824+x%1073741824 = x := by
    rw [Nat.mul_comm (x/1073741824)]
    exact Nat.div_add_mod _ _
  have hy : (y/1073741824)*1073741824+y%1073741824 = y := by
    rw [Nat.mul_comm (y/1073741824)]
    exact Nat.div_add_mod _ _
  have h := expand_limbs 1073741824 (x/1073741824) (x%1073741824)
    (y/1073741824) (y%1073741824)
  rw [hx,hy] at h
  rw [h]
  exact carry _ _ _

#print axioms product_floor

end FirstAbsent
