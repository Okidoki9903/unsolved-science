import Std

namespace CactusOrbits

/-- Congruence in the slot calculation, with the multiple as a witness. -/
def Congruent (g a b : Int) : Prop := ∃ q : Int, a-b = g*q

theorem sameLow (g z x y W V i j : Int)
    (hW : W=g*i) (hV : V=g*j) (h : z+x+W=z+y+V) :
    Congruent g x y := by
  refine ⟨j-i, ?_⟩
  rw [Int.mul_sub]
  omega

theorem sameHigh (g H z x y U V i j : Int)
    (hU : U=g*i) (hV : V=g*j) (h : H+U-z-x=H+V-z-y) :
    Congruent g x y := by
  refine ⟨i-j, ?_⟩
  rw [Int.mul_sub]
  omega

/-- Opposite placements can meet only in complementary slot classes. -/
theorem opposite (g ell A z H x y U W a b u w : Int)
    (hg : g=2*ell+1) (hA : A=ell+g*a) (hz : z=ell+g*b)
    (hU : U=g*u) (hW : W=g*w) (hH : H=z+2*(z-A))
    (collision : z+W+x=H+U-z-y) :
    Congruent g y (ell+1-x) := by
  refine ⟨b-a-a+u-w-1, ?_⟩
  simp only [Int.mul_add, Int.mul_sub, Int.mul_one]
  omega

theorem lowRange (z H m x W : Int) (hH : H=z+2*m)
    (hW : 0≤W) (hx : 1≤x ∧ x≤2*m-W) : z<z+W+x ∧ z+W+x≤H := by
  constructor <;> omega

theorem highRange (z H m x U lowMax : Int) (hH : H=z+2*m)
    (hU : lowMax<U ∧ U≤z) (hx : 1≤x ∧ x≤2*m) :
    lowMax<H+U-z-x ∧ H+U-z-x≤H := by
  constructor <;> omega

theorem terminalCannotCollide (m K x y : Int) (hK : K≤m)
    (hx : m<x) (hy : 1≤y) : x+y≠K := by omega

end CactusOrbits
