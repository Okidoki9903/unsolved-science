import Std

namespace RepeatTail

theorem successive_nonneg (z : Int) : 0 ≤ z*(z-1) := by
  by_cases h : 1 ≤ z
  · exact Int.mul_nonneg (by omega) (by omega)
  · have h1 : 0 ≤ -z := by omega
    have h2 : 0 ≤ -(z-1) := by omega
    have hh := Int.mul_nonneg h1 h2
    grind

def hit (w : Nat) : Int := if w = 0 then 0 else 1

theorem integer_envelope (w : Nat) (h : Int) :
    2*h*(w : Int) - (w : Int)*((w : Int)-1) ≤ h*(h+1)*hit w := by
  by_cases hw : w = 0
  · simp [hw, hit]
  · have hh := successive_nonneg ((w : Int)-h)
    simp [hit,hw]
    grind

def first : List Nat → Int
  | [] => 0
  | w::tail => (w : Int) + first tail

def twiceSecond : List Nat → Int
  | [] => 0
  | w::tail => (w : Int)*((w : Int)-1) + twiceSecond tail

def hits : List Nat → Int
  | [] => 0
  | w::tail => hit w + hits tail

/-- Clearing a common denominator represents a finite rational law as a finite list. -/
theorem finite_two_moment_bound (ws : List Nat) (h : Int) :
    2*h*first ws - twiceSecond ws ≤ h*(h+1)*hits ws := by
  induction ws with
  | nil => simp [first,twiceSecond,hits]
  | cons w tail ih =>
    have hp := integer_envelope w h
    simp only [first,twiceSecond,hits]
    grind

theorem finite_first_moment_bound (ws : List Nat) : hits ws ≤ first ws := by
  induction ws with
  | nil => simp [first,hits]
  | cons w tail ih =>
    cases w with
    | zero => simpa [first,hits,hit] using ih
    | succ k =>
      simp only [first,hits,hit, Nat.succ_ne_zero, ite_false]
      omega

/-- The identity E[choose(N,2)^2] = E[choose(N,2)+6 choose(N,3)+6 choose(N,4)]
    with denominators cleared, pointwise in N. -/
theorem factorial_square (n : Int) :
    6*(n*(n-1))^2 = 12*n*(n-1) + 24*n*(n-1)*(n-2) + 6*n*(n-1)*(n-2)*(n-3) := by
  grind

theorem consecutive_bound_difference (h m b : Int) :
    h*((h+1)*m-b) - (h+2)*(h*m-b) = 2*b - h*m := by
  grind

end RepeatTail
