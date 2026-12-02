import Std

namespace CoverageSmoothing

/-- Forward differences of a rational sequence. -/
def slope (f : Nat → Rat) (m : Nat) : Rat := f (m + 1) - f m

def blockSum (f : Nat → Rat) (start : Nat) : Nat → Rat
  | 0 => 0
  | d + 1 => blockSum f start d + f (start + d)

theorem sum_differences (f : Nat → Rat) (a d : Nat) :
    blockSum (slope f) a d = f (a + d) - f a := by
  induction d with
  | zero => simp [blockSum]; grind
  | succ d ih =>
    simp only [blockSum, ih, slope, Nat.add_succ]
    grind

theorem slope_from_curvatures (f : Nat → Rat) (a d : Nat) :
    slope f (a + d) = slope f a + blockSum (slope (slope f)) a d := by
  rw [sum_differences]
  grind

/-- The linear term uses the initial slope. The remainder sums its changes. -/
theorem discrete_taylor (f : Nat → Rat) (a d : Nat) :
    f (a + d) = f a + blockSum (fun _ => slope f a) a d
      + blockSum (fun i => blockSum (slope (slope f)) a i) 0 d := by
  induction d with
  | zero => simp [blockSum]; grind
  | succ d ih =>
    have h := slope_from_curvatures f a d
    have step : f (a + d + 1) = f (a + d) + slope f (a + d) := by
      unfold slope
      grind
    simp only [Nat.add_succ, blockSum, Nat.zero_add]
    grind

end CoverageSmoothing
