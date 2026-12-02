import Std

namespace NestedCactus

/-- Both placements put the private label strictly inside its interval.
The three differences are the same, with the first two exchanged. -/
theorem private_label_differences (left right gap : Int)
    (hPositive : 0 < gap) (hFits : gap < right - left) :
    left < left + gap ∧ left + gap < right ∧
      left < right - gap ∧ right - gap < right ∧
      (left + gap) - left = gap ∧ right - (right - gap) = gap ∧
      right - (left + gap) = (right - gap) - left := by
  omega

/-- Shared right-placement bound in the orders 4m and 4m+1.
The parameter offset is zero or three in those constructions. -/
theorem initial_right_bound (m offset j left : Int)
    (hSteps : 0 ≤ left ∧ 2 * left ≤ j)
    (hSwitch : 3 * m < left + (4 * m - 2 * j)) :
    8 * m + offset ≤ 8 * m + offset + j + left ∧
      8 * m + offset + j + left ≤ 9 * m + offset - 1 := by
  omega

/-- The bulk right placements stay in their band for the O'Keefe profile. -/
theorem hooked_bulk_right (m j left c : Int)
    (hNonneg : 0 ≤ j ∧ 0 ≤ left) (hSlope : 3 * left ≤ 2 * j + 3)
    (hConstant : 2 ≤ c ∧ c ≤ 5)
    (hSwitch : 16 * m < 5 * (left + (4 * m + c - 2 * j))) :
    8 * m + 2 ≤ 8 * m + 7 - c + j + left ∧
      8 * m + 7 - c + j + left ≤ 9 * m + 15 := by
  omega

/-- The two exceptional labels and the later endpoint bands stay separated.
The assumed interval for the early shift is wider than needed by the proof. -/
theorem hooked_exception_separation (m left : Int)
    (hOrder : 100 ≤ m)
    (hEarly : 4 * m - 12 ≤ 3 * left ∧ 3 * left ≤ 4 * m + 12) :
    16 * m < 5 * (left + 2 * m + 1) ∧
      left + 6 * m + 3 < 8 * m + 2 ∧
      9 * m + 15 < left + 8 * m + 3 ∧
      left + 8 * m + 4 < left + 9 * m + 4 := by
  omega

/-- The rightmost repetition in the order 4m+3 construction stays above
the first-run private labels. Integer division gives the stated ceiling. -/
theorem hooked_last_endpoint (m : Int) (hOrder : 9 ≤ m) :
    10 * m + 9 < 11 * m + 7 - (2 * m + 2) / 3 := by
  omega

/-- If every endpoint run has at most cap moves, the number of runs bounds
the move count. For a nested cactus these runs give the cut vertices. -/
theorem run_count (runs : List Nat) (cap : Nat)
    (hRuns : ∀ len ∈ runs, len ≤ cap) :
    runs.sum ≤ cap * runs.length := by
  induction runs with
  | nil => simp
  | cons first rest ih =>
      have hFirst := hRuns first (by simp)
      have hRest := ih (fun len hMem => hRuns len (by simp [hMem]))
      simpa [Nat.mul_succ, Nat.add_comm] using Nat.add_le_add hFirst hRest

end NestedCactus
