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

/-- The final attachment for the pure order-4m snake uses the free label
between the last two late labels and a label in the gap below the right endpoints. -/
theorem pure_zero_terminal (m precedingGap : Int)
    (hOrder : 3 ≤ m) (hGap : 5 ≤ precedingGap) :
    4 * m + 2 < 4 * m + 3 ∧ 4 * m + 3 < 4 * m - 1 + precedingGap ∧
      9 * m + 1 < 9 * m + 3 ∧ 9 * m + 3 < 10 * m + 1 := by
  omega

/-- The right labels in the reflected Bang construction lie below
the least right endpoint for the proved analytic range. -/
theorem pure_one_right (m e left right gap : Int)
    (hOrder : 5 ≤ m) (hParityShift : 0 ≤ e ∧ e ≤ 1)
    (hSum : left + right ≤ 12 * m + 5)
    (hPlacement : 3 * m + e - 1 ≤ left + gap) :
    right - gap < 10 * m + 2 + e := by
  omega

/-- Each right private chosen in row family D for order 4m+2 lies
strictly inside the gap between the two sets of right endpoints. -/
theorem pure_two_middle_band (m e i : Int)
    (hOrder : 7 ≤ m) (hRow : m ≤ i ∧ i ≤ 2 * m - 1) :
    9 * m + 5 + e < 8 * m + 4 + e + i + i / 2 ∧
      8 * m + 4 + e + i + i / 2 < 11 * m + 5 + e := by
  omega

/-- The early label flipped to free the late attachment at order 4s-1
lands strictly between the two high labels reserved at the end. -/
theorem pure_three_flipped_right (s i : Int)
    (hOrder : 3 ≤ s) (hCollision : 2 * i - i / 2 = 2 * s - 2) :
    9 * s - 2 < 8 * s - 1 + i + i / 2 ∧
      8 * s - 1 + i + i / 2 < 10 * s - 2 := by
  omega

/-- For the prescribed degree-six order-4m+1 profiles, the early
right private lies strictly below the last right endpoint. -/
theorem prescribed_one_right_separation (m a b d : Int)
    (hOrder : 50 ≤ m) (hLeftMoves : m - 3 ≤ 3 * a)
    (hRightMoves : 3 * b ≤ 4 * m) (hPlacement : 2 * d + a ≤ 2 * m + 2) :
    8 * m + 4 + d - a < 10 * m + 2 - b := by
  omega

/-- The altered late endpoints at order 4m+2 stay in their separated bands
after duplicating one endpoint move for the prescribed joint. -/
theorem joint_two_tail_separation (m e : Int)
    (hOrder : 7 ≤ m) (hParityShift : 0 ≤ e ∧ e ≤ 1) :
    2 * m + e + 1 < 2 * m + 3 ∧ 9 * m + 5 + e < 10 * m := by
  omega

end NestedCactus
