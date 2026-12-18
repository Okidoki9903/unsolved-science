import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An exact binary64 residual cycle for steepest descent

This file formalizes the zero-initial-iterate example for Problem 2.15 of
Amsel et al., *Linear Systems and Eigenvalue Problems: Open Questions from
a Simons Workshop* (https://arxiv.org/html/2602.05394v3#S2.SS6).

The MathProofs write-up uses A = diag(1, 2⁻⁶⁰), x₀ = 0 and b = (1, 1).
The recursively updated residual is autonomous, since the search direction
in steepest descent is the residual itself. The file specifies separate
binary64 rounding for its scalar operations and proves the run is defined
and has squared residual norm 2 at every iteration.

Earlier Lean work formalizes a related cycle with a different initial
iterate. See https://github.com/math-experiments/finite-precision-krylov-lean
(commit de02758b90e91f413af916fe909845cf9202d082).
-/

namespace SimonsProblem215

/-- The finite rational values of binary64, with the two signed zeros identified.
Normals have up to 53 significand bits and quantum exponents from −1074 to 971.
The same representation at exponent −1074 includes the subnormals. -/
def Binary64Finite (x : ℚ) : Prop :=
  ∃ m e : ℤ, -(2 ^ 53 : ℤ) < m ∧ m < 2 ^ 53 ∧
    -1074 ≤ e ∧ e ≤ 971 ∧ x = (m : ℚ) * (2 : ℚ) ^ e

/-- Every binary64 rounding in the residual computation has a strictly nearest
finite value, so the ties-to-even rule always selects that value. -/
def ClosestBinary64 (x y : ℚ) : Prop :=
  Binary64Finite y ∧
    ∀ z, Binary64Finite z → z ≠ y → |x - y| < |x - z|

theorem roundsExact {x : ℚ} (hx : Binary64Finite x) : ClosestBinary64 x x := by
  refine ⟨hx, ?_⟩
  intro z _ hne
  simpa only [sub_self, abs_zero] using
    (abs_pos.mpr (sub_ne_zero.mpr hne.symm) : 0 < |x - z|)

theorem roundingUnique {x y z : ℚ} (hy : ClosestBinary64 x y)
    (hz : ClosestBinary64 x z) : y = z := by
  by_contra hne
  exact (not_lt_of_gt (hz.2 y hy.1 hne)) (hy.2 z hz.1 (Ne.symm hne))

theorem finiteZero : Binary64Finite 0 :=
  ⟨0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem finiteOne : Binary64Finite 1 :=
  ⟨1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem finiteNegOne : Binary64Finite (-1) :=
  ⟨-1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem finiteTwo : Binary64Finite 2 :=
  ⟨2, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem finiteNegTwo : Binary64Finite (-2) :=
  ⟨-2, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem finiteSmall : Binary64Finite ((2 : ℚ) ^ (-60 : ℤ)) :=
  ⟨1, -60, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩

theorem finiteTwiceSmall : Binary64Finite ((2 : ℚ) ^ (-59 : ℤ)) :=
  ⟨1, -59, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩

private theorem distanceFromOne {y : ℚ} (hfinite : Binary64Finite y)
    (hne : y ≠ 1) : 1 / (2 : ℚ) ^ 53 ≤ |y - 1| := by
  obtain ⟨m, e, _, hm, _, _, hy⟩ := hfinite
  have hp : 0 < (2 : ℚ) ^ 53 := by positivity
  by_cases he : -53 ≤ e
  · let k := (e + 53).toNat
    have hk : e + 53 = (k : ℤ) :=
      (Int.toNat_of_nonneg (by omega : 0 ≤ e + 53)).symm
    have hgrid : y * (2 : ℚ) ^ 53 = ((m * (2 : ℤ) ^ k : ℤ) : ℚ) := by
      calc
        y * (2 : ℚ) ^ 53 = (m : ℚ) * ((2 : ℚ) ^ e * (2 : ℚ) ^ (53 : ℤ)) := by
          rw [hy, zpow_ofNat]
          ring
        _ = (m : ℚ) * (2 : ℚ) ^ (e + 53) := by
          rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
        _ = ((m * (2 : ℤ) ^ k : ℤ) : ℚ) := by
          rw [hk, zpow_natCast]
          push_cast
          rfl
    have hdiff : m * (2 : ℤ) ^ k - (2 : ℤ) ^ 53 ≠ 0 := by
      intro hzero
      have heq : m * (2 : ℤ) ^ k = (2 : ℤ) ^ 53 := sub_eq_zero.mp hzero
      have hcast : ((m * (2 : ℤ) ^ k : ℤ) : ℚ) = (2 : ℚ) ^ 53 := by
        exact_mod_cast heq
      apply hne
      apply mul_right_cancel₀ (ne_of_gt hp)
      rw [hgrid, hcast, one_mul]
    have hdist : (1 : ℚ) ≤ |y * (2 : ℚ) ^ 53 - (2 : ℚ) ^ 53| := by
      rw [hgrid]
      exact_mod_cast Int.one_le_abs hdiff
    have hfactor : y * (2 : ℚ) ^ 53 - (2 : ℚ) ^ 53 = (y - 1) * (2 : ℚ) ^ 53 := by ring
    rw [hfactor, abs_mul, abs_of_pos hp] at hdist
    exact (div_le_iff₀ hp).2 hdist
  · have hm' : (m : ℚ) < (2 : ℚ) ^ 53 := by exact_mod_cast hm
    have hsmall : y < 1 / 2 := calc
      y = (m : ℚ) * (2 : ℚ) ^ e := hy
      _ < (2 : ℚ) ^ 53 * (2 : ℚ) ^ e :=
        mul_lt_mul_of_pos_right hm' (zpow_pos (by norm_num) _)
      _ ≤ (2 : ℚ) ^ 53 * (2 : ℚ) ^ (-54 : ℤ) :=
        mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) (by omega))
          (le_of_lt hp)
      _ = 1 / 2 := by norm_num
    rw [abs_of_neg (by linarith : y - 1 < 0)]
    have hg : (1 : ℚ) / (2 : ℚ) ^ 53 ≤ 1 / 2 := by norm_num
    linarith

private theorem roundsNearOne {x : ℚ} (hx : 2 * |x - 1| < 1 / (2 : ℚ) ^ 53) :
    ClosestBinary64 x 1 := by
  refine ⟨finiteOne, ?_⟩
  intro z hz hne
  have hdist := distanceFromOne hz hne
  have htriangle : |z - 1| ≤ |x - z| + |x - 1| := calc
    |z - 1| = |(z - x) + (x - 1)| := by rw [sub_add_sub_cancel]
    _ ≤ |z - x| + |x - 1| := abs_add_le _ _
    _ = |x - z| + |x - 1| := by rw [abs_sub_comm z x]
  linarith

theorem roundsDen : ClosestBinary64 (1 + (2 : ℚ) ^ (-60 : ℤ)) 1 :=
  roundsNearOne (by norm_num)

theorem roundsSecond : ClosestBinary64 (1 - (2 : ℚ) ^ (-59 : ℤ)) 1 :=
  roundsNearOne (by norm_num)

/-- Greatest finite magnitude in binary64. The evaluator below operates only on
exact results within the finite range and with a unique nearest value. -/
def binary64MaxFinite : ℚ := ((2 : ℚ) ^ 53 - 1) * (2 : ℚ) ^ 971

private theorem four_le_binary64MaxFinite : (4 : ℚ) ≤ binary64MaxFinite := by
  have hsig : (1 : ℚ) ≤ (2 : ℚ) ^ 53 - 1 := by norm_num
  calc
    (4 : ℚ) = (2 : ℚ) ^ 2 := by norm_num
    _ ≤ (2 : ℚ) ^ 971 := pow_le_pow_right₀ (by norm_num) (by decide)
    _ = 1 * (2 : ℚ) ^ 971 := (one_mul _).symm
    _ ≤ binary64MaxFinite := mul_le_mul_of_nonneg_right hsig (by positivity)

/-- Finite round-to-nearest arithmetic on the tie-free part of its domain.
Inside the finite range a unique nearest value is also the ties-to-even result.
An operation outside this domain is left undefined. -/
noncomputable def roundBinary64 (x : ℚ) : Option ℚ := by
  classical
  exact if |x| ≤ binary64MaxFinite then
    if h : ∃ y, ClosestBinary64 x y then some (Classical.choose h) else none
  else none

theorem roundBinary64_of {x y : ℚ} (h : ClosestBinary64 x y)
    (hx : |x| ≤ binary64MaxFinite) : roundBinary64 x = some y := by
  classical
  unfold roundBinary64
  rw [if_pos hx]
  have hex : ∃ z, ClosestBinary64 x z := ⟨y, h⟩
  rw [dif_pos hex]
  exact congrArg some (roundingUnique (Classical.choose_spec hex) h)

theorem roundFiniteZero : roundBinary64 0 = some 0 :=
  roundBinary64_of (roundsExact finiteZero) (le_trans (by norm_num) four_le_binary64MaxFinite)

theorem roundFiniteOne : roundBinary64 1 = some 1 :=
  roundBinary64_of (roundsExact finiteOne) (le_trans (by norm_num) four_le_binary64MaxFinite)

private theorem roundFiniteNegOne : roundBinary64 (-1) = some (-1) :=
  roundBinary64_of (roundsExact finiteNegOne) (le_trans (by norm_num) four_le_binary64MaxFinite)

private theorem roundFiniteTwo : roundBinary64 2 = some 2 :=
  roundBinary64_of (roundsExact finiteTwo) (le_trans (by norm_num) four_le_binary64MaxFinite)

private theorem roundFiniteNegTwo : roundBinary64 (-2) = some (-2) :=
  roundBinary64_of (roundsExact finiteNegTwo) (le_trans (by norm_num) four_le_binary64MaxFinite)

/-- The two entries of the diagonal matrix, in order. -/
def diagonal : ℚ × ℚ := (1, (2 : ℚ) ^ (-60 : ℤ))

def evenResidual : ℚ × ℚ := (1, 1)

def oddResidual : ℚ × ℚ := (-1, 1)

private theorem smallValue : (2 : ℚ) ^ (-60 : ℤ) = ((2 : ℚ) ^ 60)⁻¹ := by norm_num

private theorem scaledValue : (2 : ℚ) ^ (-59 : ℤ) = ((2 : ℚ) ^ 59)⁻¹ := by norm_num

private theorem roundSmall :
    roundBinary64 (((2 : ℚ) ^ 60)⁻¹) = some (((2 : ℚ) ^ 60)⁻¹) := by
  rw [← smallValue]
  exact roundBinary64_of (roundsExact finiteSmall)
    (le_trans (by norm_num) four_le_binary64MaxFinite)

private theorem roundDenominator :
    roundBinary64 (1 + ((2 : ℚ) ^ 60)⁻¹) = some 1 := by
  rw [← smallValue]
  exact roundBinary64_of roundsDen (le_trans (by norm_num) four_le_binary64MaxFinite)

private theorem roundScaled :
    roundBinary64 (((2 : ℚ) ^ 59)⁻¹) = some (((2 : ℚ) ^ 59)⁻¹) := by
  rw [← scaledValue]
  exact roundBinary64_of (roundsExact finiteTwiceSmall)
    (le_trans (by norm_num) four_le_binary64MaxFinite)

private theorem roundSecondCoordinate :
    roundBinary64 (1 - ((2 : ℚ) ^ 59)⁻¹) = some 1 := by
  rw [← scaledValue]
  exact roundBinary64_of roundsSecond (le_trans (by norm_num) four_le_binary64MaxFinite)

/-- One separately rounded recursive-residual update of steepest descent
for a diagonal matrix. The search direction is the stored residual.
The products and sums used for both dot products are rounded separately. -/
noncomputable def checkedResidualStep (d r : ℚ × ℚ) : Option (ℚ × ℚ) := do
  let ar₁ ← roundBinary64 (d.1 * r.1)
  let ar₂ ← roundBinary64 (d.2 * r.2)
  let num₁ ← roundBinary64 (r.1 * r.1)
  let num₂ ← roundBinary64 (r.2 * r.2)
  let num ← roundBinary64 (num₁ + num₂)
  let den₁ ← roundBinary64 (r.1 * ar₁)
  let den₂ ← roundBinary64 (r.2 * ar₂)
  let den ← roundBinary64 (den₁ + den₂)
  if den = 0 then none
  else
    let α ← roundBinary64 (num / den)
    let correction₁ ← roundBinary64 (α * ar₁)
    let correction₂ ← roundBinary64 (α * ar₂)
    let s₁ ← roundBinary64 (r.1 - correction₁)
    let s₂ ← roundBinary64 (r.2 - correction₂)
    return (s₁, s₂)

def RoundedResidualStep (d r s : ℚ × ℚ) : Prop :=
  checkedResidualStep d r = some s

theorem roundedResidualStep_unique {d r s t : ℚ × ℚ}
    (hs : RoundedResidualStep d r s) (ht : RoundedResidualStep d r t) : s = t :=
  Option.some.inj (hs.symm.trans ht)

private theorem roundNumerator : roundBinary64 ((1 : ℚ) + 1) = some 2 := by
  rw [show (1 : ℚ) + 1 = 2 by norm_num, roundFiniteTwo]

private theorem roundCorrection₂ : roundBinary64 (2 * ((2 : ℚ) ^ 60)⁻¹) =
    some (((2 : ℚ) ^ 59)⁻¹) := by
  rw [show (2 : ℚ) * ((2 : ℚ) ^ 60)⁻¹ = ((2 : ℚ) ^ 59)⁻¹ by norm_num, roundScaled]

theorem evenToOdd : RoundedResidualStep diagonal evenResidual oddResidual := by
  have hsub : (1 : ℚ) - 2 = -1 := by norm_num
  simp [RoundedResidualStep, checkedResidualStep, diagonal, evenResidual, oddResidual,
    roundFiniteOne, roundFiniteTwo, roundFiniteNegOne, roundSmall, roundNumerator,
    roundDenominator, roundCorrection₂, hsub, roundSecondCoordinate]

theorem oddToEven : RoundedResidualStep diagonal oddResidual evenResidual := by
  have hsquare : (-1 : ℚ) * -1 = 1 := by norm_num
  have hsub : (-1 : ℚ) - -2 = 1 := by norm_num
  simp [RoundedResidualStep, checkedResidualStep, diagonal, evenResidual, oddResidual,
    roundFiniteOne, roundFiniteTwo, roundFiniteNegOne, roundFiniteNegTwo, roundSmall,
    roundNumerator, hsquare, roundDenominator, roundCorrection₂, hsub, roundSecondCoordinate]

/-- The example starts with the zero iterate and right-hand side (1, 1). -/
def zeroInitialIterate : ℚ × ℚ := (0, 0)

def rightHandSide : ℚ × ℚ := (1, 1)

/-- Compute the initial residual by rounding the diagonal matrix products
and then rounding the subtraction, with a separate rounding at each operation. -/
noncomputable def binary64InitialResidual (d x b : ℚ × ℚ) : Option (ℚ × ℚ) := do
  let ax₁ ← roundBinary64 (d.1 * x.1)
  let ax₂ ← roundBinary64 (d.2 * x.2)
  let r₁ ← roundBinary64 (b.1 - ax₁)
  let r₂ ← roundBinary64 (b.2 - ax₂)
  return (r₁, r₂)

theorem binary64InitialResidual_example :
    binary64InitialResidual diagonal zeroInitialIterate rightHandSide = some evenResidual := by
  simp [binary64InitialResidual, zeroInitialIterate, rightHandSide, evenResidual,
    roundFiniteZero, roundFiniteOne]

/-- Positivity of the real quadratic form of the diagonal coefficient matrix. -/
def PositiveDefiniteDiagonal (d : ℚ × ℚ) : Prop :=
  ∀ v : ℝ × ℝ, v ≠ (0, 0) → 0 < (d.1 : ℝ) * v.1 ^ 2 + (d.2 : ℝ) * v.2 ^ 2

theorem diagonal_positiveDefinite : PositiveDefiniteDiagonal diagonal := by
  intro v hv
  rcases v with ⟨u, v⟩
  have h₁ : 0 < (diagonal.1 : ℝ) := by norm_num [diagonal]
  have h₂ : 0 < (diagonal.2 : ℝ) := by norm_num [diagonal]
  by_cases hu : u = 0
  · have hv' : v ≠ 0 := by
      intro hv'
      apply hv
      simp [hu, hv']
    simpa [hu] using mul_pos h₂ (sq_pos_of_ne_zero hv')
  · exact add_pos_of_pos_of_nonneg (mul_pos h₁ (sq_pos_of_ne_zero hu))
      (mul_nonneg (le_of_lt h₂) (sq_nonneg v))

/-- A run defined at every step of the recursively updated residual.
The residual update is autonomous because steepest descent sets its direction to the residual. -/
def RoundedSteepestDescentTrajectory
    (d x₀ b : ℚ × ℚ) (r : ℕ → ℚ × ℚ) : Prop :=
  binary64InitialResidual d x₀ b = some (r 0) ∧
    ∀ k, RoundedResidualStep d (r k) (r (k + 1))

private def flipResidual (r : ℚ × ℚ) : ℚ × ℚ := (-r.1, r.2)

private theorem flipResidual_even : flipResidual evenResidual = oddResidual := by
  norm_num [flipResidual, evenResidual, oddResidual]

private theorem flipResidual_odd : flipResidual oddResidual = evenResidual := by
  norm_num [flipResidual, evenResidual, oddResidual]

/-- The claimed trajectory, certified against the rounded operations below. -/
def exampleResidual : ℕ → ℚ × ℚ
  | 0 => evenResidual
  | k + 1 => flipResidual (exampleResidual k)

theorem exampleResidual_states (k : ℕ) :
    exampleResidual k = evenResidual ∨ exampleResidual k = oddResidual := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
      rcases ih with h | h
      · right
        change flipResidual (exampleResidual k) = oddResidual
        rw [h, flipResidual_even]
      · left
        change flipResidual (exampleResidual k) = evenResidual
        rw [h, flipResidual_odd]

theorem exampleResidual_isTrajectory :
    RoundedSteepestDescentTrajectory diagonal zeroInitialIterate rightHandSide exampleResidual := by
  refine ⟨binary64InitialResidual_example, ?_⟩
  intro k
  change RoundedResidualStep diagonal (exampleResidual k) (flipResidual (exampleResidual k))
  rcases exampleResidual_states k with h | h
  · rw [h, flipResidual_even]
    exact evenToOdd
  · rw [h, flipResidual_odd]
    exact oddToEven

theorem exampleResidual_unique (r : ℕ → ℚ × ℚ)
    (hr : RoundedSteepestDescentTrajectory diagonal zeroInitialIterate rightHandSide r) :
    r = exampleResidual := by
  funext k
  induction k with
  | zero =>
      exact Option.some.inj (hr.1.symm.trans binary64InitialResidual_example)
  | succ k ih =>
      have hs := hr.2 k
      rw [ih] at hs
      exact roundedResidualStep_unique hs (exampleResidual_isTrajectory.2 k)

theorem exampleResidual_periodTwo (k : ℕ) : exampleResidual (k + 2) = exampleResidual k := by
  change flipResidual (flipResidual (exampleResidual k)) = exampleResidual k
  rcases exampleResidual_states k with h | h
  · rw [h, flipResidual_even, flipResidual_odd]
  · rw [h, flipResidual_odd, flipResidual_even]

def residualNormSquared (r : ℚ × ℚ) : ℚ := r.1 ^ 2 + r.2 ^ 2

theorem exampleResidual_normSquared (k : ℕ) : residualNormSquared (exampleResidual k) = 2 := by
  rcases exampleResidual_states k with h | h
  · norm_num [h, residualNormSquared, evenResidual]
  · norm_num [h, residualNormSquared, oddResidual]

/-- Binary64 machine epsilon, the distance from 1 to the next larger value. -/
def binary64MachineEpsilon : ℚ := (2 : ℚ) ^ (-52 : ℤ)

/-- Simons Workshop Problem 2.15. A positive definite two-dimensional system
admits a unique rounded steepest-descent residual trajectory. The residual
alternates between distinct vectors, and its norm always exceeds machine epsilon. -/
theorem simonsWorkshopProblem215 :
    PositiveDefiniteDiagonal diagonal ∧
      ∃ r : ℕ → ℚ × ℚ,
        RoundedSteepestDescentTrajectory diagonal zeroInitialIterate rightHandSide r ∧
        (∀ s : ℕ → ℚ × ℚ,
          RoundedSteepestDescentTrajectory diagonal zeroInitialIterate rightHandSide s → s = r) ∧
        r 0 = evenResidual ∧ r 1 = oddResidual ∧
        ∀ k, r (k + 2) = r k ∧ residualNormSquared (r k) = 2 ∧
          binary64MachineEpsilon ^ 2 < residualNormSquared (r k) := by
  refine ⟨diagonal_positiveDefinite, exampleResidual, exampleResidual_isTrajectory,
    exampleResidual_unique, rfl, flipResidual_even, ?_⟩
  intro k
  refine ⟨exampleResidual_periodTwo k, exampleResidual_normSquared k, ?_⟩
  rw [exampleResidual_normSquared]
  norm_num [binary64MachineEpsilon]

end SimonsProblem215

#print axioms SimonsProblem215.simonsWorkshopProblem215
