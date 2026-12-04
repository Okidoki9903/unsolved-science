import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Algebra used in the finite-sheet entropy calculation. The manuscript
    supplies the measure-theoretic change of variables and integration. -/

open scoped BigOperators

namespace WindingAlgebra

theorem branch_entropy_split {ι : Type*} (s : Finset ι) (mass : ι → ℝ)
    (total : ℝ) (ht : 0 < total) (hm : ∀ b ∈ s, 0 < mass b)
    (hs : ∑ b ∈ s, mass b = total) :
    -(∑ b ∈ s, mass b * Real.log (mass b)) =
      -(total * Real.log total) -
        ∑ b ∈ s, mass b * Real.log (mass b / total) := by
  have hlog (b : ι) (hb : b ∈ s) :
      mass b * Real.log (mass b) =
        mass b * Real.log total + mass b * Real.log (mass b / total) := by
    rw [Real.log_div (hm b hb).ne' ht.ne']
    ring
  rw [Finset.sum_congr rfl hlog, Finset.sum_add_distrib, ← Finset.sum_mul, hs]
  ring

theorem log_margin_criterion (logUncertainty outEntropy inEntropy
    logJacobian branchEntropy logMeanJacobian : ℝ)
    (h : outEntropy = inEntropy + logJacobian - branchEntropy) :
    inEntropy + logMeanJacobian ≤ logUncertainty ↔
      logMeanJacobian - logJacobian ≤
        (logUncertainty - outEntropy) - branchEntropy := by
  constructor <;> intro hw <;> linarith

theorem balanced_two_sheet_correction :
    Real.log 2 + ((1 / 2 : ℝ) * Real.log (1 / 2) + (1 / 2 : ℝ) * Real.log (1 / 2)) = 0 := by
  rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  ring

theorem unbalanced_two_sheet_correction :
    0 < Real.log 2 + ((1 / 4 : ℝ) * Real.log (1 / 4) + (3 / 4 : ℝ) * Real.log (3 / 4)) := by
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
    Real.log_one, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
  have h : Real.log ((2 : ℝ) ^ 4) < Real.log ((3 : ℝ) ^ 3) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  norm_num at h ⊢
  linarith

#print axioms branch_entropy_split
#print axioms log_margin_criterion
#print axioms balanced_two_sheet_correction
#print axioms unbalanced_two_sheet_correction

end WindingAlgebra
