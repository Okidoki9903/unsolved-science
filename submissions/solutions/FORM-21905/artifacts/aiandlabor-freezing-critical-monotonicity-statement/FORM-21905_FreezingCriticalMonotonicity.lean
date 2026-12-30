import Mathlib

/-!
# Monotonicity of a freezing process at √2 − 1 (FORM-21905)

Problem ID: FORM-21905
Source: https://doi.org/10.5281/zenodo.22986584
Author: AIandLabor

Question KV-O1 of the source asks whether the aggregate generating function of a freezing process is nonincreasing in time at the parameter √2 − 1 on every finite connected graph. Each directed edge has a rate-one clock. When it rings and its tail is occupied, its head changes state: an occupied head becomes unoccupied, and an unoccupied head becomes occupied.

This is an open question; this file records the statement and does not settle it.
-/

open scoped Matrix

attribute [local instance] Classical.propDecidable Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Toggle the occupancy of vertex v in the configuration A. -/
def freezingFlip {n : ℕ} (A : Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
  if v ∈ A then A.erase v else insert v A

/-- The generator of the freezing process. Every occupied tail and adjacent head
contributes a transition of rate one that toggles the head. -/
noncomputable def freezingGenerator {n : ℕ} (G : SimpleGraph (Fin n)) :
    Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ :=
  fun A B =>
    if A = B then
      -(((A ×ˢ (Finset.univ : Finset (Fin n))).filter (fun e => G.Adj e.1 e.2)).card : ℝ)
    else
      (((A ×ˢ (Finset.univ : Finset (Fin n))).filter
        (fun e => G.Adj e.1 e.2 ∧ B = freezingFlip A e.2)).card : ℝ)

/-- The sum, over all singleton initial sets, of the expectation of θ raised to
the number of occupied vertices at time t. -/
noncomputable def freezingSum {n : ℕ} (G : SimpleGraph (Fin n)) (θ t : ℝ) : ℝ :=
  ∑ v : Fin n, ∑ B : Finset (Fin n),
    (NormedSpace.exp (t • freezingGenerator G)) {v} B * θ ^ B.card

/-- The critical parameter √2 − 1. -/
noncomputable def freezingCriticalParameter : ℝ := Real.sqrt 2 - 1

/-- At the critical parameter, the aggregate function is nonincreasing for
nonnegative times on every finite connected simple graph. -/
def FreezingCriticalMonotonicity : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected →
    AntitoneOn (freezingSum G freezingCriticalParameter) (Set.Ici 0)

/-- At time zero, each singleton contributes one factor of θ. -/
theorem freezingSum_zero {n : ℕ} (G : SimpleGraph (Fin n)) (θ : ℝ) :
    freezingSum G θ 0 = n * θ := by
  classical
  simp only [freezingSum, zero_smul]
  rw [NormedSpace.exp_zero]
  simp [Matrix.one_apply]

/-- The critical parameter lies strictly between zero and one. -/
theorem freezingCriticalParameter_bounds :
    0 < freezingCriticalParameter ∧ freezingCriticalParameter < 1 := by
  unfold freezingCriticalParameter
  have h1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  constructor <;> linarith

/-- Toggling the same vertex twice restores the original configuration. -/
theorem freezingFlip_involutive {n : ℕ} (A : Finset (Fin n)) (v : Fin n) :
    freezingFlip (freezingFlip A v) v = A := by
  classical
  ext x
  by_cases hv : v ∈ A
  · by_cases hx : x = v
    · subst x
      simp [freezingFlip, hv]
    · simp [freezingFlip, hv]
  · by_cases hx : x = v
    · subst x
      simp [freezingFlip, hv]
    · simp [freezingFlip, hv]
