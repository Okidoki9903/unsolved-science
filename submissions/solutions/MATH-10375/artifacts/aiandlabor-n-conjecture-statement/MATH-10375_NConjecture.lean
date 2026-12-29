import Mathlib

/-!
# The n-conjecture
Problem ID: MATH-10375
Source: https://en.wikipedia.org/wiki/N_conjecture
Author: AIandLabor
Status: This is an open question; this file records the statement and does not settle it.
-/

open Finset Nat Real

/-- The radical of a natural number n, defined as the product of its distinct prime factors. -/
def radical (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- The n-conjecture statement. -/
noncomputable def NConjecture : Prop := ∀ n : ℕ, 3 ≤ n → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ 
  ∀ a : Fin n → ℤ, (∀ i, a i ≠ 0) → (univ.gcd (fun i => (a i).natAbs) = 1) → 
  (∑ i, a i = 0) → (∀ S : Finset (Fin n), S.Nonempty → S ≠ univ → ∑ i ∈ S, a i ≠ 0) → 
  ((univ.sup (fun i => (a i).natAbs) : ℕ) : ℝ) ≤ C * (radical (∏ i, (a i).natAbs) : ℝ) ^ ((2 * n - 5 : ℕ) + ε)

/-- The radical of 1 is 1. -/
theorem radical_one : radical 1 = 1 := by
  simp [radical]

/-- For n=3, the no-vanishing-subsum condition implies a_0 + a_1 + a_2 = 0 and a_i ≠ 0. -/
theorem n3_subsum_condition (a : Fin 3 → ℤ) (h : ∑ i, a i = 0) 
  (h_sub : ∀ S : Finset (Fin 3), S.Nonempty → S ≠ univ → ∑ i ∈ S, a i ≠ 0) : 
  a 0 ≠ 0 ∧ a 1 ≠ 0 ∧ a 2 ≠ 0 := by
  have h0 : a 0 ≠ 0 := by simpa using h_sub {0} (by simp) (by decide)
  have h1 : a 1 ≠ 0 := by simpa using h_sub {1} (by simp) (by decide)
  have h2 : a 2 ≠ 0 := by
    have hs : a 0 + a 1 ≠ 0 := by
      have := h_sub {0, 1} (by simp) (by decide)
      rwa [Finset.sum_pair (by decide)] at this
    intro h2
    apply hs
    rw [Fin.sum_univ_three, h2, add_zero] at h
    exact h
  exact ⟨h0, h1, h2⟩
