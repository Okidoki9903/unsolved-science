import Mathlib

/-!
# Erdős conjecture on arithmetic progressions
Problem ID: MATH-10326
Source: https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#Additive_number_theory
Author: AIandLabor
Status: This is an open question; this file records the statement and does not settle it.
-/

/-- The Erdős conjecture on arithmetic progressions: every set of positive integers whose
reciprocals form a divergent series contains, for every `k`, a `k`-term arithmetic progression
with positive common difference. -/
def ErdosArithmeticProgressionConjecture : Prop :=
  ∀ A : Set ℕ, (∀ a ∈ A, 0 < a) → ¬ Summable (fun a : A => (1 : ℝ) / (a : ℝ)) →
    ∀ k : ℕ, ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A

/-- The harmonic series diverges. -/
theorem harmonic_series_not_summable : ¬ Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ)) :=
  Real.not_summable_one_div_natCast

/-- The set of all positive integers contains arbitrarily long arithmetic progressions. -/
theorem positive_integers_have_long_aps :
    ∀ k : ℕ, ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ {n : ℕ | 0 < n} := by
  intro k
  refine ⟨1, 1, Nat.one_pos, fun i _ => ?_⟩
  show 0 < 1 + i * 1
  omega

/-- A positive common difference gives distinct terms in an arithmetic progression. -/
theorem ap_terms_distinct (a d : ℕ) (hd : 0 < d) {i j : ℕ} (hij : i ≠ j) :
    a + i * d ≠ a + j * d := by
  intro h
  exact hij (Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h))
