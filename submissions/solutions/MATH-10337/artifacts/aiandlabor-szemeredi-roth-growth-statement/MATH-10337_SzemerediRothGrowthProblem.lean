import Mathlib

/-!
# Growth rate of sets without arithmetic progressions
Problem ID: MATH-10337
Source: https://en.wikipedia.org/wiki/Szemer%C3%A9di%27s_theorem
Author: AIandLabor
Status: This is an open question; this file records the statement and does not settle it.

Note: Wikipedia uses r_k(N) for the size of the largest subset of {1, ..., N} 
without a k-term arithmetic progression. The definition below formalizes the 
asymptotic growth rate problem for this function.
-/

/-- A set A is k-term arithmetic progression free if it contains no subset of the form {a, a+d, ..., a+(k-1)d}. -/
def szemerediFree (k : ℕ) (A : Finset ℕ) : Prop :=
  ∀ a d : ℕ, 0 < d → ¬ ∀ i : ℕ, i < k → a + i * d ∈ A

/-- The size of the largest k-term AP-free subset of {1, ..., N}. -/
noncomputable def szemerediNumber (k N : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ szemerediFree k A ∧ A.card = m}

/-- The problem of determining the growth rate f(k, N) of the Szemerédi number. -/
def SzemerediRothGrowthProblem (f : ℕ → ℕ → ℝ) : Prop :=
  ∀ k : ℕ, 3 ≤ k → (∀ N : ℕ, 0 ≤ f k N) ∧ ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    c * f k N ≤ (szemerediNumber k N : ℝ) ∧ (szemerediNumber k N : ℝ) ≤ C * f k N

/-- Subsets of a set without k-term arithmetic progressions also contain none. -/
theorem szemerediFree_mono {k : ℕ} {A B : Finset ℕ} (hAB : A ⊆ B) (hB : szemerediFree k B) :
    szemerediFree k A := by
  intro a d hd h
  exact hB a d hd (fun i hi => hAB (h i hi))

/-- No arithmetic-progression-free subset is larger than the interval containing it. -/
theorem szemerediNumber_le_N (k N : ℕ) : szemerediNumber k N ≤ N := by
  apply csSup_le'
  rintro m ⟨A, hA, _, rfl⟩
  simpa using Finset.card_le_card hA
