import Mathlib

/-!
# k-sets and halving lines (MATH-10168)

Problem ID: MATH-10168
Source: https://en.wikipedia.org/wiki/K-set_(geometry)
Author: AIandLabor

The problem asks for matching upper and lower bounds on the maximum number of k-sets of a set of n points in the plane, and in particular on the number of halving lines.

This is an open question; this file records the statement and does not settle it.
-/

/-- The Euclidean plane. -/
abbrev KSetPlane := EuclideanSpace ℝ (Fin 2)

/-- `T` is a `k`-set of the finite point set `S`: it has `k` points and an open half-plane cuts it off from the rest of `S`. -/
def IsKSet (S T : Finset KSetPlane) (k : ℕ) : Prop :=
  T ⊆ S ∧ T.card = k ∧
    ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      (∀ p ∈ T, a * p 0 + b * p 1 < c) ∧
      (∀ p ∈ S, p ∉ T → c < a * p 0 + b * p 1)

/-- The number of `k`-sets of `S`. -/
noncomputable def kSetCount (S : Finset KSetPlane) (k : ℕ) : ℕ :=
  {T : Finset KSetPlane | T ⊆ S ∧ IsKSet S T k}.ncard

/-- The largest number of `k`-sets of any set of `n` points in the plane. -/
noncomputable def maxKSets (n k : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ S : Finset KSetPlane, S.card = n ∧ kSetCount S k = m}

/-- The k-set problem: `N` gives, for each `n` and `k`, the maximum number of `k`-sets of an `n`-point planar set. -/
def KSetProblem (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ n k : ℕ, N n k = maxKSets n k

/-- A `k`-set is a subset of the underlying point set. -/
theorem isKSet_subset {S T : Finset KSetPlane} {k : ℕ} (h : IsKSet S T k) : T ⊆ S :=
  h.1

/-- A `k`-set has exactly `k` points. -/
theorem isKSet_card {S T : Finset KSetPlane} {k : ℕ} (h : IsKSet S T k) : T.card = k :=
  h.2.1

/-- No subset is a `k`-set for a `k` different from its cardinality. -/
theorem not_isKSet_of_card_ne {S T : Finset KSetPlane} {k : ℕ} (h : T.card ≠ k) : ¬ IsKSet S T k :=
  fun hT => h hT.2.1
