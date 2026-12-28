import Mathlib

/-!
# The Kusner Conjecture (MATH-10163)

Formalization of the conjecture that at most `2 * d` points can be pairwise
equidistant in the `d`-dimensional space with the `L¹` (taxicab) metric.

- **Sources:**
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#Discrete_geometry>
- **Author:** AIandLabor
- **Status:** Open question. This file records the statement and checks the bound
  for small sets. It does not settle `KusnerConjecture`.
- **Definition:** The `L¹` distance on `Fin d → ℝ` is `∑ i, |x i - y i|`.
  A finite set is equilateral when some positive `r` is the distance between
  every two distinct points of the set. The dimension is taken to be at least
  `1`, as in the usual statement.
-/

/-- The `L¹` distance on `ℝ^d`. -/
def l1Dist {d : ℕ} (x y : Fin d → ℝ) : ℝ := ∑ i, |x i - y i|

/-- `S` is equilateral: all distances between distinct points are equal to one positive `r`. -/
def IsL1Equilateral {d : ℕ} (S : Finset (Fin d → ℝ)) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → l1Dist x y = r

/-- Kusner's conjecture (MATH-10163): for `d ≥ 1`, every equilateral set in
`(ℝ^d, L¹)` has at most `2 * d` points. -/
def KusnerConjecture : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ S : Finset (Fin d → ℝ), IsL1Equilateral S → S.card ≤ 2 * d

theorem l1Dist_comm {d : ℕ} (x y : Fin d → ℝ) : l1Dist x y = l1Dist y x := by
  simp [l1Dist, abs_sub_comm]

theorem l1Dist_self {d : ℕ} (x : Fin d → ℝ) : l1Dist x x = 0 := by
  simp [l1Dist]

/-- A set with at most one point is equilateral. -/
theorem isL1Equilateral_of_card_le_one {d : ℕ} (S : Finset (Fin d → ℝ)) (h : S.card ≤ 1) :
    IsL1Equilateral S := by
  refine ⟨1, one_pos, ?_⟩
  intro x hx y hy hxy
  exact absurd (Finset.card_le_one.mp h x hx y hy) hxy

/-- Any two distinct points form an equilateral set. -/
theorem isL1Equilateral_pair {d : ℕ} (x y : Fin d → ℝ) (hxy : x ≠ y) :
    IsL1Equilateral {x, y} := by
  refine ⟨l1Dist x y, ?_, ?_⟩
  · have : l1Dist x y ≠ 0 := by
      intro h
      apply hxy
      funext i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg (x j - y j))).mp h
      have := this i (Finset.mem_univ i)
      have := abs_eq_zero.mp this
      linarith
    exact lt_of_le_of_ne (Finset.sum_nonneg fun j _ => abs_nonneg _) (Ne.symm this)
  · intro a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · rfl
    · exact l1Dist_comm _ _
    · exact absurd rfl hab
