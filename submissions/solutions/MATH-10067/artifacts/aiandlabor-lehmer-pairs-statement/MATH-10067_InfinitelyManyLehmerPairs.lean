import Mathlib

/-!
# Are there infinitely many Lehmer pairs? (MATH-10067)

A Lehmer pair is a pair of zeros of the Riemann zeta function that are unusually
close together. Following Terence Tao's formulation (the reference cited by
Wikipedia for the precise definition), assume the Riemann hypothesis and that
all zeros are simple, so the zeros in the critical strip are `1/2 ± i γⱼ` with
ordinates `0 < γ₁ < γ₂ < ⋯`. The pair of adjacent ordinates `γₙ, γₙ₊₁` is a
Lehmer pair when
`1 / (γₙ₊₁ - γₙ)² ≥ C * ∑_{m ≠ n, n+1} (1 / (γₘ - γₙ)² + 1 / (γₘ - γₙ₊₁)²)`
for a constant `C > 5/4` (Tao uses `C = 1.3`). The open question is whether
infinitely many Lehmer pairs exist.

- **Sources:**
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
  - Wikipedia, Lehmer pair: <https://en.wikipedia.org/wiki/Lehmer_pair>
  - T. Tao, "Lehmer pairs and GUE" (What's new, 20 January 2018):
    <https://terrytao.wordpress.com/2018/01/20/lehmer-pairs-and-gue/>
- **Author:** AIandLabor
- **Status:** Open question. This file records the statement and checks small
  facts about the definitions. It does not settle `InfinitelyManyLehmerPairs`.
- **Assumed hypotheses:** The definition of Lehmer pair used here is the one
  given under the Riemann hypothesis and simplicity of the zeros, so the main
  statement is conditional on both. Both are recorded explicitly as hypotheses
  `RiemannHypothesis` and `SimpleZetaZeros`.
- **Definition:** `positiveOrdinates` is the set of `t > 0` with
  `ζ (1/2 + i t) = 0`.
  Adjacent ordinates are consecutive ones, and the sum over the other ordinates
  is a `tsum` over the set of positive ordinates; it is required to be summable
  so that a divergent sum cannot satisfy the inequality through the convention
  `tsum = 0`.
-/

open Complex

/-- The positive ordinates of the zeros of `ζ` on the critical line:
`t > 0` with `ζ (1/2 + i t) = 0`. -/
def positiveOrdinates : Set ℝ :=
  {t : ℝ | 0 < t ∧ riemannZeta (1 / 2 + t * I) = 0}

/-- All nontrivial zeros of `ζ` are simple. -/
def SimpleZetaZeros : Prop :=
  ∀ s : ℂ, riemannZeta s = 0 → (¬ ∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 →
    analyticOrderNatAt riemannZeta s = 1

/-- The ordinates `a < b` are adjacent: both are positive ordinates and no positive
ordinate lies strictly between them. -/
def AdjacentOrdinates (a b : ℝ) : Prop :=
  a ∈ positiveOrdinates ∧ b ∈ positiveOrdinates ∧ a < b ∧
    ∀ t ∈ positiveOrdinates, ¬ (a < t ∧ t < b)

/-- The sum `∑ (1 / (t - a)² + 1 / (t - b)²)` over the positive ordinates `t`
other than `a` and `b`. -/
noncomputable def lehmerSum (a b : ℝ) : ℝ :=
  ∑' t : positiveOrdinates,
    if (t : ℝ) = a ∨ (t : ℝ) = b then 0 else 1 / ((t : ℝ) - a) ^ 2 + 1 / ((t : ℝ) - b) ^ 2

/-- The adjacent ordinates `a < b` form a Lehmer pair: for some `C > 5/4`,
`1 / (b - a)² ≥ C * ∑ (1 / (t - a)² + 1 / (t - b)²)` over the other positive
ordinates `t`, with the sum convergent. -/
def IsLehmerPair (a b : ℝ) : Prop :=
  AdjacentOrdinates a b ∧
  Summable (fun t : positiveOrdinates =>
    if (t : ℝ) = a ∨ (t : ℝ) = b then 0 else 1 / ((t : ℝ) - a) ^ 2 + 1 / ((t : ℝ) - b) ^ 2) ∧
  ∃ C : ℝ, 5 / 4 < C ∧ C * lehmerSum a b ≤ 1 / (b - a) ^ 2

/-- Are there infinitely many Lehmer pairs? (MATH-10067), in Tao's formulation:
assuming the Riemann hypothesis and simplicity of the zeros, the set of Lehmer
pairs of adjacent positive ordinates is infinite. -/
def InfinitelyManyLehmerPairs : Prop :=
  RiemannHypothesis → SimpleZetaZeros →
    {p : ℝ × ℝ | IsLehmerPair p.1 p.2}.Infinite

/-- The conjugate of a zero of `ζ` is a zero of `ζ`. -/
theorem riemannZeta_conj_eq_zero {s : ℂ} (h : riemannZeta s = 0) :
    riemannZeta ((starRingEnd ℂ) s) = 0 := by
  rw [riemannZeta_conj, h, map_zero]

/-- A positive ordinate gives a zero `1/2 + i t` of `ζ`. -/
theorem mem_positiveOrdinates_iff (t : ℝ) :
    t ∈ positiveOrdinates ↔ 0 < t ∧ riemannZeta (1 / 2 + t * I) = 0 :=
  Iff.rfl

/-- The terms of the Lehmer sum are nonnegative. -/
theorem lehmerTerm_nonneg (a b : ℝ) (t : positiveOrdinates) :
    0 ≤ if (t : ℝ) = a ∨ (t : ℝ) = b then 0
      else 1 / ((t : ℝ) - a) ^ 2 + 1 / ((t : ℝ) - b) ^ 2 := by
  split_ifs
  · exact le_rfl
  · positivity

/-- The Lehmer sum is nonnegative. -/
theorem lehmerSum_nonneg (a b : ℝ) : 0 ≤ lehmerSum a b :=
  tsum_nonneg (lehmerTerm_nonneg a b)

/-- Adjacent ordinates satisfy `a < b`, so the gap is positive. -/
theorem gap_pos {a b : ℝ} (h : AdjacentOrdinates a b) : 0 < b - a :=
  sub_pos.mpr h.2.2.1
