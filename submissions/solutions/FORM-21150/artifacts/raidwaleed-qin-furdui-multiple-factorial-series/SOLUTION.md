# FORM-21150: Lean 4 formalization of Qin–Furdui's answer to Open Problem 3.137 and the Conjecture

**Coverage: PARTIAL.** The paper settles four problems. This package formalizes one of them,
Problem 3.137 together with its Conjecture (Theorem 1.7 at l = k, z = 1). It does **not** formalize
Theorems 1.1, 1.2, 1.4 or 1.6 (Problems 3.134, 3.135, 3.136), the general form of Theorem 1.7, or
Remark 1.8. See "Not formalized" below.

## Problem (Furdui, *Limits, Series and Fractional Part Integrals*, 2013, Problem 3.137, as quoted on p. 734 of the paper)

> Does the sum equal a rational multiple of e? Let k ≥ 4 be an integer. Calculate the sum
> ∑_{n₁,…,n_k=1}^∞ n₁n₂⋯n_k / (n₁+n₂+⋯+n_k)!.
> **Conjecture.** … = a_k e, where a_k is a rational number.

## Answer (published)

Huizeng Qin and Ovidiu Furdui, *Three open problems and a conjecture*, Open Mathematics 13 (2015)
729–736, https://doi.org/10.1515/math-2015-0069, Theorem 1.7: for every k ≥ 1,

  ∑_{n₁,…,n_k ≥ 1} n₁⋯n_k / (n₁+⋯+n_k)! = a_k · e,  a_k = ∑_{i=0}^{k−1} C(k−1, i)/(k+i)!,

so the Conjecture is true. The authors credit a referee for the simplified proof. Ulrich Abel solved
Problem 3.137 independently (arXiv:1508.04315). **This result is published. This package only checks
it in Lean and claims nothing new.**

## What the Lean file proves (`MultipleFactorialSeries.lean`, namespace `QinFurdui`)

Definitions:
- `term (n : Fin k → ℕ+) : ℝ := (∏ i, (n i : ℝ)) / ((∑ i, (n i : ℕ))! : ℝ)` is the summand, indexed by
  k-tuples of positive integers.
- `a k : ℚ := ∑ i ∈ range k, C(k−1, i) / (k+i)!` is the paper's a_k.

Main theorems:
- `multiple_factorial_series (k) (hk : 1 ≤ k) : HasSum (fun n : Fin k → ℕ+ => term n) ((a k : ℝ) * Real.exp 1)`
  is Problem 3.137 / Theorem 1.7 (l = k, z = 1). `HasSum` means unconditional convergence to that value,
  so it also proves the series converges. Because the terms are nonnegative, this is the paper's
  iterated sum in any order.
- `multiple_factorial_series_summable` is the convergence alone.
- `conjecture (k) (hk : 1 ≤ k) : ∃ q : ℚ, HasSum (term) ((q : ℝ) * Real.exp 1)` is the Conjecture, in
  the paper's words.
- `a_one … a_six`: a₁ = 1, a₂ = 2/3, a₃ = 31/120, a₄ = 179/2520, a₅ = 787/51840, a₆ = 6631/2494800,
  the values the paper lists.
- **Checked examples showing the hypothesis `1 ≤ k` can hold.** Three `example`s apply the main theorem
  at k = 2, 4 and 6 and prove `HasSum term (2/3 · e)`, `(179/2520 · e)` and `(6631/2494800 · e)`.
  k = 4 is the first case that was open.

Proof lemmas, following the paper's route:
- `fibre_prod`: summing ∏(xᵢ+1) over (k+1)-tuples of naturals with total M gives C(M+2k+1, 2k+1). This
  is the paper's identity ∑_{n₁+⋯+n_k=N} n₁⋯n_k = C(N+k−1, 2k−1). It is proved by induction on k, using
  `fibre_succ` (split off the first coordinate with `Fin.cons`) and an iterated hockey-stick identity
  (`hockey`, `dhockey`).
- `vdm`: Vandermonde, C(M+2k+1, 2k+1) = ∑_{i≤k} C(k, i) C(M+k+1, k+1+i).
- `shifted`: ∑_M C(M+K, K+i)/(M+K)! = e/(K+i)!.
- `expOne`: ∑ 1/n! = e.
- `hasSum_term0`: assembles the above by grouping tuples by their total
  (`sigmaAntidiagonalTupleEquivTuple`, `summable_sigma_of_nonneg`, `HasSum.sigma`).

Only `propext`, `Classical.choice` and `Quot.sound` are used. The file has no `sorry` or `native_decide`.

## Not formalized

- Theorem 1.1 (Problem 3.134, S_k with ln 2, ζ and Li_{k+1}(1/2)).
- Theorem 1.2 (Problem 3.135; the paper itself solves it only partly) and Remark 1.3.
- Theorem 1.4 (U_k) and Remark 1.5.
- Theorem 1.6 (Problem 3.136, the multiple alternating Hardy series).
- Theorem 1.7 for general z ∈ ℂ, for l < k, and the formula for f_{k,0}(z).
- Remark 1.8 (a rational multiple of e for every polynomial numerator).

The other theorems need polylogarithms, harmonic-number integrals and the ln ln integrals of
Medina–Moll. Those are well beyond the scope of this package.

## Reading choices and limits

- The tuples (n₁, …, n_k) range over `Fin k → ℕ+`. The proof moves to `Fin k → ℕ` with nᵢ = mᵢ + 1
  through an explicit equivalence, so the stated theorem uses the paper's index set directly.
- k ≥ 1 is assumed, as in the paper. At k = 0 the empty tuple gives the sum 1, while the formula gives
  the empty sum 0, so the hypothesis is needed. The problem itself asks about k ≥ 4, and the theorem
  covers every k ≥ 1.
- e is `Real.exp 1`. The series is stated with `HasSum` rather than `tsum`, because `tsum` would
  silently give 0 for a divergent series.
- Compiled with Lean 4.33.1 / Mathlib v4.33.1 (exit 0, no output). It has not been tested with the
  site's Lean 4.36. The one API-sensitive spot is `expOne`. It tries
  `NormedSpace.expSeries_div_hasSum_exp` with `Real.exp_eq_exp_ℝ`, and falls back to an unqualified
  name if that was renamed. If both fail, only that 3-line lemma needs adjusting.
