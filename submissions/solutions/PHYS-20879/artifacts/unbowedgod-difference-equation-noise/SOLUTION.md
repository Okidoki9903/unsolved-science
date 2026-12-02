# PHYS-20879, Problem 5: the difference equation with slowly fading or persistent noise

Type: **reduction**. The paper poses seven problems. This file answers the three parts of Problem 5
only, so the catalog ID as a whole is not solved. Problem 7 is answered separately under PHYS-20946,
where the same question appears.

## The question, verbatim

L. Shaikhet, *Some Unsolved Problems in Stability and Optimal Control Theory of Stochastic Systems*,
Mathematics 10(3):474 (2022), doi:10.3390/math10030474, Section 3.1, pages 5 and 6:

> Consider the scalar stochastic difference equation
> x_{i+1} = a x_i + b x_{i−1} + σ_i x_i ξ_{i+1}, i ∈ Z, (24), x_j = φ_j, j ∈ Z₀,
> where a and b are constants, (σ_i)_{i∈Z} is a sequence of numbers. [...]
> Theorem 4. If |b| < 1, |a| < 1 − b and Σ σ_i² < ∞ then the zero solution of the Equation (24) is
> asymptotically mean square stable. [...]
> The unsolved problem is:
> (1) can the zero solution of the Equation (24) be asymptotically mean square stable if stochastic
> perturbations fade on the infinity not so quickly, for instance, if the level of stochastic
> perturbations converges to zero but is not square summable, i.e., lim σ_i² = 0, Σ σ_i² = ∞ ?
> (2) is it possible to get for the Equation (24) a stability condition of the type of (20), (19)?
> (3) is it possible to get for the Equation (24) a stability condition of the type of "stabilization
> by noise" (see Problem 3)?

Here Z = {0, 1, ...} and Z₀ = {−1, 0}. Conditions (19), (20) are
μ(t) = (1/t)∫₀ᵗ σ²(s)ds and limsup μ(t) < 2a for dx = −a x dt + σ(t) x dw, where 2a is also the exact
threshold for constant σ².

## Answer

1. **(1): yes, always** (`problem5_1`). If |b| < 1 and |a| < 1 − b (the hypotheses of Theorem 4) and
   σ_i² → 0, then the zero solution is asymptotically mean square stable. No summability is needed.
   `slow_fading_exists` records that the regime σ_i² → 0, Σσ_i² = ∞ is not empty.

2. **(2): yes with an explicit constant, no with the sharp constant.**
   * `stable_of_avg`: if x² + 2βxy + γy² is positive definite (β² < γ) and contracts by the factor q
     along x ↦ ax + by, y ↦ x, then limsup (1/n)Σ_{i<n}σ_i² < (1−q)(γ−β²)/γ implies asymptotic mean
     square stability.
   * `problem5_2`, `c0_pos`: for all |b| < 1, |a| < 1 − b the condition
     limsup (1/n)Σ_{i<n}σ_i² < c₀(a,b) suffices, with c₀(a,b) > 0 explicit:
     T = (1+b)/(1−b)·((1−b)² − a²), γ = b² + T/2, β = ab/(1−b), c₀ = T(γ−β²)/(2γ(1+γ)).
   * `const_iff`: for constant intensity T(a,b) is the exact threshold (this is the known condition
     (26)). The literal analogue of (20), limsup μ(n) < T(a,b), is therefore the best one could hope
     for. It is **false** (`not_stable`, `avg_sg_lt`): for a = 1/4, b = 2/3 and the 20-periodic
     intensity σ² = 4/5 on 6 steps and 0 on 14 steps, the average is 6/25 = 0.24 < 35/144 = T, and the
     zero solution is not mean square stable, for every noise satisfying the hypotheses.
     Slowly alternating noise is more destabilizing than constant noise of the same power, unlike in
     the first-order equation (14).

3. **(3): yes** (`stabilization`, `stabilized_by_noise`). If E|a + σξ|^p + |b|^p < 1 for some
   p ∈ (0,1], then the zero solution of (24) with constant σ is stable in probability (supremum over
   all times inside the probability). The condition is not empty: for a = 2, b = 10⁻⁴ the zero
   solution is unstable with σ = 0 and stable in probability with σ = 2 and fair-coin noise.

## Correspondence, definition by definition

| Paper | Lean |
|---|---|
| F_i-adapted, mutually independent, identically distributed ξ_i, Eξ_i = 0, Eξ_i² = 1 | `Noise P F ξ`; independence is stated as: ξ_{i+1} is independent of F_i (with adaptedness this gives mutual independence) |
| equation (24) | `pairs` = (x_n, x_{n−1}), `sol` = x_n, started from (φ₀, φ₋₁) |
| initial functions | `Init`: F_0-measurable, square integrable |
| mean square stable | `MSStable`: ∀ε ∃δ, sup_j Eφ_j² < δ ⟹ Ex_n² < ε for all n |
| asymptotically mean square stable | `AMSStable`: the above and Ex_n² → 0 for every initial function |
| μ of (19) | `avg σ n = (1/n) Σ_{i<n} σ_i²` |
| limsup in (20) | Mathlib `limsup` in `EReal`, so no boundedness of μ is assumed |
| stable in probability | `StableInProb`: ∀ε₁ ε₂ ∃δ, \|φ_j\| < δ a.s. ⟹ P(sup_n \|x_n\| > ε₁) < ε₂ (Definition 2 of the 2025 Axioms paper, transferred to discrete time; the 2026 paper conditions the probability on F_0, and that variant is not formalized) |

Non-vacuity: `exists_noise` constructs a probability space with a `Noise` (fair coin). The converse in
`const_iff` and `not_stable` use constant initial data, which are admissible.

## Prior art and searches (30 November 2026)

* Read in full: the 2022 paper, the VMSTA 2024 paper doi:10.15559/24-VMSTA253, the Academia Letters
  paper of 2021, the preprint of the 2025 Axioms paper (preprints.org/202505.0659), and
  doi:10.63620/mkwjams.2026.1039 (March 2026). The last one states for the equation
  x_{n+1} = a x_n + b x_{n-1} + σ x_n ξ_{n+1} that a result on stabilization by noise "is absent until
  now even in the case b = 0", and it states condition (26) as necessary and sufficient for constant σ.
  The definitions of mean square and asymptotic mean square stability used here are the ones printed
  there.
* The same part (1) is posed in J. Difference Equ. Appl. 26 (2020) 362-369 and Commun. Math. Biol.
  Neurosci. 2021:24 (abstracts read). Later lists by the author (2025, 2026) say that the problems are
  unsolved. OpenAlex: 7 papers cite doi:10.3390/math10030474. All titles were checked, and the
  abstracts or texts of those by the same author. None answers Problem 5. Mathematics 12:110 (2024)
  could only be read as an abstract. It formulates the stabilization hypothesis as open.
* Repository: PHYS-20911 (Concretizzare, merged 30 November 2026) refutes the stabilization hypothesis
  of the 2025 paper for x_{n+1} = (a + σξ)x_n and gives a sufficient criterion for the continuous-time
  equation, with Higham (2000) cited for the logarithmic criterion when b = 0. It does not treat (24)
  with b ≠ 0 or variable σ_i. PHYS-20921 (Jakeybakeypants) treats
  the averaged-power question for delay differential equations.
* **Known technique.** Part (1) and the existence of some constant in part (2) follow from standard
  perturbation theory for time-varying linear systems: the second moments form a linear recursion
  whose noise-free part has spectral radius below one. The Lyapunov estimate used here is of that
  kind. Part (3) uses the standard fractional-moment estimate. What I did not find anywhere is the
  statement for (24), the explicit constant, and the counterexample to the averaged sharp threshold.
* I found no source for the 20-periodic counterexample. It was found by a numeric search and is
  verified in exact rational arithmetic inside Lean.

## Scope and what stays open

The largest constant c with "limsup μ(n) < c implies stability" is not determined: it lies between
c₀(a,b) (or the best value from `stable_of_avg`) and T(a,b), and is strictly below T(a,b) at
(1/4, 2/3). The exact condition for stability in probability is not determined either. Problems 1, 2,
3, 4 and 6 of the paper are untouched.
