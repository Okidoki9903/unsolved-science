# Domains of convergence need not be ascending (Berinde, Măruşter, Rus 2019, Problem 2.4)

## Target

V. Berinde, Şt. Măruşter, I. A. Rus, *On an open problem regarding the spectral radius of the
derivatives of a function and of its iterates*, Creat. Math. Inform. 28 (2019), 33-39, the source of
FORM-21111. For f : Ω ⊆ ℝ^m → ℝ^m of class C¹ the paper puts C_k = {x ∈ Ω : ρ(df^k(x)) < 1} ("domain of
convergence") and ends with the open problem that its abstract announces:

> **Problem 2.4.** Suppose that Ω contains a fixed point p and that the sequence {ρ(df^k(p))} is strictly
> decreasing. Then the convergence domains is ascending starting with some k₀, i.e., C_{k-1} ⊂ C_k, k ≥ k₀.

The paper only has pictures for three examples in ℝ² and says the inclusion "almost" holds for the first.

## Prior art

OpenAlex and Crossref list no work citing this paper, and web searches on 2026-11-30 found no answer to
Problem 2.4. The neighbouring Problems 1.1 to 1.3 of Rus, and the La Salle and Belitskiĭ-Lyubich
conjectures, are different questions and are not addressed here.

## Result

**No, in every dimension, and even under much stronger hypotheses.** On ℝ^m (m ≥ 1) let

    F(x₁, ..., x_m) = (q(x₁), x₂/2, ..., x_m/2),   q(t) = -(7t + 3t² + t³ - 3t⁴)/8,
    Ω = {x : |x₁| < 1},   p = 0.

Then Ω is open and convex, F is polynomial, F(Ω) ⊆ Ω, 0 is the only fixed point in Ω, every orbit in Ω
converges to 0 (F is a Picard operator on Ω), ρ(dF^k(0)) = (7/8)^k is strictly decreasing, and

    C_{2j+1} ⊄ C_{2j+2}   for every j ≥ 0.

So the inclusion fails for infinitely many k and no k₀ exists.

## Lean statements (`ConvergenceDomains.lean`, namespace `CMI24`)

| declaration | content |
|---|---|
| `jac`, `rho`, `domC` | complexified Jacobian, its spectral radius (Mathlib `spectralRadius ℂ`), the set C_k |
| `Problem24` | Problem 2.4, literally: all m ≥ 1, Ω open, f of class C¹ on Ω, f(Ω) ⊆ Ω, fixed p ∈ Ω |
| `problem24_counterexample` | the counterexample above, in every dimension m + 1 |
| `problem24_false` | `¬ Problem24` |

The spectral radius is the complex one (largest modulus of a complex eigenvalue of the Jacobian). "Strictly
decreasing" is stated for k = 1, 2, 3, ...

## Proof

1. q has the 2-cycle 1 → -1 → 1 with q'(1) = -1/2 and q'(-1) = -2. Hence (q^{2j})'(1) = 1 and
   (q^{2j+1})'(1) = -1/2.
2. For 0 ≤ t ≤ 1: t(1 - (1-t)²/5) - q(q(t)) = t(1-t)²·B(t)/163840, where B is a polynomial of degree 13
   all of whose Bernstein coefficients on [0, 1] are positive (the certificate is written out in `qq_le`).
   So q(q(t)) ≤ t(1 - (1-t)²/5). Iterating, even iterates decay geometrically on [0, 1); q maps (-1, 0) into
   (0, 1) and (0, 1) into (-1, 0); so every orbit in (-1, 1) tends to 0.
3. Fix j. Near 1 the continuous function |(q^{2j+1})'| is < 1. For t₀ < 1 close to 1, step 2 gives
   q^{2j+2}(t₀) ≤ t₀, and q^{2j+2}(1) = 1, so by the mean value theorem some t ∈ (t₀, 1) has
   (q^{2j+2})'(t) ≥ 1. The point (t, 0, ..., 0) lies in C_{2j+1} and not in C_{2j+2}.
4. F^k is a product map, so its Jacobian is diagonal and ρ(dF^k(x)) = max(|(q^k)'(x₁)|, 2^{-k} if m ≥ 2).

## Scope

This settles Problem 2.4, the open problem the paper proposes. It does not address Rus's Problem 1.2 ("under
which conditions ...") or any version of 2.4 with added hypotheses such as ρ(df(x)) < 1 on all of Ω.

## Check

    python tools/lean_check.py submissions/solutions/FORM-21111/artifacts/unbowedgod-convergence-domains-not-ascending/ConvergenceDomains.lean
