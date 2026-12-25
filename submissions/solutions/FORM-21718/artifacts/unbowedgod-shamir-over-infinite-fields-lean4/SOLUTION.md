# Shamir's scheme over an infinite field can be perfect, with identically distributed shares

## Target

L. Csirmaz, *Secret sharing schemes: solved & unsolved problems* (CECC 2008, the source of FORM-21718), slide 25,
"Going infinite":

> Shamir's construction for (2, ∞)-threshold system: Pick x_i ∈ F for each participant i, pick x_s ∈ F for the secret.
> Dealer chooses p(x) = ax + b according to a certain distribution. The secret is s = p(x_s), and i-th share is
> σ_i = p(x_i). Two shares determine p(x), thus the secret.
> **Open Problem.** Do there exist an infinite field F and a distribution on the linear functions so that s and σ_j are
> independent? Can we also have all σ_i have the same distribution?

The slide notes that F cannot be countable (Chor and Kushilevitz) and that the Blakley–Swanson construction is flawed.
Dibert and Csirmaz (arXiv:1310.7418, 2013) later describe a perfect (2, ∞) scheme of a different form and state that
they could not extend it beyond k = 2.

## Result

Yes to both questions. Let F be **any** field of cardinality continuum (for example ℝ, ℂ, or a field of any
characteristic p) and K ⊂ F **any** countably infinite subfield. There are a standard Borel σ-algebra on F and an
atomless probability measure μ on F such that, for i.i.d. μ coefficients and every n, the values of the random
polynomial of degree < n at any n distinct points of K are independent and each has law μ. Consequences:

* (2, ∞): for p(x) = ax + b, points x_s and x_i in K, the secret is independent of every share, and the secret and all
  shares have the same atomless law μ. Two shares determine the secret by the usual linear formula, with no null set.
* (k, ∞) for every k, with one and the same μ: the secret is independent of any k − 1 shares jointly.
* Concretely, F = ℝ, secret at 0, one participant at every nonzero rational.

Addition F × F → F and multiplication by elements of K are measurable, so reconstruction is measurable.

## Proof

Let G be the Pontryagin dual of the discrete group (K, +): all additive maps K → ℝ/ℤ, a closed subgroup of (ℝ/ℤ)^K.
It is a compact Polish group, and K acts on it by continuous automorphisms (c·f)(x) = f(cx), so G is a K-vector space.
G is nonzero, so it is infinite, its Haar probability measure has no atoms, and |G| = continuum. Since K is countable,
dim_K G = dim_K F = continuum, so there is a K-linear isomorphism G ≅ F. Transport the Borel structure and the Haar
measure to F.

For distinct points x_1, …, x_n ∈ K the map (a_0, …, a_{n−1}) ↦ (Σ_i x_j^i a_i)_j is a continuous automorphism of G^n,
because the Vandermonde matrix is invertible over K. A continuous surjective endomorphism of a compact group
preserves Haar measure, so the n values are again i.i.d. Haar.

The obstruction on ℝ was the absence of a uniform distribution. What the argument needs is weaker: a probability
measure invariant under translations and under the scalars x_i − x_j only, and those can be taken in a countable field.

## Scope

- Settles the open problem on slide 25 (both questions). The other open problems of the talk are not addressed:
  size of shares, characterization of ideal structures, spectrum of graph ratios, triangle lattice, and the
  (infinite, 1) and (finite, cofinite, 1) systems on slide 26.
- Participants sit at points of a countably infinite subfield K. The construction does not place a participant at every
  point of F.
- For F = ℝ the σ-algebra is **not** the usual Borel σ-algebra: it is transported along a K-linear bijection, whose
  existence uses the axiom of choice. This cannot be avoided for ℝ with Borel measurable a and b: if s is independent
  of σ_1 and of σ_2 = αs + βσ_1 (αβ ≠ 0, α + β = 1), characteristic functions give φ_s(u + αv) = φ_s(u) φ_s(αv)
  whenever φ_{σ_1}(βv) ≠ 0, hence |φ_s| = 1 near 0 and s is constant. (This remark is not formalized.) The question asks
  for an infinite field and a distribution, and does not fix the σ-algebra.
- Novelty was checked by literature search (November 2026). The full texts of arXiv:1310.7418, arXiv:1310.7423 and the
  Kybernetika 2023 version of the latter were searched; none answers the question. Dibert's 2011 thesis and the full Chor–Kushilevitz
  article could not be downloaded.

## Lean

`InfiniteShamir.lean`, Lean 4.36.0 with Mathlib v4.36.0: `exists_perfect_shamir`, `shamir_two_infinity`, `real_answer`,
`real_all_thresholds`, `secret_indep`, `reconstruct`.
Check with `python tools/lean_check.py <path>/InfiniteShamir.lean`.
