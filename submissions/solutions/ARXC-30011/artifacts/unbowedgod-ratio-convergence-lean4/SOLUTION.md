# Convergence in ratio holds on every Martin-Löf random sequence

Problem: ARXC-30011, M. Hutter, *Open Problems in Universal Induction & Intelligence*,
arXiv:0907.0746, problem 4i (Martin-Löf convergence).

## The question in the source

Problem 4i recalls that convergence of the universal mixture M to μ can fail on Martin-Löf random
sequences, and that Hutter and Muchnik (TCS 382, 2007, arXiv:0708.2319, "[HM07]") constructed two
non-universal mixtures D and W whose predictions do converge to μ on all of them, in difference.
It continues:

> The major problem left open is the convergence rate for W → μ. The current bound for D → μ is double
> exponentially worse than for M → μ w.p.1. **It is also unknown whether convergence in ratio holds.**

The same question is stated twice in [HM07]: "We do not know whether on-sequence convergence of the
ratio holds" (after Proposition 14) and "We do not know whether D/μ → 1 holds" (Section 7, for
Martin-Löf random sequences).

Here D = ∑ ε_i ν_i over all computable measures ν_i, W = ∑ ε_i ν̃_i over all enumerable quasimeasures,
ε_i = i⁻⁶ 2⁻ⁱ, and D̂ = D / D(ε).

## Answer

Yes. For every computable measure μ over a finite alphabet and every μ-Martin-Löf random sequence ω,

    D(ω_t | ω_{<t}) / μ(ω_t | ω_{<t}) → 1,   D̂(ω_t | ω_{<t}) / μ(ω_t | ω_{<t}) → 1,
    W(ω_t | ω_{<t}) / μ(ω_t | ω_{<t}) → 1.

`RatioConvergence.lean` proves this as `D_ratio`, `Dhat_ratio` and `W_ratio`. `nonvacuous` proves that
the objects in the hypotheses exist: an effective enumeration of all enumerable semimeasures (Levin), a
universal enumerable semimeasure, and for every measure a random sequence.

## Proof

Fix ω random for μ, so M(ω_{1:n}) ≤ c μ(ω_{1:n}). Every enumerable semimeasure is therefore O(μ) along ω.

1. *Increments of likelihood ratios vanish.* Let ν be a computable measure, σ = μ + ν, P = μ/σ. Under σ the
   process P is a martingale and P(1 − P) + ∑_t (Δ_t P)² is one too. Multiplying by σ,

       τ(x) = σ(x) ∑_{t ≤ |x|} (Δ_t P(x))² + μ(x) ν(x) / σ(x)

   satisfies ∑_a τ(xa) = τ(x), τ(ε) = 1/2. All terms are nonnegative and the formula uses only lower
   approximations of μ, ν and upper approximations in the denominators, so τ is an enumerable semimeasure.
   Hence τ ≤ C μ ≤ C σ along ω, so ∑_t (Δ_t P)² ≤ C on ω. The ratio R = ν/μ = 1/P − 1 is bounded on ω, so
   Δ_t R → 0.
2. *Uniform bound.* M dominates ∑_k ν_k / ((k+1)(k+2)), so ν_k(ω_{1:n}) ≤ C (k+1)(k+2) μ(ω_{1:n}) for all k, n.
   The weights satisfy ∑_k ε_k (k+1)(k+2) < ∞.
3. *Mixture.* By dominated convergence the increments of D/μ = ∑ ε_k ν_k/μ along ω tend to 0. For W the
   terms that are not measures vanish on long strings, so the same argument applies. Since D/μ and W/μ are at
   least the weight of μ, the quotient of consecutive values of D/μ (of W/μ) tends to 1, and that quotient is
   D(ω_t | ω_{<t}) / μ(ω_t | ω_{<t}).

## What is formalized

* Strings over any finite alphabet (as lists with the last symbol first), enumerable functions (r.e.
  subgraph), semimeasures, measures, universal semimeasures, Martin-Löf randomness in Levin's form
  (Definition 5 of [HM07]), effective enumerations of all enumerable semimeasures, D, D̂, W with the
  weights of [HM07]. "Computable measure" means enumerable and a measure, which is equivalent (Section 5 of
  [HM07]).
* W is proved for every family ν̃ with the properties that [HM07] establishes in Lemma 16 and uses in
  Proposition 18: ν̃_k ≤ ν_k, ν̃_k = ν_k if ν_k is a measure, and ν̃_k = 0 on long strings otherwise. The
  family constructed in [HM07] is one of them.
* Closure of the lower semicomputable functions under the operations used in step 1, and Levin's theorem,
  are proved from Mathlib's `REPred`, `Primrec` and `Nat.Partrec.Code`.

## Prior art and scope

* Step 1 is an effective martingale convergence argument of a standard kind (Doob, Schnorr; Vovk 1987 for
  the Hellinger distance). The contribution is the observation that, together with the domination in step 2,
  it settles the ratio question for the incomputable mixture D and for W.
* We searched the papers citing arXiv:0708.2319 and arXiv:0907.0746 that Semantic Scholar lists and that
  were available to us (among them Lattimore and Hutter, TCS 588, 2015; Leike, arXiv:1611.08944; Milovanov,
  arXiv:2005.03467; Miyabe, JSL 2025; Huttegger, Walsh and Zaffora Blando, arXiv:2504.00440, which treats pairs
  of computable measures; the 2025 ILLC thesis "Limits of Solomonoff Induction") and found no statement of the
  result. Hutter, Quarel and Catt, *An Introduction to Universal Artificial Intelligence* (2024), was not
  available to us in full.
* Only the ratio question of problem 4i is settled. Not settled: the convergence rate for W → μ, the rate for
  D → μ, and the existence of a universal semimeasure that converges on all random sequences. The other items
  of the list are not addressed. Already answered in the literature: 4g (Lattimore, Hutter, Gavane,
  arXiv:1107.5531), and 4k follows from bound (17) of arXiv:0709.1516, because the normalization satisfies
  M_norm(a|x) ≥ M(a|x).
* The ratio is taken on-sequence, as in the source. Off-sequence it fails even with probability one (example
  after Theorem 3 of [HM07]).

## Check

```
python tools/lean_check.py submissions/solutions/ARXC-30011/artifacts/unbowedgod-ratio-convergence-lean4/RatioConvergence.lean
```
