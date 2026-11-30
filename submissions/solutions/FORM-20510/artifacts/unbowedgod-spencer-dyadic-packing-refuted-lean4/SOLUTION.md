# Spencer's dyadic packing question: the limit is finite in every dimension

## Target

Demaine, Fleischer, Fraenkel and Nowakowski, *Appendix B: Open problems at the 2002 Dagstuhl Seminar
on Algorithmic Combinatorial Game Theory* (TCS 313, 2004, the source of FORM-20510), Problem 3, asked
by J. Spencer:

> A dyadic box in d dimensions is of the form ∏ I_i where I_i is an interval [a/2^s, (a+1)/2^s],
> 0 ≤ a < 2^s. [...] For d-dimensions, in how many ways can 2^n dyadic boxes of size 1/2^n be chosen so
> that the d-dimensional unit cube be packed? [...] Let the number of ways be f_d(n). It is known that
> f_2(n) ∼ cα^{2^n}. Is it true that lim_{n→∞} f_d(n)^{1/2^n} = ∞?

The same question is Problem 1.3 of Janson, Randall and Spencer, *Random dyadic tilings of the unit
square* (2002): "For d ≥ 3 [...] the asymptotics of the number A_{n,d} of such tilings remains
completely open. In particular, we do not yet know whether, for d ≥ 3 fixed, the 2^n-th root of A_{n,d}
approaches infinity."

## Result

**No.** For every d and n, f_d(n) ≤ 4^{(2^d − 1)·2^n}. So f_d(n)^{1/2^n} never tends to infinity. For
every d ≥ 1 it converges to a finite limit α_d with √d ≤ α_d ≤ 4^{2^d − 1}.

**Corollary (a second published open problem).** Let each dyadic box of volume 2^{-n} be available
independently with probability p, and let p_c(d) be the infimum of the p for which a tiling by available
boxes exists with probability tending to 1. Then p_c(d) ≥ 4^{−(2^d − 1)} > 0 for every d ≥ 1. This answers
open problem (ii) of Angel, Holroyd, Kozma, Wästlund and Winkler, *The phase transition for dyadic
tilings* (Trans. AMS 2014, arXiv:1107.2636): "Is there a phase transition in dimensions d ≥ 4? I.e., is
p_c(d) strictly positive?" They proved p_c(d) < 1 for d ≥ 2 and p_c(3) ≥ 1/8.

## Why the known approach stops at d = 2

In the plane every tiling can be cut in half, so f(n+1) ≤ 2 f(n)² and the root is bounded. From d = 3 on
this fails: six 1 × 1/2 × 1/4 boxes in three directions and two cubes of side 1/2 tile the cube with no
halving plane (AHKWW, Figure 4). The proof below never cuts boxes. It counts tilings of *arbitrary regions*
by boxes of *arbitrary volume*.

## Proof

A box is a product of dyadic intervals, of any volume. Work on the grid of side 2^{-m}. For a set S of
cells in dimension d, put Z_d(S; x) = Σ x^{|T|}, the sum over all tilings T of S by dyadic boxes.

**Theorem.** Z_d(S; x_d) ≤ 1 for every region S and every m, where x_d = 4^{−(2^d − 1)}.

*Dimension 0* is a single point, x_0 = 1.

*Step.* Write x = x_d and y = x/2, so x_{d+1} = y². For a region R in dimension d let τ(R) be the least
number of boxes in a tiling of R. Claim: for every dyadic interval Q, every region S over Q, and every
height u ∈ Q with slice S_u,

    Z_{d+1}(S; y²) ≤ y^{τ(S_u)}.

Induct on Q. If Q is a single cell, a tiling of S is a tiling of S_u and
Σ y^{2|T|} ≤ y^{τ(S_u)} Σ x^{|T|} ≤ y^{τ(S_u)}. Otherwise let K be the set of boxes b such that b × Q
belongs to the tiling. The other boxes tile S ∖ (K × Q) separately over the two halves of Q. Say u lies in
one half and fix any height v in the other half. By induction the two halves contribute at most
y^{τ(S_u ∖ K)} and y^{τ(S_v ∖ K)}. Since τ(S_u) ≤ |K| + τ(S_u ∖ K),

    y^{2|K|} · y^{τ(S_u ∖ K)} · y^{τ(S_v ∖ K)} ≤ y^{τ(S_u)} · y^{|K| + τ(S_v ∖ K)}.

It remains to see that Σ_K y^{|K| + τ(S_v ∖ K)} ≤ 1. Adding to K an optimal tiling of S_v ∖ K gives a
tiling T of S_v with |T| = |K| + τ(S_v ∖ K) and K ⊆ T. Each T arises from at most 2^{|T|} sets K, so the
sum is at most Σ_T 2^{|T|} y^{|T|} = Z_d(S_v; x) ≤ 1. ∎

An n-tiling has exactly 2^n boxes, so f_d(n) · x_d^{2^n} ≤ 1, which is the bound. Putting two n-tilings in
the two halves of the cube gives f_d(n+1) ≥ f_d(n)², so f_d(n)^{1/2^n} is nondecreasing and converges;
f_d(1) ≥ d gives the lower bound √d. The union bound gives Pr(tiling) ≤ f_d(n) p^{2^n} ≤ (p/x_d)^{2^n}.

## Lean

`DyadicPackings.lean` (Lean 4.36.0, Mathlib v4.36.0) proves everything for the actual closed boxes in ℝ^d:

| Statement | Theorem |
|---|---|
| f_d(n)^{1/2^n} does not tend to infinity, any d | `spencer_question_negative` |
| f_d(n) ≤ 4^{(2^d−1)2^n} | `numTilings_le` |
| finite limit in [√d, 4^{2^d−1}] for d ≥ 1 | `exists_limit` |
| packing by 2^n boxes ⇔ interior-disjoint boxes covering the cube | `isTiling_iff_ncard` |
| f_d(n) counts a finite set | `finite_tilings` |
| weighted bound for all regions and all volumes | `good_dim` |
| tiling probability → 0 for p < 4^{−(2^d−1)} | `tilingProb_tendsto_zero` |
| p_c(d) ≥ 4^{−(2^d−1)} > 0 | `criticalProb_pos` |

Check: `python tools/lean_check.py <this folder>/DyadicPackings.lean`.

`count_check.py` (standard library only) counts small cases by brute force: f_2 = 1, 2, 7, 82, f_3 = 1, 3,
24, 1550 and f_4 = 1, 4, 58. The d = 2 values agree with the known sequence. This is a sanity check and
not part of the proof.

## Scope

- Settled: the yes/no question that closes Problem 3, in every dimension, and the order of growth
  log f_d(n) = Θ(2^n) for d ≥ 2.
- Not claimed: an exact formula for f_d(n) or the value of α_d for d ≥ 3. The constant 4^{2^d−1} is not
  optimized and is far from sharp.
- The other nine problems of Appendix B are not addressed.
- The printed limit variable is n, with d fixed, as Janson, Randall and Spencer confirm. If one instead let
  d → ∞, the bound α_d ≥ √d shows that α_d → ∞, so both readings are decided.
- The corollary gives p_c(d) > 0 only. It says nothing about uniqueness of the critical point.
- Novelty was checked by literature search (November 2026), including the works listed as citing the two
  papers above in OpenAlex. No earlier bound of the form C_d^{2^n} for d ≥ 3 was found, and no earlier proof
  of p_c(d) > 0 for d ≥ 4.
