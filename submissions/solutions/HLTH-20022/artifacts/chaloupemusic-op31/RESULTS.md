# HLTH-20022: Open Problem 3.1 for p = 3 (Beverton-Holt with periodic stocking)

**Source.** AlSharawi & Amleh, Palestine J. Math. 5 (2016) 238-249, Section 3.1, Eq. (3.3) and Open Problem 3.1:
"Let {h_n} be a p-periodic sequence of stocking quotas, and {ĥ_n} a permutation of it. How does x̄_av relate to x̂_av?"
- The paper shows that p = 2 is permutation-invariant and that rotations never matter.
- For p = 3 it computes one example: μ = 2, K = 3, h = [1, 2, 2+h] versus [1, 2+h, 2], with difference
  27h(h+1) / (46(11h+103)(5h+46)).

**Result.** For p = 3, Open Problem 3.1 is answered in closed form for Beverton-Holt stocking. Two things are proved:
- for any p, reversing the order of the quotas leaves the trace unchanged;
- for p = 3, an exact formula gives the difference, and its sign.

We found no prior proof (OpenAlex citing works of the 2012 and 2016 surveys, arXiv; checked 2026-11-30).

## Setup
For x_{n+1} = Kμx_n/(K+(μ-1)x_n) + s·h_n (s = +1 stocking, s = -1 harvesting), put u = 1 + (μ-1)x/K = √μ·v and
b_n = (μ+1 + s(μ-1)h_n/K)/√μ. The model becomes v_{n+1} = b_n - 1/v_n, a product of unimodular matrices [[b,-1],[1,0]].

## Lemma (any p)
A p-cycle point is v_i = (λ + Kc(b_{i+1..i+p-2})) / Kc(b_{i..i+p-2}), where:
- Kc is the continuant;
- λ = Π v_i is the dominant root fixed by the trace of the p-step matrix product.

Reversing the order of the quotas transposes the product up to similarity, so the trace and λ are the same.
Kc is palindromic, so in S - S' (S = sum of the v_i) the λ terms cancel.

## Theorem A (p = 3, stocking)
For K > 0, μ > 1, h_i ≥ 0, with γ_i = K(μ+1) + (μ-1)h_i:

    avg[h0,h1,h2] − avg[h0,h2,h1] = K⁴ μ² (μ−1)² (h0−h1)(h1−h2)(h2−h0) / ( 3 · Π_{i<j} (γ_i γ_j − μK²) )

Every factor γ_iγ_j − μK² is positive. So for three distinct quotas, the orientation in which they appear in
cyclically increasing order has the strictly larger average of the globally attracting 3-cycle. The two
orientations tie exactly when two quotas are equal. With μ = 2, K = 3, h = [1, 2, 2+h], the formula gives the
paper's 27h(h+1)/(46(11h+103)(5h+46)).

*Proof.*
- For p = 3 the cycle points are v_i = (λ + b_{i+1})/(b_i b_{i+1} − 1).
- Reversal keeps λ and swaps the roles of the two members of each adjacent pair. So
  S − S' = Σ_cyc (b_{i+1} − b_i)/(b_i b_{i+1} − 1) = (b0−b1)(b1−b2)(b2−b0) / Π(b_i b_j − 1).
  This is an exact rational identity: the numerator is alternating and its degree-5 part vanishes.
- Map back with γ_i = K√μ·b_i and x = K(u − 1)/(μ − 1).

## Theorem B (p = 3, harvesting), conditional
With γ_i = K(μ+1) − (μ−1)h_i and an overall minus sign, the same formula holds **whenever the attracting 3-cycles of
both orientations are positive**.
- In that case every γ_iγ_j − μK² > 0. This follows from b0b1 − 1 = v1v2 + v2/v0 + 1/(v0v1) > 0, and likewise for
  the other pairs.
- So the orientation that is cyclically DEcreasing has the larger average.
- **Not proved:** that positivity of the cycle never depends on the orientation. There were no counterexamples in
  51,843 float cases and about 1,200 high-precision cases.

**Caveat: under harvesting the cycle is not a global attractor, and the order can decide survival.**
Take μ = 2, K = 3, x0 = 677/1000. With quotas [1/10, 1/2, 4/5] the orbit stays positive for 300 exact steps and
approaches the cycle. With the reversed orientation [1/10, 4/5, 1/2] it goes extinct at step 12; the sign is
established in exact rationals. The extinct orientation is the one with the larger cycle average
(difference −5.536·10⁻⁵, as the formula predicts). So for Open Problem 3.3, the largest cycle average and the
largest persistent set can be at odds.

## Scope
- This covers Beverton-Holt with p = 3 only.
- The author agent also derived an identity for p = 4 that settles two of the three orientation comparisons.
  It was checked exactly on 3,000 rational points but **not independently replayed**, so it is not claimed here.
- For p = 4 the third comparison has no fixed sign (both signs occur).
- For p = 5 the maximising order depends on the parameters.

## Verification
| Script | What it does | Result |
|---|---|---|
| `p3_exact.py` | computes the cycle points exactly in Q(√disc), checks each is an exact fixed point and that the orbit closes, then checks Theorem A or B | 1,500 stocking and 1,087 harvesting cases pass; 413 harvesting cases have no real cycle and are skipped |
| `check_by_iteration.py` | written by the orchestrator, independent of the Möbius algebra: iterates the original map and compares with the formula | 3,000 stocking and 3,000 harvesting cases; max relative error 7.5·10⁻⁷; signs agree in all 2,999 and 2,990 non-tied cases |
| `harvest_order_survival.py` | the exact survival example above | survives 300 steps in one orientation, extinct at step 12 in the other |

The orchestrator also checked the cyclic identity in exact rationals on 2,000 cases with 0 mismatches.

An independent contradicter re-derived the change of variables and the equal-λ argument by hand. It confirmed
Theorem A by direct simulation and at 200 digits, including extreme cases: μ − 1 = 10⁻¹², μ = 10⁶, ties and zero
quotas. Its two blocking remarks on harvesting are the condition in Theorem B and the caveat above.
