# Replication of ARXM-30123: sharp partial-matching counts and haffnian minima

**Original:** merged solution `ARXM-30123/noeloo6-sharp-matching-counts-and-haffnian-minima`
(NOELOO6, PR #2912, merged 2026-11-30). No other PR replicates it.

**Claim.** For a simple graph on 2n vertices admitting a fractional perfect matching,
the exact minimum number of k-matchings is C(n,k) for 0 <= k <= K = ceil(2n/3) and 0
above K; the uniform matrix uniquely minimizes the cubic haffnian at every even order
from eight upward (the six-vertex counterexample makes the threshold sharp); and H_k
is strictly convex with the uniform matrix as unique minimizer in an explicit growing
range.

## What was run

1. **Verbatim re-run** of the author's `check.py`: PASS — "26,480 exact factor
   coefficients; cycle enumeration, cubic gaps and Hessians passed."
2. **Independent verification** (`verify_arxm30123.py`, written only from README.md /
   WEIGHTED.md, exact rational arithmetic, no author code): **345,727 checks, all pass,
   zero discrepancies.**
   - A1 cycle factor bound (35): odd-cycle matching polynomials dominate
     (1+x)^(j-1)(1+3x) coefficient-wise, cycles L=3..15, by direct edge-subset
     enumeration (not the author's bitmask rotation).
   - A2 P_h coefficient minima (3,130): min_h [x^k] P_h = C(n,k) for k <= K and 0
     above, n=1..60, with P_h built by direct polynomial convolution (not the
     author's closed-form coefficient sum); strictly above for h > 0.
   - A3 README endpoint table (17): all n<=8 values reproduced exactly
     (n=6: 15, 33, 81; n=8: 28, 51, 81).
   - A4 large-order endpoint comparison (737): P_0(2)/2^K = (27/4)^d (3/2)^r < 9^d
     = C_K(P_d) in exact rationals, n=9..60; endpoint coefficients strictly above
     C(n,K) for h > 0.
   - A5 brute-force factor graphs (341,298): 56,715 factor graphs (disjoint edges +
     triangles + pentagons) exhaustive for n<=5, plus 304 structured/sampled graphs
     at n=6 (including all-edges, all-triangles, triangle/pentagon mixes); every m_k
     is at least the claimed minimum, verified by direct edge-subset enumeration.
     This is an end-to-end check of the headline formula on small orders.
   - B1 two-edge identity (20): 2 H_2(C) = w^2 - sum d_i^2 + sum c_ij^2 on random
     rational symmetric zero-diagonal matrices.
   - B2 cubic identity (20): 6 H_3(A) = 4 sum a_ij^3 - tr(A^3) on random zero-row-sum
     directions.
   - B3 cubic gap (35): gap formula exact on random stochastic matrices
     (n=6,8,10,12); N=8 gap >= E/63 and N>=10 gap >= 7E/18 whenever E > 0.
   - B4 six-vertex counterexample (4): H_3(split) = 29/243 < 3/25 = H_3(U),
     difference 4/6075, by direct enumeration.
   - B5 Hessian identity (40): D^2 H_k = 2 sum_L B_L H_2(A_R) for n=6,8 and
     k=2,3,4, with second derivatives obtained by polynomial interpolation in t
     (not the author's central differences); convexity lower bound verified.
   - B6 extension inequality (180): s H_s(B) >= (N/2 - 2s + 2) H_{s-1}(B) on
     random stochastic matrices; threshold arithmetic N > 8s^2+8s-4 implies
     1 - 2s(2s+1)/D > 0 for s=1..6.
   - B7 zero-trace cubic lemma (200): 200 random exact zero-sum rational vectors
     of length 7 satisfy cubic sum <= M (d-2)/(d-1) times squared sum.
   - B8 uniform values (11): H_k(U) = N!/(2^k k! (N-2k)! (N-1)^k) for N=6,8,10,12
     and k=2,3,4, by direct enumeration.
   - Two bugs found during the work were in **my own** script (structured n=6
     mixes and the random sampler could leave a vertex uncovered, producing factor
     graphs that do not cover all vertices). Both fixed; the corrected script passes
     fully. They did not affect the original.
3. **Lean leg:** the repo's own `lean-verify` passed on PR #2912. Local full re-run of
   `tools/lean_check.py` on the merged `MatchingBounds.lean`: **PASS** — clean compile,
   no sorry/admit/axiom, axiom audit on 14 declarations: only propext /
   Classical.choice / Quot.sound.

## Verdict

The merged solution replicates exactly. Zero discrepancies across 345,727 independent
checks plus the verbatim re-run and a full local Lean compile.
