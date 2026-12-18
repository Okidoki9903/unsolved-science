# Path 2 filter on PSL(2,7) — notes

## Headline (computed 2026-11-30, `filter-psl27.py`, stdlib only)

- **Group:** PSL(2,7), |G| = 168, built as GL(3,2) acting on the 7 nonzero
  vectors of F₂³. n = 2|G| = 336; the 15% M3 bar is **k ≥ 51**.
- **Generating trinomials: 19,152** (of 27,722 ordered (u, v) candidates with
  u, v ≠ 1, u ≠ v).
- **Nullity set: {7, 8, 13, 14, 15, 16, 21, 22, 23, 24, 30}** — histogram
  {7: 2016, 8: 2352, 13: 3024, 14: 2016, 15: 4032, 16: 2016, 21: 1008,
  22: 336, 23: 1008, 24: 336, 30: 1008}. Max nullity 30, so the nullity bound
  alone (k ≤ 2·30 = 60) does NOT close PSL(2,7) at the filter level — the
  pair search decides it.
- **Abelianization trivial, confirmed by computation:** the subgroup generated
  by all commutators has order 168 (PSL(2,7) is simple), so all nullity comes
  from higher blocks.
- **Maximum k: 16, best rate 16/336 = 4.76%.** **15% bar (k ≥ 51): NOT reached.**
  PSL(2,7) closes as an M3 candidate at the 1×1 scalar weight-(3,3) level.
  The maximum is extremely degenerate: **1,016,064 ordered index pairs**
  achieve k = 16. Best self-pair k = 16 (a self-pair attains the max).
- **Distance (exact, weights 1–3): all five reported top pairs have d = 2**
  (weight-2 logicals in both sectors). PSL(2,7) fails on rate AND distance —
  worse than A5 (two d > 3 pairs at k = 8) and AGL(1,8) (all top pairs
  d > 4 at k = 9). The five reported top pairs all share a = (10, 36);
  the other k = 16 pairs were not distance-checked.

## Best pairs (k = 16, n = 336)

Representative indices (group elements as GL(3,2) permutations of 7 points,
0-based); a = 1 + u + v, b = 1 + u′ + v′:

| a | b | d |
|---|---|---|
| (10, 36) | (10, 36) self-pair | 2 (X-logical qubits 0, 168; Z-logical 0, 168) |
| (10, 36) | (10, 40) | 2 (qubits 18, 170) |
| (10, 36) | (10, 81) | 2 (qubits 2, 176) |
| (10, 36) | (10, 91) | 2 (qubits 10, 178) |
| (10, 36) | (10, 120) | 2 (qubits 16, 184) |

Every witness has the form (j, j + 168): one qubit in each block at the same
group position. Structural note (proved): for any self-pair a = b, the vector
(e₁, e₁) lies in ker H_X and ker H_Z, since column 0 of L(a) and of R(a) are
both the vector a, and likewise for the transposes, so the two contributions
cancel in characteristic 2. Whether it is a genuine logical (not a
stabilizer) is computed, not general — here it is genuine for the checked
pairs.

## How k was computed (no semisimplicity assumed)

F₂[PSL(2,7)] is non-semisimple (2 | 168), so the Wedderburn formula does not
apply. For H_X = [L(a) | R(b)], H_Z = [R(b)ᵀ | L(a)ᵀ], k = 336 − rank(H_X) −
rank(H_Z), with the exact identities

- 168 − rank(H_X) = dim(ker L(a*) ∩ ker R(b*)),
- 168 − rank(H_Z) = dim(ker R(b) ∩ ker L(a)),

where a* = 1 + u⁻¹ + v⁻¹. Both follow from rank-nullity on the transpose map
(transpose of left/right multiplication is multiplication by the
inverse-element element). The script computes k from kernel intersections and
validates it against direct binary ranks.

## Pair search (exact, kernel-signature grouping)

pair_k(ia, ib) depends only on the 4-tuple (ker L(a*), ker R(b*), ker R(b),
ker L(a)), so indices sharing the same canonical 4-tuple give identical k.
19,152 generating trinomials collapse to **9,100 distinct signatures**
(2,380 distinct kerL subspaces). Pairs are computed once per signature-group
pair, pruned by the nullity bound k ≤ 2·min(ν(a), ν(b)) from the top down,
with a memoised intersection-dimension cache (the uncached v2 run was killed
mid-search at level 30 as too slow; v2.1 resumes from the checkpoint and
caches intersections).

## Validation (all inside the script)

- Group table: GL(3,2) action faithful (168 distinct permutations);
  associativity/identity/inverse sampled; closure checked.
- Kernel-intersection k matches direct binary rank (build H_X, H_Z, rank) on
  200 sampled pairs; H_X H_Zᵀ = 0 asserted on those samples.
- Top pairs re-checked by direct binary rank; all match.
- Fast RREF (lowest-set-bit pivoting + descending back-substitution) verified
  against a naive GF(2) elimination on 300 random matrices (rank, kernel,
  reduced form).

## Run history

- v1 (2026-11-30): killed by a runtime restart after ~18 min with no output
  (buffered stdout, slow sorted()-per-row RREF, redundant rank recomputation).
- v2: faster RREF, unbuffered output, checkpoint after the nullity loop
  (`filter-psl27-checkpoint.json`, 27.9 MB); killed mid pair-search at level
  30 (254k group pairs uncached, too slow).
- v2.1: memoised inter_dim; resumed from checkpoint; **completed in 45m05s**
  (36m31s user time). Pair search: **9,056,768 distinct intersections
  computed, 100,226,560 cache hits**. Levels processed 30, 24, 23, 22, 21,
  16, 15, 14, 13; stopped at level 8 (2·8 = 16 ≤ best_k = 16), which is exact
  for the maximum — levels ≤ 7 cap at k ≤ 14 and cannot tie or beat 16.

## What it means for M3

PSL(2,7) closes at weight-(3,3). The collapse is the worst yet in the Path 2
series: max nullity 30 (the highest seen — A5 topped at 12, AGL(1,8) at 12,
AGL(1,16) at 32) folds down to k = 16 (4.76%), and every reported top pair
is distance 2. Three separate failure modes are now on record:

- A5: rate 6.67%, two pairs escape d = 2 but nothing near 15%.
- AGL(1,8): rate 8.04%, all top pairs d > 4 — clears distance, fails rate.
- PSL(2,7): rate 4.76%, all top pairs d = 2 — fails both.

The bottleneck is kernel alignment, not single-trinomial nullity: the
largest kernels (ν = 30) intersect in at most 8 dimensions per sector.
The 1×1 scalar weight-(3,3) route is nearly exhausted — the groups Neon
named are closing one by one (A5, SL(2,3)×C_m, AGL(1,2^m), now PSL(2,7)).
What is left on that route: PSL(2,11) (n = 1320, a much more expensive run),
C₁₁⋊C₅, and C₂₁⋊₄C₃, plus the Mersenne/Frobenius verifications already
running. If those close too, M3 has to move off the 1×1 scalar weight-6
route entirely — rectangular 2×4 base (20% design rate, binomial-cycle
obstruction to beat) or relaxing check weight, as in Hong's weight-9
five-block ZSZ-LP family (arXiv:2607.27644).

Note on the histogram: every nullity count is a multiple of 168 (2016,
2352, 3024, 4032, 1008, 336) — consistent with nullity being constant on
conjugation orbits of trinomials, all of full size 168.
