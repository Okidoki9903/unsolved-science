# AGL(1, 2^m) Path 2 filter — verified facts

Script: `filter-agl.py` (stdlib only, deterministic). Exact stdout:
`filter-agl-results.txt`. Total runtime ~13 s.

## Headline

- **m = 3, AGL(1,8): |G| = 56, n = 112, 15% bar k >= 17.** Max k = **9**
  (8.04%) — the bar is NOT reached. Best self-pair k = 6. The five top
  pairs (all k = 9, a = (8,17)) survive the exact weight 1–4 sieve: **d > 4**
  in both sectors. So AGL(1,8) clears the distance-2 trap but fails rate.
- **m = 4, AGL(1,16): |G| = 240, n = 480, 15% bar k >= 72.** Max single-
  trinomial nullity is **32 < 36**, so the filter is EMPTY and the route is
  **CLOSED at weight-(3,3) by exact proof**: k <= 2*35 = 70 < 72 for every
  pair. No distance claimed (no rate hits).

## Neon's design — everything checkable verified

- Generating trinomial counts: **1,344 of C(55,2) = 1,485** (m = 3) and
  **23,040 of C(239,2) = 28,441** (m = 4). Maximal-subgroup generation test
  agrees with brute-force BFS closure on ALL pairs in both cases.
- Aut(G) orbits: **9** (m = 3), **26** (m = 4); Aut + left-shift orbits:
  **5** and **10** — exactly Neon's numbers.
- **Nullity-12 claim for AGL(1,8): CONFIRMED.** Nullity set is {0, 12},
  histogram {0: 1,008, 12: 336}. Computed directly for all 1,344 trinomials
  and cross-checked against the orbit-weighted histogram (identical).
- m = 4 nullity set {0, 24, 32}, histogram {0: 14,400, 24: 5,760,
  32: 2,880} (orbit reps; direct nullity matches on 200 sampled pairs).
- **Both ranks required: confirmed.** rank(H_X) != rank(H_Z) on 10 of 20
  sampled m = 3 pairs — doubling one rank would give wrong k.
- Derived subgroup orders 8 (m = 3) and 16 (m = 4): abelianization C_7 /
  C_15, as claimed. Field polys x^3+x+1 and x^4+x+1 verified primitive
  (omega = 2 generates F_Q^× in both cases).

## Method and validation

- Direct binary linear algebra throughout (non-semisimple groups; no
  Wedderburn formula). k via kernel intersections (validated against direct
  binary H_X/H_Z ranks) and H_X H_Z^T = 0 asserted on samples.
- **A bug the validation caught and fixed:** the first version of `pair_k`
  used ker R(b) instead of ker R(b*) in the H_X term. The 20-pair direct-rank
  validation assert fired immediately; after the fix (matching filter-a5.py
  exactly), all sample and top-pair direct checks pass.
- Pair search is exact: a fixed to one Aut-orbit representative per surviving
  orbit, b over all survivors, processed by descending min-nullity with the
  A5 early stop (2t <= best_k). Every ordered pair is Aut-equivalent to a
  swept pair, so the maximum is exact, not sampled.
- Distance sieve (weights 1–4, both sectors) on the five top m = 3 pairs:
  d > 4 everywhere. Independent validation: (a) a self-pair positive control
  — exhaustive brute force over all weight-2/3 vectors finds d = 2 in both
  sectors, as expected; (b) exhaustive weight-2/3 brute force on two top pairs
  finds no logical, agreeing with the sieve; (c) kernel enumeration of
  ker L(a) / ker R(b) (dim 12) finds no pure-block (4,0)/(0,4) weight-4
  logicals in those pairs. The mixed-split weight-4 check rests on the
  meet-in-the-middle implementation, whose weight-2/3 machinery is the same
  code validated by (a) and (b).

## What it means for M3

- The AGL(1, 2^m) generating-trinomial route is closed at practical sizes:
  m = 3 fails rate (9/112) despite clearing d > 4; m = 4 fails the filter
  outright (max nullity 32 vs 36 needed). The m = 3 top pairs are the second
  demonstration (after A5's two d > 3 pairs) that the non-semisimple route
  can clear the distance-2 trap — but 8.04% is barely half the rate bar.
- The lesson from A5 repeats and sharpens: high single-trinomial nullity
  (12 here, 12 on A5) collapses under kernel intersection (k = 9 here,
  k = 8 on A5). The bottleneck is kernel alignment, not single-trinomial
  nullity.
- **Next families (A5, PSL(2,7), SL(2,3) x C_m already tested — not these):**
  the Mersenne/Frobenius families C_7 ⋊₂ C_3, C_73 ⋊₈ C_3, C_31 ⋊₂ C_5
  (Neon prompt `neon-m3-path2-mersenne.md` already written); PSL(2,11)
  (n = 1,320, the next simple group after PSL(2,7)); non-split extensions
  such as Q_8 ⋊ C_{3m}; and the rectangular 2×4 base question
  (`neon-m3-path4-2x4.md`). The AGL result also motivates asking whether
  any even-order family can beat the kernel-intersection collapse, or whether
  the 1×1 scalar weight-6 route closes entirely (Neon's stated falsifier).
