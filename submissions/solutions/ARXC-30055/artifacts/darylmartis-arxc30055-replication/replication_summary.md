# Replication of ARXC-30055 / NOELOO6 — sparsest symmetry and cycle minimax (PR #2902)

## Claim replicated

Merged **solution** `ARXC-30055/noeloo6-sparsest-symmetry-and-cycle-minimax` (PR #2902,
NOELOO6, merged 2026-11-30). Three parts:

1. **Minimum-edge theorem** (Problem 3.3 sharpened): among connected signed graphs
   with symmetric spectrum and without sign symmetry, the minimum number of edges is
   no example for orders 1–5, `n+2` for n = 6, 7, 9, and `n+1` for n = 8 and n ≥ 10.
2. **Cycle-sign minimax** (after Proposition 3.27): for odd L ≥ 3, the petal family
   (central L-cycle with an L-cycle at each vertex) has the unique minimizer
   (up to switching and global negation) signing the center positive and all L outer
   cycles negative — so even the best division into opposite-sign pairs is suboptimal;
   for 2k odd cycles sharing one common hub, opposite signs within each equal-length
   pair do minimize the spectral radius. Book-graph optimum: spectral radius
   (1+√(1+4(m+|t|)))/2, minimum exactly when |t| = m mod 2; the strict target
   ρ_σ < 2√(ρ_G−1) fails precisely when m = 1, 15 or m ≥ 17.
3. **Seidel** (Problem 3.34): the proposed order-15 chain graph switches to the
   regular complete tripartite graph K_{5,5,5}; in the connected chain family there
   are exactly three distinct Seidel eigenvalues iff k = 2 and s_1+t_2 = t_1 = s_2,
   in which case the graph switches to K_{m,m,m}.

No other PR replicates #2902 (checked: no open PR touches ARXC-30055; only the two
merged submissions exist). The k-sandhu book-graph refutation is a different,
earlier submission on the same problem, not a replication of #2902.

## Leg 1 — verbatim re-run of the author's code: PASS

- `sparse.py`: PASS, exit 0. Orders 1–5: 1, 1, 5, 78, 3453 labeled normalized
  signatures. Orders 6, 7, 9: all 27, 164, 9211 eligible core attachment histories
  excluded — exactly the counts in the README.
- `check.py --catalog ge10c.g6`: PASS, exit 0, in ~1 s, including the independent
  nine-vertex graph6 census (797 graphs, 130 bipartite, 2668 signings tested,
  204 with symmetric spectrum, each with a sign reversal). The catalogue file was
  fetched from McKay's site and its SHA-256 matches the README exactly
  (`cbebf320a2ab7f39c018bed0316d43a7653e8a89c8ab26b1638d736023090215`).

## Leg 2 — independent verification: 40/40 checks pass

`verify_arxc30055.py`, written only from README.md / MINIMAX.md / SEIDEL.md, with
own Faddeev–LeVerrier characteristic polynomials, own backtracking automorphisms,
own matching enumeration by brute-force edge subsets, own exact-rational spectral
radii (bisection on the all-roots-below predicate), and sympy only for factoring
characteristic polynomials over QQ when counting distinct Seidel eigenvalues.
No author code imported or reused. Full log: `verify_final.log`.

- **A1 — orders 1–5 exhaustive (6 checks).** All labeled connected graphs, all
  spanning-tree-normalized signings; spectrum symmetry tested by vanishing odd
  characteristic coefficients, sign symmetry by automorphism + switch propagation.
  Signature counts match the author's exactly (1, 1, 5, 78, 3453). Zero examples.
- **A2 — orders 6, 7 brute force (2 checks).** Every connected non-bipartite graph
  with n+1 edges (5,220 at n=6; 139,755 at n=7), every normalized signing
  (20,880 / 559,020), triangle-trace filter, then full characteristic-polynomial
  and sign-symmetry tests. Zero examples. (Bipartite graphs are excluded by the
  README's own observation that switching one part negates them.)
- **A3 — order 9 core census (1 check).** Own core generator (theta / figure-eight /
  dumbbell) plus leaf attachments: 82,730 distinct labeled graphs from 37 cores
  (a superset of the author's 9,211 histories — all theta cores, deduplicated).
  1,699 matching-polynomial equalities between equal-length odd cycles; every one
  admits an automorphism exchanging the two cycles. Zero violations.
- **A4 — constructions (16 checks).** n=6 base: char poly x⁶−8x⁴+17x²−9, deletion
  x⁵−6x³+6x, no sign reversal, 8 = n+2 edges. Pendant extensions at vertex 2
  (n=7: x⁷−9x⁵+23x³−15x; n=9: x⁹−11x⁷+40x⁵−55x³+24x), both symmetric with no
  sign reversal, n+2 edges. n=8 bow (9 = n+1 edges) and n=10 theta (11 = n+1
  edges), both symmetric with no sign reversal.
- **A5 — book graphs (3 checks).** Closed-form radii verified against my own
  characteristic polynomials + bisection for m = 1..17. Exact integer comparison
  (no floats) of ρ_σ < 2√(ρ_G−1): the strict target fails exactly at m = 1, 15, 17,
  and at every m = 18..50. Tree obstruction: star K_{1,3} has radius √3,
  switching-invariant, and 49 ≥ 48 proves √3 < 2√(√3−1) is false.
- **A6 — Seidel (8 checks).** The order-15 chain graph (blocks 1,5,5,4) switched on
  X₁∪Y₁ is regular of degree 10 and exactly K_{5,5,5}; its Seidel characteristic
  polynomial factors as (x+1)¹²(x+6)(x−9)² — eigenvalues −1 (×12), −6, 9 (×2).
  Chain classification confirmed on four cases: two equal-size k=2 cases give
  exactly 3 distinct Seidel eigenvalues; a non-equal k=2 case gives 4; a k=3
  case gives 6.
- **A7 — minimax (4 checks).** Petal family: for L=3 and L=5 the unique minimizer
  (up to switching/negation) is all outer cycles negative — radii strictly decrease
  with the number of negative outers. For L=3 the optimum is exactly (1+√17)/2
  (char poly divisible by x²−x−4). Hub bouquet (two triangles, one hub): among all
  64 edge signings the minimum spectral radius is attained by exactly the 32
  opposite-sign-pair signings; no unpaired signing attains it.

Two bugs found during the work were in my own script (a largest-root bisection
that assumed the wrong sign pattern below the largest root, fixed by bisecting on
the all-roots-below predicate via Taylor coefficients; a spectral radius that used
only the largest root instead of max(λ_max, −λ_min), which mis-ranked the hub
bouquet's negated classes). Both fixed; the corrected script passes fully. They
did not affect the original submission.

## Leg 3 — Lean: PASS

Repo's own `lean-verify` passed on PR #2902 (1m52s). Local full re-run of
`tools/lean_check.py` on the merged `SignedCertificates.lean`: **PASS** — clean
compile, no sorry/admit/axiom, axiom audit on 24 declarations: only propext /
Classical.choice / Quot.sound.

## Verdict

**Replicates exactly. Zero discrepancies across all three legs.** The minimum-edge
table, the book-graph failure set, the K_{5,5,5} switch, the chain classification,
and both minimax claims all check out with independent code.

## Files

- `verify_arxc30055.py` — independent verification (run: `python3 verify_arxc30055.py`)
- `replication_results.json` — all 40 check outcomes
- `replication_summary.md` — this file
