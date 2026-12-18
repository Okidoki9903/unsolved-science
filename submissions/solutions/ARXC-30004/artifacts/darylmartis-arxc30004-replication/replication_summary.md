# Replication of ARXC-30004 (NOELOO6, PR #2919) — summary

## Claim replicated

Merged **solution** `ARXC-30004/noeloo6-sharp-planar-integer-disk-grids`
(PR #2919, NOELOO6, merged 2026-11-30): the worst-case grid side for
disk-intersection representations of an $n$-vertex simple planar graph is
$2^{\Theta(n)}$. The lower bound holds for integer centers and arbitrary
real radii on bipartite planar graphs of maximum degree four and bounded
pathwidth (once-subdivided square cylinders $G_L$); the upper bound gives
integer centers and integer radii, strict edge overlap, no triple
intersection, no covered centers, and an explicit rounding precision.
Explicit binary integer center lists need $\Theta(n^2)$ total bits in the
worst case. No other PR replicates #2919 (checked — no duplicate).

## Leg 1 — verbatim re-run of the author's check.py

`python3 check.py` (the merged artifact, unmodified): **PASS** —
"42,708 unordered disk pairs checked exactly over 12 cylinders".

## Leg 2 — independent verification (own code, from README.md / UPPER.md only)

`verify_arxc30004.py` rebuilds the cylinder model from the README
description and re-derives every quantitative step with exact integer
and rational arithmetic. No author code was read or reused.
**10/10 checks pass, zero discrepancies.**

- **B1 model** — 42,708 unordered pairs over L = 1..12: disk count
  12L−4, edge count 16L−8, strict overlap exactly on edges, disjoint
  non-edges, no covered centers (d² > max(a,b)²).
- **B9 graph** — G_L is bipartite, connected, max degree 4 (exactly 4
  once interior layers exist, L ≥ 3; L = 1 is a subdivided C4, degree 2;
  L = 2 has only end layers, degree 3).
- **B2 max-norm** — every disk stays outside the open square of radius
  29u (spokes, exact) and inside the closed square of radius 300u
  (corners, exact); layer gap 300u/100 = 3u < 29u, so layers with index
  difference ≥ 2 are disjoint.
- **B3 area step + bit count** — 256·inner ≤ 255·outer verified on a
  rational grid; radius factor (256/255)^(j/2); sum of per-layer
  max-coordinate bit lengths 34, 52, 73, 98, 126, 157, 192, 230, 271,
  316 for L = 3..12 — ratios track (L/(L−1))² within 15%, i.e.
  quadratic growth, matching the Θ(n²) claim.
- **B4 contact gap** — (s+2r/3)² − (s²+2rs) = (2r/3)(2r/3 − s) ≤ 0 for
  r ≤ s, exact on a rational grid; a third disk stays ≥ 2r/3 from the
  contact point P.
- **B5 shield segment** — max(t, 2r/3 − t) ≥ r/3 for t ∈ [0, 2r/3],
  exact; every point of a tangent-center segment has clearance ≥ r/3.
- **B6 rounding margins** — edge: 2r/100 < 2r/50 (strict overlap kept);
  nonedge: r/10 + r/50 = 6r/50 < 2r/3 (disjointness kept); center moves
  r/100 < r ≤ (a+b)/2 (no covered center).
- **B7 no triple** — (a+δ)²+(b+δ)²+(a+δ)(b+δ) < (a+b)² for δ = r/10,
  a,b ≥ r, on a rational grid (min gap 37/100); sufficient condition at
  a = b = r: 1 > 0.63, exact.
- **B8 templates** — 210 template decisions at scales 1 and 10 over
  the 12-disk base list, reproduced in Python from the README values
  (the finite reduction behind the Lean `cylinder_templates` decide).

Two bugs found during the work were in **my own** script (degree
expectation for L = 1 and L = 2, which have no interior layers). Both
fixed; the corrected script passes fully. They did not affect the
original.

## Leg 3 — Lean

The repo's own `lean-verify` **passed** on PR #2919 (run 46529108140,
1m44s), as did chem-bio-verify and validate-and-verify. Local full
re-run of `tools/lean_check.py` on the merged `DiskBounds.lean`:
**PASS** — clean compile, no sorry/admit/axiom, axiom audit on 11
declarations: only propext / Classical.choice / Quot.sound. This is a
full local compile, stronger than the LP24/ARXC cases where the local
compile didn't finish.

## Files

- `verify_arxc30004.py` — independent verification script (stdlib only)
- `replication_results.json` — per-check results
- `replication_summary.md` — this file
