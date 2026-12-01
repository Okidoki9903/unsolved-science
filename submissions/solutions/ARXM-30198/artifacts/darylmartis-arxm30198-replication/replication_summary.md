# ARXM-30198 replication — NOELOO6 (PR #2932)

## Claim replicated

Merged **solution** `ARXM-30198/noeloo6-sharp-sphere-projection-dimension-and-crystal-bounds`
(PR #2932, NOELOO6, merged 2026-11-30), two theorems from Petrunin
(arXiv:2510.11908, Problems 5 and 14):

- **Problem 14 (sphere projections).** For n ≥ 2 an open projection of an
  embedded closed ball onto Sⁿ exists iff the fiber dimension k ≥ 2. The
  circle S¹ admits none in any finite fiber dimension. Explicit quadratic
  openness modulus, with the exponent sharp for the author's cap family
  when n ≥ 3. Extends the accepted (n,k) = (2,2) four-ball result
  (unbowedgod's Lean solution, which this submission supersedes).
- **Problem 5 (crystallographic bounds).** For a cyclic prime-power point
  group P of order p^a: Σ_[F] p^⌊d(F)/(p−1)⌋ ≤ p^⌊n/(p−1)⌋ ≤ 2ⁿ over
  conjugacy classes of maximal finite subgroups; sharp when n ≥ p−1.
  For split signed-permutation point groups: Σ_[F] 2^d(F) ≤ 2ⁿ.

## Leg 1 — verbatim re-run

The author's `check.py` (copied verbatim from the merged submission)
runs as-is: **PASS** — "1986 exact cap perturbations; six affine
fixed-set trees; three cyclotomic blocks".

## Leg 2 — independent verification (own code, from README/CRYSTALS.md)

`verify_arxm30198.py` was written only from the statements in
README.md and CRYSTALS.md, in exact rational arithmetic; no author code
was used. **1,178 checks, all pass, zero discrepancies.**

- **A1 Householder (246):** R_h is an involution and an isometry,
  R_h(N) = h, denominator ⟨N+h, N+h⟩ ≥ 2; n = 2..6, random rational h.
- **A2 Cap bound (687):** max(p·h₊, p·h₋) ≥ −1/2 + ρ²/4 with
  |h − h_±| = ρ and |z_± − z| ≤ ρ, h_± on the upper hemisphere.
- **A3 Sharpness (9):** feasibility forces |z′|² ≥ 1 − (1+2δ)⁻² ≥ δ,
  so the required parameter displacement is √δ, not O(δ); the base
  point itself moves O(δ).
- **A4 Minimum-height identities (32):** the open/closed sublevel set
  identities {y : height(s y) < a} = f″{x : height x < a} (the formal
  core of the k = 1 impossibility argument) on finite toy models.
- **A5 Circle obstruction (3):** exp restricted to [0,1] is not open at
  the endpoint — the mechanism behind the finite-π₁ necessity.
- **B1 Cyclotomic block (25):** det(I−B) = p, B^p = I, Φ_p(B) = 0,
  fixed-point count p on the quotient torus; p = 2,3,5,7,11.
- **B2 Sharpness construction (48):** block-diagonal cyclotomic action
  has exactly p^b fixed components and the weighted sum attains
  p^⌊n/(p−1)⌋ (equality); fixed subspace dimension r.
- **B3 Weight tree (24):** quarter-turn actions on (R/Z)³, grids 4/6/8:
  terminal weight ≤ 8, 4 parents, 0 or 2 children, 3 terminal orbits —
  matching the author's reported counts.
- **B4 Signed-permutation bound (18):** Σ_[F] 2^d(F) ≤ 2ⁿ over maximal
  finite subgroups (n = 2,3), disjoint projected flats, and inversion
  attaining 2ⁿ.
- **B5 Comparisons (86):** p ≤ 2^(p−1) and p^⌊n/(p−1)⌋ ≤ 2ⁿ.

Two bugs found during the work were in **my own** script, not the
original: a wrong upper-bound constant in A3 (forced displacement is
< 4d, not < 2d) and a determinant taken over the full matrix including
the identity remainder block in B2 (the component count comes from the
cyclotomic part alone). Both fixed; the corrected script passes fully.

## Lean leg

- The repo's own `lean-verify` **passed** on PR #2932 (run 46533428680,
  1m27s), as did chem-bio-verify and validate-and-verify.
- Local full re-run of the repo's `tools/lean_check.py` on the merged
  `GalleryBounds.lean` (byte-identical copy): **PASS** — clean compile,
  no sorry/admit/axiom, axiom audit on 56 declarations: only
  propext / Classical.choice / Quot.sound. This is a full local compile,
  stronger than the repo CI leg alone.

## What is NOT claimed

The topology (openness at the product boundary, the covering-lift
argument for finite π₁, the path-lifting for terminal components) is
proved in the written text, not in the Lean file — same as in the
original submission. The independent leg verifies the quantitative and
combinatorial content (cap bound, sharpness, counting) exactly.

## Submission

PR #3306 is the round-4 replication (ARXC-30003); this is round 5.
Contribution type "solution" with
`replication_of: "ARXM-30198/noeloo6-sharp-sphere-projection-dimension-and-crystal-bounds"`,
following the #2254 / #3187 / #3195 pattern. +40 if merged.
