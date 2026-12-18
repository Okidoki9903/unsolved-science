# Replication of ARXM-30178 / s66lem — Ruzhansky's conjecture and dimension questions (PR #2925)

## Claim replicated

Merged **solution** `ARXM-30178/s66lem-ruzhansky-affine-fibration-singularities-resolution`
(PR #2925, s66lem, merged 2026-11-30). It completely and unconditionally resolves
Ruzhansky's paper "An open problem in complex analytic geometry arising in harmonic
analysis" (arXiv:0711.0605v1), and corrects a false lower bound in its Theorem 1:

1. **Theorem A:** Ruzhansky's Main Conjecture — every irreducible component of the
   essential singularity locus Omega_sing is a union of affine (n-k)-dimensional
   spaces (proved via a self-contained Purity Lemma, without even assuming
   Gamma = grad psi).
2. **Theorem B:** sharp universal dimension bound
   ceil(n - k + (k-1)/(n-k+1)) <= dim Omega_sing <= n - 2, exact flatness rigidity
   at the lower boundary, and complete resolution for n = 4 (every component is an
   affine 2-plane). Recovers Corollary 1 (n <= 3 or k <= 2 implies Omega_sing empty).
3. **Theorem C:** explicit polynomial families psi_{m,r} = x*sum y_j^2 + u^2 with
   u = z - sum y_j w_j + sum s_l^2, satisfying global (A2), that refute Theorem 1's
   k-1 lower bound (gap m-1 -> infinity, threshold n = 6), refute dim Omega_sing = n-2,
   refute the strong finite-union and (n-2)-affine-space interpretations (exact
   threshold n = 5, parabolic cylinder), plus an exponential family psi_{m,r}^exp
   with arbitrarily large curvature gap, and an audit of Ruzhansky's 7D example
   (coordinate-transposition typo in the printed kernel vectors).

No other PR replicates #2925 (checked: no open PR touches ARXM-30178; only the one
merged submission exists). The solution has no Lean file, so there is no Lean leg;
the replication is the verbatim re-run plus the independent SymPy verification below.

## Leg 1 — verbatim re-run of the author's code: PASS

`verify.py` run verbatim (stdlib only, exact Fraction arithmetic): **ALL
VERIFICATIONS PASSED SUCCESSFULLY** in 0.16 s — 6 psi_(m,r) families, parabolic
cylinder obstruction, 4 exponential families, 7D example audit, Theorem B bounds
for n <= 30.

## Leg 2 — independent verification: 99/99 checks pass

`verify_arxm30178.py`, written only from SOLUTION.md, using **SymPy 1.12** as the
symbolic engine (a genuinely different engine from the author's hand-rolled
Fraction polynomial class). Fresh random points (seed 20261201) and new parameter
values the author's script does not cover.

- **A1 (44 checks): kernel identity + cofactor determinant.** For 9 (m,r) pairs —
  new (3,1), (2,2), (4,0), (1,3), (3,2), (2,3) plus overlap (1,0), (2,0), (1,1) —
  H·v = 0 symbolically, det(H_{-x,-x}) = (-1)^m 2^(2m+2r+1) u^(2m+r) exactly at
  random rational points, and det(H) = 0 (follows from H·v = 0 with v != 0).
- **A2 (18 checks): rank.** rank = n-1 at points with u != 0; rank <= n-(m+r) at
  points on {u = 0} (m+r >= 2); for (1,0) rank <= n-1 only, as Theorem C1 assumes
  m+r >= 2.
- **A3 (9 checks): global (A2) fiber recovery.** At random rational points, the
  level set is recovered exactly as xi + t·v(xi) from the gradient values, and
  grad is constant on the recovered fiber.
- **A4 (18 checks): singular locus + distinct limits.** v(xi) = 0 iff y = 0 and
  z + sum s_l^2 = 0; two approaches with fresh direction parameters give distinct
  projective limits (nonzero 2x2 minor), so kappa is not extendible.
- **A5 (2 checks): Theorem B.** Bound, Corollary 1, n = 4 rigidity, and k = n-1
  sharpness (every d in [ceil(n/2), n-2] realized) verified for n <= 60, all k;
  the Grassmannian dimension inequality rearrangement verified symbolically.
- **A6 (1 check): parabolic cylinder.** psi_{1,1}: Omega_sing = {x2=0, x3+x5^2=0}
  contains no 3D affine space; every affine subspace has dim <= 2 (t^2 coefficient
  forces w5 = 0, then t coefficient forces w3 = 0).
- **A7 (5 checks): exponential family.** psi_{m,r}^exp for (1,1), (2,1), (1,2),
  (2,3), (3,1): H·v = 0 and the cofactor determinant formula
  (-1)^m 2^(2m+r+1) u^(2m+r) prod e^{s_l} at fresh random complex points
  (relative error < 1e-8).
- **A8 (1 check): 7D example audit.** Printed kernel vectors are NOT in ker(D^2 psi_7)
  (typo confirmed); corrected vectors (z/v coordinates swapped) ARE in the kernel;
  grad is constant on the affine 2-plane xi + a·c1 + b·c2; rank 5 at a fresh random
  rational point.
- **A9 (1 check): dummy variables.** Appending b = n-k-1 unused variables keeps the
  realized dimension range inside the Theorem B interval for 5 <= n <= 40, 5 <= k < n.

Two bugs found during the work were in **my own** script (a rank-drop condition
applied outside Theorem C1's m+r >= 2 hypothesis; SymPy `subs` is sequential, so
the 2-plane substitution needed `simultaneous=True` to match the author's
`Poly.compose`). Both fixed; the corrected script passes fully. They did not affect
the original.

## Verdict

The merged solution replicates exactly. Zero discrepancies across the verbatim
re-run and 99 independent checks, including six (m,r) families the author's own
script never tests. Filed as `replication_of` (+40 if merged).

## Files

- `verify_arxm30178.py` — independent verification (SymPy, stdlib + sympy only)
- `replication_results.json` — all 99 checks with details
- `replication_summary.md` — this file
