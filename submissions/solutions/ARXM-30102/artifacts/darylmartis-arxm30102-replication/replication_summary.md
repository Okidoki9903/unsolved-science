# ARXM-30102 replication — s66lem (PR #2921)

## Claim replicated

Merged **solution** `ARXM-30102/s66lem-matsumura-problem-4-6-hirzebruch-blowup-tangent-bundle`
(PR #2921, s66lem, merged 2026-11-30): complete, unconditional resolution of
Matsumura's Problem 4.6 (arXiv:2211.09153v1, §4) on pseudo-effective (= almost nef,
Proposition 4.1) tangent bundles of blow-ups of Hirzebruch surfaces F_e:

- **Theorem 1 (general points).** Bl_m(F_e) at m general points has strongly
  pseudo-effective T_X iff m ≤ 4, for every e ≥ 0.
- **Theorem 2 (special 4-point blow-ups).** Every 4-point blow-up of every F_e
  (general or arbitrarily special) and every 4-point iterated / infinitely near
  blow-up of F_e (e ≥ 3) has strongly pseudo-effective T_X.
- **Theorem 3 (fiber-count dichotomy).** r ≥ 5 fibers hit ⇒ never strongly
  pseudo-effective; e ≥ 1, r ≤ 4, r_out ≤ e ⇒ strongly pseudo-effective for
  arbitrarily large m (K_X² = 8 − m → −∞); plus the F_0 grid theorem.

## Leg 1 — verbatim re-run

The author's `verify.py` (copied verbatim from the merged submission) runs as-is
under `python3 -O -W error`: **PASS** — "Picard/h0 OK | 133 iterated 4-pt fiber
profiles OK | 226 F_0 4-pt configs OK | F_1/F_2 identities OK | r>=5 obstruction
polynomials OK | 45 Kim-Kim separation pairs & F_0 2x4 grid OK" (0.17 s).

## Leg 2 — independent verification (own code, from SOLUTION.md only)

`verify_arxm30102.py` was written only from the statements in SOLUTION.md, in
exact rational arithmetic (stdlib `fractions` + SymPy over QQ); no author code
was used. **1,083 checks, all pass, zero discrepancies.**

- **Picard/h0 (398):** intersection form rebuilt from C0² = −e, C0·F = 1, F² = 0,
  E_i² = −1; K_X² = 8 − m, −K_X·F = 2, T_f = −K_X − 2F, h0(2C0+eF) = 3 (e=0) /
  e+2 (e≥1), for e = 0..12, m = 1..9.
- **Theorem 3(2) decomposition (261 random configs):** T_f = μ*C0 + C̃0 +
  (e−r_out)F + Σ F̃_j + Σ E_i verified as divisor classes for random e, r, m,
  fiber assignments and C0-membership with r_out ≤ e.
- **Conic bundles (12):** F_2 pair T_g1 + T_g2 = 0; F_1 subcases 1.2b, 1.2c,
  1.3c (T_f + T_g sums) and the F_0 2×4 grid (K_X² = 0), all recomputed from
  the prose with T_g := −K_X − 2g and conic-bundle checks g² = 0, g·(−K) = 2.
- **Fiber trees (133 profiles):** iterated blow-up dual trees enumerated by
  recursive blow-up-*sequence* enumeration over dict graphs (different
  algorithm from the author's iterative set expansion). Per-k state counts
  {1: 1, 2: 3, 3: 15, 4: 105}; total profiles over all partitions of 4 is
  exactly **133**, matching the author's count; every tree satisfies the
  component/node coefficient bounds and weight ≤ k/2, and every profile has
  total weight ≤ 2.
- **F_0 configs (226):** all 4-point configurations enumerated via
  restricted-growth-string partitions (different method from the author's
  recursive set partitions); matching existence and conic-bundle weights ≤ 2
  checked for every valid configuration. Count is exactly **226**, matching
  the author's count.
- **Obstruction polynomials (8 random SymPy configs):** my own random test
  data (e ∈ {2,3,6,7,12}, random rational points and targets) with the
  SOLUTION.md formula k = 2e+5+d, d = max(5, m+1). Lagrange interpolant P
  (deg ≤ 4), random Q of degree ≤ d through the target value; verified degree
  bounds for |2C0+kF|, exact tangency/smoothness at all 5 points,
  F(x_i,y) = (y−y_i)², target point on the curve, discriminant B²−4AC =
  −4QΠ squarefree (SymPy gcd), and destabilizing quotient degree −1.
- **Kim–Kim separation (45 pairs):** e = 4..12, 5 ≤ m ≤ e+1, each big per
  Kim–Kim and not strongly pseudo-effective per Theorem 1.

## Lean leg

None: the merged submission contains no Lean file (only a formalization
blueprint in SOLUTION.md §7), so there is no Lean artifact to re-run. The
merged PR #2921 passed both repo CI checks (chem-bio-verify, validate-and-verify).

## Verdict

**REPLICATES EXACTLY.** Verbatim re-run passes; independent re-implementation
from the statements alone reproduces every headline number (133 profiles,
226 configs, 45 separation pairs) and all identities, with zero discrepancies.
