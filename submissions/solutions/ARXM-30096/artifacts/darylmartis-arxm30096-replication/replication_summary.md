# ARXM-30096 replication — NOELOO6 four-point symmetry (PR #2926)

## Target
Merged **solution** `ARXM-30096/noeloo6-four-point-extremizers-and-interval-rates`
(PR #2926, NOELOO6, merged 2026-11-30): exact four-point, two-color blurred
symmetry number 5/6 (counting) / 5/24 (normalized) with unique extremizer up to
the two natural symmetries (Problem 6.3); explicit convergence bounds to the
continuous optimum for blurred and ordinary colorings (Problem 6.6); a
parity-sensitive bound strengthening Question 7.7; exact two-color values
(q+5)/4 for additive fields of order q ≡ 3 (mod 4). No other PR replicates
#2926 (checked: `git ls-tree origin/main` + open PR list).

## Leg 1 — verbatim re-run
The author's `check.py` runs as-is: **PASS** — "Exact four-point extremizer,
24-cell witness, 14 prime fields and 5 exhaustive groups passed."

## Leg 2 — independent verification (`verify_arxm30096.py`)
Written only from README.md / RATE.md / GROUPS.md, exact rational arithmetic
(`fractions.Fraction`), own Q(√3) arithmetic, own Legendre symbol, own
bitmask exhaustive search. No author code. **40,245 checks, all pass, zero
discrepancies.**

- **A1 four-point extremizer (13 checks).** Seven reflection maxima are
  1/4, (1+1/√3)/2, 5/6, 5/6, 5/6, (1+1/√3)/2, 1/4; max 5/6 counting =
  5/24 normalized. Rigidity identities B = C = 1/3 at the extremizer, and the
  decreasing-polynomial bound 2/3 − 2y/3 − y² − 2y³ > 1/3 at y = 7/24.
- **A2 24-cell witness (6 checks).** Max raw convolution 4,987,766;
  L₂ ≤ 2,493,883/12,000,000 < 5/24.
- **A3 odd groups (39,983 checks).** Character-sum identity
  4·count(s) = q+3+2χ(s) (s ≠ 0), count(0) = 1, and largest symmetric
  monochromatic set = (q+5)/4, for **all 87 primes q ≡ 3 (mod 4) up to 1000**
  (the author sampled 14). Parity-bound arithmetic for N = 4t+1 and the field
  lower bound k²/q > t+1, for t = 1..199.
- **A4 exhaustive small groups (15 checks).** Optimum n//4+2 for n = 3,5,7,9,11
  (direct enumeration) and n = 13 (bitmask enumeration, cross-checked against
  the direct method on n ≤ 11 and on 200 random n = 15 masks).
- **A5 RATE.md proof constants (228 checks).** sinc⁴ integral = 2/3 by
  quadrature; ∫|y|K(y)dy < 5/3 (strictness needs π > 3; at π = 3 the bound is
  exactly 5/3); deficit D ≤ 13/6; blurred error 13/(3rn); Hoeffding union
  bound r(2n−1)/(4nr) < 1; grid-rounding Lipschitz bound 2/Q (200 Monte Carlo
  trials, Q = 10).

## Extension finding (beyond the author's range)
The n//4+2 pattern for exhaustive cyclic-group optima **breaks at n = 15**:
the exhaustive optimum is **6**, not 5 — confirmed by direct enumeration
(2¹⁵ colorings) and by the bitmask enumeration. Extended optima:
n = 13: 5, n = 15: 6, n = 17: 6, n = 19: 6. The author's claim only covered
n ≤ 11, so this does not contradict the submission; it is new data from the
replication.

## Lean leg
Repo `lean-verify` passed on PR #2926 (run 46530879138, 1m30s). Local full
re-run of `tools/lean_check.py` on the merged `IntervalBounds.lean`:
**PASS** — clean compile, no sorry/admit/axiom, axiom audit on 9 declarations:
only propext / Classical.choice / Quot.sound.

## Two bugs found during the work (both in my own script, not the original)
1. Blue = 1 − p was written as (1/2 − a, −b) instead of (1 − a, −b).
2. A hardcoded prime count (80) was wrong; the true count is 87.
Both fixed; the corrected script passes fully.

## Submission
`replication_of: "ARXM-30096/noeloo6-four-point-extremizers-and-interval-rates"`,
contribution type "solution", following the #3195/#3344 pattern.
