# `exact_numeric_verifier` — specification

**Scope:** the verifier both Unsolved Science catalog entries MATH-10109
("The largest cap set function of n in F3^n") and MATH-10503 ("Upper bound
for the cap set problem") demand and do not have (`verifiers/pending/math-10xxx`,
tier `tier1_formal`). This spec defines a finite, exact checker for claimed
cap sets in F_3^n: given a list of points, it either verifies the set is a
cap set or exhibits a violating triple. It does **not** verify optimality
claims (a(n) = k) — that needs a separate obstruction certificate and is out
of scope.

## Definitions

- A **point** in F_3^n is a list of n coordinates, each in {0, 1, 2}.
- Three distinct points a, b, c are **collinear** (form a line / a 3-term
  arithmetic progression) iff a + b + c = 0 coordinatewise mod 3.
  Equivalently, c = -(a + b) mod 3.
- A **cap set** is a set of points containing no three distinct collinear
  points.

## Input format

JSON object with exactly these fields:

```json
{
  "n": 9,
  "points": [[0, 0, 0, 0, 1, 0, 0, 0, 1], "..."]
}
```

- `n`: positive integer, the dimension.
- `points`: a list of points; each point is a list of exactly `n` integers.
- Points may be given in any order. Duplicates are rejected (a set has no
  duplicates) — see verdicts below.

A CSV variant is also accepted by the reference implementation: one point per
line, coordinates comma-separated, an optional header row whose first field
is not an integer. The reference implementation detects the header by
attempting to parse the first row as integers.

## Verification algorithm (normative)

1. **Shape check.** Every point must have length `n` and every coordinate
   must be in {0, 1, 2}. Any violation is a `FORMAT_ERROR`.
2. **Distinctness check.** All points must be distinct. Any duplicate is a
   `FORMAT_ERROR` (with the duplicated point reported).
3. **Cap check (pair completion).** For every unordered pair of distinct
   points (a, b), compute c = -(a + b) mod 3 coordinatewise. If c is in the
   set and c is distinct from both a and b, the set is NOT a cap set: report
   the violating triple (a, b, c) as `witness`.
   - Complexity O(m^2 * n) for m points (hash-set lookup per pair). For the
     largest sets in scope (m ~ 10^4, n ~ 11) this is ~10^8 coordinate
     operations in the worst case; the reference implementation runs the
     m = 5744, n = 11 case in ~90 s of CPython. Implementations may use the
     equivalent triple enumeration instead, but pair completion is the
     reference method and the verdicts must agree.
4. If no violating pair is found, the set **is verified as a cap set**.

The pair-completion test is complete: three distinct points a, b, c are
collinear iff a + b + c = 0, iff c = -(a + b). Every collinear triple is
found when its first two points are paired, and every reported witness is a
genuine collinear triple (sound and complete).

## Output format

JSON object, exactly one of:

```json
{"verdict": "VALID_CAP_SET", "n": 9, "size": 1104, "distinct": 1104,
 "checked_pairs": 608856}
```

```json
{"verdict": "NOT_A_CAP_SET", "n": 9, "size": 1104,
 "witness": {"a": [...], "b": [...], "c": [...]}}
```

```json
{"verdict": "FORMAT_ERROR", "error": "point 17 has length 8, expected 9"}
```

- `VALID_CAP_SET`: the set is a cap set. `size` is the number of points;
  `distinct` equals `size` (no duplicates); `checked_pairs` is m*(m-1)/2.
- `NOT_A_CAP_SET`: `witness` is a triple of distinct points in the set
  summing to 0 mod 3. Any consumer can re-check the witness in O(n).
- `FORMAT_ERROR`: the input is malformed; `error` is a human-readable
  message. No cap claim is made.

## Exit codes (reference implementation)

- `0`: `VALID_CAP_SET`.
- `1`: `NOT_A_CAP_SET`.
- `2`: `FORMAT_ERROR` or CLI usage error.

## What this verifier does NOT do

- It does not check optimality: a `VALID_CAP_SET` of size 1104 in F_3^9
  proves a(9) >= 1104 and nothing about a(9) <= 1104.
- It does not check provenance: the points could be copied from anywhere;
  it checks the mathematics, not the authorship.
- It is not a proof of the Ellenberg–Gijswijt upper bound or any asymptotic
  claim. MATH-10503 as currently stated ("Upper bound for the cap set
  problem") cannot be verified by this checker; it needs the restatement in
  the accompanying draft patch before any verifier applies to it.

## Reference implementation

`verify.py` (Python 3, standard library only, no dependencies).
Usage:

```
python3 verify.py points.json [--csv] [--out verdict.json]
```

`--csv` reads the CSV variant. Without `--out`, the verdict JSON is printed
to stdout. Exit codes as above.

## Test vectors (all checked by the reference implementation)

- `{0,1}^3` (8 points, n = 3): `VALID_CAP_SET`.
- The 9-point set `[0,1,3,4,9,10,14,17,23]` as base-3 integers in F_3^3:
  `VALID_CAP_SET` (a(3) = 9 construction).
- A whole line in F_3^3, e.g. `{(0,0,0), (1,0,0), (2,0,0)}`:
  `NOT_A_CAP_SET` with that triple as witness.
- FunSearch 512-point set in F_3^8: `VALID_CAP_SET` (independent re-check;
  bundled as `example_funsearch_512.json`).
- Holden 1104-point set in F_3^9 and 5744-point set in F_3^11:
  `VALID_CAP_SET` (independently verified in Cycle 1 Track 1; the 1104-set
  is bundled as `example_holden_1104.csv`).
