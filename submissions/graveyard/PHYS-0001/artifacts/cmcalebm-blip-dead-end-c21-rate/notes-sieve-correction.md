# X-distance sieve bug — correction note (2026-12-01)

## The bug

`sector_distances` in `filter-mersenne.py` (shared by `filter-c11.py`,
`filter-c21.py`, `filter-even.py` via import) computed the X-distance by
sieving over `hz_cols` + `hx_rows`. `hz_cols` described the matrix
`[R(b) | L(a)]` — NOT `H_Z = [R(b)^T | L(a)^T]`. So the X-sieve tested
ker of the wrong matrix: a hybrid (ker of `H_Z(a*, b*)` mod rowspace of
`H_X(a, b)`), not ker(`H_Z`) mod rowspace(`H_X`).

`hz_rows` (the true `H_Z`, used for ranks and for the Z-sieve) was
correct all along; `hx_rows`/`hx_cols` were mutually consistent.

## How it was caught

For the k = 0 faithful families C29/C37 the (buggy) sieve reported
asymmetric distances ((4,None): 634, (2,None): 64 on C29) — impossible
for a k = 0 code, which has NO logical operators on either sector.

## Confirmation (script `check-sieve.py`, results `check-sieve-results.txt`)

- `hz_rows` vs `hz_cols` matrices differ on ALL rows: 275/275 (C11),
  580/580 (C29). `hx_rows` vs `hx_cols`: 0 differences.
- d_X old-vs-corrected on random pairs: C11 17/20 agree (3 disagree),
  C29 12/20 agree (8 disagree). Disagreements go BOTH ways: the old
  sieve both invented X-logicals (old 4, corrected None) and missed real
  ones (old None, corrected 4).

## The fix

`hz_cols` in `filter-mersenne.py`, `filter-c21.py`, `filter-even.py`
now computes the columns by transposing `hz_rows` (rows authoritative).
Re-running `check-sieve.py` after the fix (`check-sieve-fixed-results.txt`):
0 differing rows on both groups, d_X agree 20/20 on both.

`filter-psl27.py`'s own distance code (`low_weight_logicals`) was NOT
affected — it transposes rows to get columns. The PSL(2,11) child agent
was warned about the bug before doing any distance sieving.

## What was NOT affected

All max-k / closure verdicts. They come from ranks, nullities, and the
kernel formula — never from the sieve. Every family's closed/open status
stands exactly as reported. Only the (d_X, d_Z) distance distributions
change, and only in their d_X component (d_Z values were always correct).

## Corrected distance distributions

### C11 ⋊₃ C5 (re-run `filter-c11.py`, fixed sieve, all 990 max-k pairs)
- OLD (buggy): (2,2): 165, d ≥ 5 both sectors: 825.
- CORRECTED: (2,2): 165, (4,None): 165, (None,None): 660.
- The old sieve missed 165 real weight-4 X-logicals (d_X = 4, d_Z ≥ 5).
  (2,2) count unchanged; d_Z unchanged.

### C21 ⋊₄ C3 (re-run `filter-c21.py`, fixed sieve)
- OLD (buggy), 2,000 sampled max-k pairs: (2,2): 508, (4,4): 215,
  d ≥ 5 both: 1,277.
- CORRECTED (`filter-c21-resieve-results.txt`), same 2,000 sampled
  max-k pairs: (2,2): 508, (None,4): 215, (4,None): 290, (None,None): 987.
- Two errors in the old numbers: the old sieve INVENTED weight-4
  X-logicals on 215 pairs (true d_X ≥ 5, d_Z = 4 — old read (4,4)),
  and MISSED 290 real weight-4 X-logicals (true (4,None) — old read
  d ≥ 5 both). (2,2) count unchanged.

### Mersenne families (re-run `filter-mersenne.py`, fixed sieve)
- OLD (buggy): C7 k=6: all 21 (2,2); C7 k=4: 252 d=2, 252 d=4 (504
  pairs); C73 sample 600: 379 d≥5 both, 102 d=4, 119 d=2; C31 sample
  1,800: ALL (2,2).
- CORRECTED (`filter-mersenne-resieve-results.txt`), same samples:
  C7 k=6: all 21 (2,2); C7 k=4: (2,2): 252, (4,4): 252; C73 sample
  600: (None,None): 379, (4,4): 102, (2,2): 119; C73 random 30:
  19/6/5; C31 sample 1,800: ALL (2,2); C31 random 30: all (2,2).
- **IDENTICAL to the old numbers.** The bug was real (verified at
  the matrix level and on C11/C21/C29 pairs), but for these three
  families it did not change any sampled distribution — the old
  mersenne distance findings stand as written, now re-verified with
  the fixed sieve. (The C11/C21 re-runs used the same fixed code and
  DID change, so the fix was live in this re-run.)

### Even-order families (re-run `filter-even.py`, fixed sieve)
- OLD (buggy): C29 k=0 pairs, 2,000 sampled: (None,None): 1,302,
  (4,None): 634, (2,None): 64 — the (4,None)/(2,None) entries were
  invented X-logicals; a k=0 code has no logicals at all.
- CORRECTED (`filter-even-results.txt`, full re-run with the fixed
  sieve; `spotcheck-k0.py` independently confirms 50 sampled k=0
  pairs per family all return (None,None) with k_full = 0):
  - k = 0 families (faithful C13/C29/C37/C41, dihedral D10/D14/D22,
    double covers C5/C7): sieve vacuous by proof — no logical
    operators exist at all.
  - D6 (repro): max k = 2, all 45 max-k pairs (2,2).
  - Double cover C3 (repro): max k = 4, all 171 max-k pairs (2,2)
    (old run said only "all d ≤ 4").
  - Faithful C5: max k = 2, 2,000 sampled: (4,4): 956, (2,2): 905,
    (None,None): 139.
  - Faithful C17: max k = 4, 2,000 sampled: (None,None): 991,
    (4,4): 514, (2,2): 495.
  - NEW: faithful C41 — 9,840 generating trinomials, all ν = 0,
    max k = 0 (rate 0.00%, bar k ≥ 50). The faithful C_p⋊C4
    probe beyond p = 5, 13 is now complete at p = 17, 29, 37, 41:
    max k = 4, 0, 0, 0.
