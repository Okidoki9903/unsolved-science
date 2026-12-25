# Even-order groups — PHYS-0001 M3 Path 2

Exact computation from `even-order-astra-answer.md`. **Verdict: every
even-order family probed is CLOSED on rate** (the 1x1 scalar route
fails k/n >= 0.15 on all of them).

Deliverables (all in `~/workspace/phys-0001-m3-path2/`):
- `filter-even.py` (reconstructed filter; stdlib only, seed 20261130)
- `filter-even-results.txt` (exact stdout, full re-run with the fixed sieve)
- `check-sieve.py` / `spotcheck-k0.py` (sieve-bug verification)
- `notes-sieve-correction.md` (the `hz_cols` bug and every corrected number)
- `notes-even.md` (this file)

## Headline

| Family | \|G\| | n | Generating | Max ν | Max k | Rate | 15% bar |
|---|---|---|---|---|---|---|---|
| D6 (repro) | 6 | 12 | 9 | 2 | 2 | 16.67% | k≥2 ✓* |
| Double cover C3 (repro) | 12 | 24 | 36 | 4 | 4 | 16.67% | k≥4 ✓* |
| Faithful C5⋊C4 (repro) | 20 | 40 | 120 | 4 | 2 | 5.00% | No |
| Faithful C13⋊C4 (repro) | 52 | 104 | 936 | 0 | 0 | 0.00% | No |
| Dihedral D10 | 10 | 20 | — | 0 | 0 | 0.00% | No |
| Dihedral D14 | 14 | 28 | — | 0 | 0 | 0.00% | No |
| Dihedral D22 | 22 | 44 | — | 0 | 0 | 0.00% | No |
| Double cover C5⋊C4 | 20 | 40 | — | 0 | 0 | 0.00% | No |
| Double cover C7⋊C4 | 28 | 56 | — | 0 | 0 | 0.00% | No |
| Faithful C17⋊C4 | 68 | 136 | 1,632 | 8 | 4 | 2.94% | No |
| Faithful C29⋊C4 | 116 | 232 | 4,872 | 0 | 0 | 0.00% | No |
| Faithful C37⋊C4 | 148 | 296 | 7,992 | 0 | 0 | 0.00% | No |
| Faithful C41⋊C4 | 164 | 328 | 9,840 | 0 | 0 | 0.00% | No |

\* D6 and double-cover C3 "reach" the 15% bar only because the bar is
trivially small at n = 12/24 (k ≥ 2 / k ≥ 4). Their k = 2/4 is nowhere
near the M3 absolute bar of k ≥ 51, and both have d = 2. Not a lead.

## Details

- Astra's proof logic verified by hand before computing: dihedral +
  double-cover exclusion PROVEN for all odd primes p > 3; faithful
  C_p⋊C4 open beyond p = 5, 13.
- Reproduction checks all passed exactly against Astra's table (D6,
  double cover C3, faithful C5/C13: generating counts, nullity
  histograms, max k).
- Generation shortcut (≥1 odd s-exponent and uv≠vu) vs BFS: 0 false
  pos/neg on ALL pairs in every family.
- Kernel-formula validation vs direct full rank: 0 mismatches,
  0 asymmetric on 200 random pairs per family.
- Proof checks passed computationally: dihedral D10/D14/D22 and double
  covers C5/C7 — all generating trinomials have ν = 0 (units), max k = 0.
- **Faithful C_p⋊C4 beyond p = 5, 13 — now fully probed at p = 17, 29,
  37, 41: max k = 4, 0, 0, 0.** C17: all 1,632 generating trinomials
  have ν = 8, but kernel alignment caps k at 4 (same bottleneck as
  PSL(2,7)). C29/C37/C41: every generating trinomial is a unit (ν = 0),
  so k = 0 with no pair search needed beyond the signature check.
- Distance (fixed sieve, weights 1–4): D6 all 45 max-k pairs (2,2);
  double cover C3 all 171 (2,2); faithful C5, 2,000 sampled:
  (4,4): 956, (2,2): 905, (None,None): 139; faithful C17, 2,000
  sampled: (None,None): 991, (4,4): 514, (2,2): 495. All k = 0
  families: no logical operators exist, sieve vacuous by proof
  (spot-checked: 50 sampled pairs per C29/C37/C41 family all return
  (None,None) with k_full = 0 — `spotcheck-k0.py`).
- The original run's C29 sieve numbers were WRONG (buggy `hz_cols`:
  (None,None): 1,302, (4,None): 634, (2,None): 64 — the (4,None) and
  (2,None) entries were invented X-logicals). Corrected in the re-run;
  see `notes-sieve-correction.md`.

## What this closes

The even-order route is exhausted at this level: dihedral and
double-cover families are k = 0 by proof; faithful C_p⋊C4 gives
k ≤ 4 for every p probed (5, 13, 17, 29, 37, 41), with three of the
four new primes giving k = 0 outright. No even-order family comes
within an order of magnitude of k ≥ 51.
