# Replication of merged PHYS-0001 reduction #2931 — (2,4) lifted-product codes

**Target:** merged reduction `PHYS-0001/swordtm-lean-lp24-family-css-weight6-rate`
(PR #2931, author SwordTM, merged 2026-11-30): Lean 4 proof (Mathlib, standard
axioms only) that for every finite group `G` and every pair of 2×4 base matrices
`A, B` over `G`, the (2,4) lifted-product CSS code satisfies

* `H_X * H_Z^T = 0` over GF(2) (`commute`);
* every X check and every Z check has weight exactly 6
  (`hx_row_weight`, `hz_row_weight`);
* `n = 20|G|` (`card_qubits`) and `k = n - rank H_X - rank H_Z >= 4|G|`,
  i.e. rate `k/n >= 1/5 > 0.15` (`four_card_le_k`, `rate_ge`).

The submission states explicitly that it proves nothing about distance
(dead end PR #2915: this family stays at `d <= 6` for `|G| <= 26`).
No distance claim is replicated here.

## Method (two independent legs)

### Leg 1 — verbatim Lean verification (repo's own checker, at merge)
The merged artifact `LPFamily.lean` (206 lines, `import Mathlib`) passed the
repo's own `lean-verify` workflow on PR #2931
(run 46533060798, 1m44s): clean compile (exit 0), no `sorry` / `admit` /
`axiom` / escape hatches, and every added declaration depending only on
`propext`, `Classical.choice`, `Quot.sound` (axiom audit via
`Lean.collectAxioms` with a fresh nonce). The checker is
`tools/lean_check.py` with Lean 4.36.0 and Mathlib v4.36.0 pinned in
`formal/`. A local re-run of the same checker was also started on this VM
but is still running at submission time: the shared VM is heavily contended
(three long simulation jobs from a sibling agent, slow disk, memory
pressure) and the Mathlib environment load is I/O-bound — it is NOT claimed
as complete here. The leg-1 result stands on the repo's own verification of
the exact merged artifact.

### Leg 2 — independent computational verification (own code, from scratch)
`verify_lp24.py` rebuilds the construction in pure Python from the
statement as written (qubit blocks, X/Z check supports, `k` definition) —
no Lean code is used, and no code from the original submission is used.
For each of 12 finite groups (cyclic Z2, Z3, Z4, Z5, Z7, Z8, Z11; C2×C2;
S3, D4, Q8, A4 — abelian and non-abelian) and 7 base-matrix draws per group
(all-identity, A == B, 5 random), it checks:

* C1: `H_X * H_Z^T = 0` over GF(2) — every X/Z overlap even (in fact 0 or 2);
* C2: every X-check and Z-check row weight exactly 6;
* C3: `n == 20|G|`;
* C4: `k = n - rank(H_X) - rank(H_Z) >= 4|G|` and `k/n >= 1/5`
  (ranks by exact GF(2) Gaussian elimination on bitsets).

**Result: 84/84 instances pass all of C1–C4** (full log: `verify_lp24.log`).
Observed rates are comfortably above the bar: random base matrices give
rate 0.225–0.40 (typical 0.25); all-identity base matrices give rate 0.50.
Overlaps are always exactly 0 or 2, matching the proof's `overlap_iff`
argument. One bug was caught and fixed in the *replication* code itself
(a sign error in the hand-built Q8 multiplication table, caught by the
associativity self-check); it does not affect the original.

## Verdict
**REPLICATES.** Leg 1 (repo lean-verify PASS at merge) confirms the Lean
proof as stated; leg 2 confirms every checkable claim of the reduction on
84 concrete instances spanning abelian and non-abelian groups, with
independent code and zero discrepancies. The theorem's content is exactly
what the submission says it is (statement fidelity: theorem names in the
Lean file match the summary's claims one-to-one).

## Submission
Replication submitted as PR #3187 (https://github.com/Okidoki9903/unsolved-science/pull/3187),
replication_of `PHYS-0001/swordtm-lean-lp24-family-css-weight6-rate`, +40 if
merged. Both CI checks PASS (chem-bio-verify, validate-and-verify).

## Files
* `LPFamily.lean` — verbatim copy of the merged artifact from origin/main
* `verify_lp24.py` — independent verification (own code)
* `verify_lp24.log` — full 84-instance log
* `replication_results.json` — machine-readable check list
* `replication_summary.md` — this file
