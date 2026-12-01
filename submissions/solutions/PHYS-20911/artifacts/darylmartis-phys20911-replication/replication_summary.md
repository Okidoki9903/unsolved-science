# PHYS-20911 replication — summary

## Target
Merged solution `PHYS-20911/concretizzare-exact-counterexamples-and-sufficient-fix`
(PR #3095, author Concretizzare, merged 2026-12-01): exact counterexamples and
sufficient fixed-delay stability criteria for the three questions in Sections 2,
3.2 and 3.3 of Shaikhet (2025), plus an appendix counterexample to Mackey–Nechaeva
(1994), inequality (3.27). No machine verifier is registered for PHYS-20911;
the submission was maintainer-reviewed with the repo's lean-verify passing on
PR #3095.

## Leg 1 — verbatim re-run
- The author's `PHYS-20911-check-exact.py` (from the submitted review-materials
  zip) runs as-is: `PASS: rational checks for the three sections and the 1994
  counterexample`.
- The Lean file attached to the submission is byte-identical to the Section 3.3
  Rademacher file inside the review-materials zip (`diff` clean).
- The repo's own lean-verify passed on PR #3095 (run 46552925840, 2m3s), as did
  chem-bio-verify and validate-and-verify.

## Leg 2 — independent verification (own code, from the proof note)
`verify_phys20911.py` re-derives every rational identity from the statements in
`PHYS-20911-proof-note.md` (not from the author's check script) and adds numerical
cross-checks. **56/56 checks pass; zero discrepancies.**

- §3.3 Rademacher (a=2, σ=3/2): factors 7/2 and 1/2, product 7/4 > 1; SLLN log-mean
  (1/2)log(7/4) = 0.27981. Monte Carlo (300 paths × 4000 steps): mean rate 0.27985,
  300/300 paths exceed radius 1. Gaussian (a=10, σ=5): E log|10+5Z| ≈ 2.13 > 1/3
  (bound log 5 − √(2/π) = 0.8116); E log⁻|Z+2| ≈ 0.124 ≤ √(2/π) = 0.7979;
  continuous exponent −7/2 exact.
- §2 renewal (A=−1, B=3/4, h=1): supersolution (3/4)e^{1/8} < 6/7 < 7/8; Laplace
  denominator 11/16, so r̂(1/4) > 16/11; mass bounds 128/121 and 124/121 exact.
  Numerical DDE integration (RK4, dt=1e-3, T=200, dt-refinement converged):
  ∫r² = 1.2157 > 128/121 = 1.0579; r̂(1/4) = 1.5020 > 16/11 = 1.4545;
  ∫e^{−t/64}r² = 1.1597 > 124/121 = 1.0248; r(t) ≤ e^{−t/8} with zero violation.
- §3.2 criterion (S): at the nonzero-delay example (a=1, q=3, h=1/3, b=2⁻⁵²,
  p=1/4) the exponent is exactly −1/96, exp(−1/96) = 0.98964 < 96/97,
  48(|b|Δ)^p = 0.00445 < 3/512, LHS = 0.99409 < 1. High-noise corollary grid
  (a, h, b at the boundary): worst LHS 0.978 < 1. No-delay specialization:
  (S) holds for some p ∈ (0, 1/2] iff a < q/2 (checked at q=3). Reflection bound
  4e^{1/2}Φ(1)−1 = 4.5486 < 6; Monte Carlo E[e^M] ≈ 4.036. Deterministic
  characteristic root in (1, 1+b) confirmed by sign change.
- Appendix (a=0, b=2/5, σ=1, h=65): χ < 255/256 chain verified exactly
  (√(5π)/4 < 127/128 via π < 22/7; (8/3)^8 = 2557 > 2048; 127/128 + 8/2048 =
  255/256). Dufresne identity by Monte Carlo (A_∞ = 2/E): E[A^{1/2}] ≈ 2.498
  vs √(2π) = 2.5066; E[(bA)^{−1/2}] ≈ 0.9916 < 255/256 = 0.9961. The published
  inequality a+|b| = 2/5 < 1/2 holds at the counterexample, as claimed.
- §2 sufficient criterion M²μ_ρ < 2η: correctly fails at the counterexample
  (1 < 1/4 false) and holds for fading power ρ(t) = 1/(1+t) (μ_ρ = 0).

## Lean leg (local re-run)
The repo's lean-verify passed on the merged PR (see above). A local re-run of all
seven Lean files from the review-materials zip with the repo's `tools/lean_check.py`
(Lean 4.36.0, Mathlib v4.36.0) also passed, 7/7: clean compile, no sorry/admit/axiom,
axiom audit only propext / Classical.choice / Quot.sound — KernelMultiplier (59
declarations), Renewal (88), SourceSDDE (637), StochasticEnergy (90),
IntegratingFactor (290), ItoUniqueness (113), Rademacher (40). Full log:
`lean_check.log`. This covers all six additional formalizations in the zip, which
the repo's CI did not check (only the attached Rademacher file was in the PR).

## Verdict
The merged solution replicates exactly: the verbatim checks pass, and an
independent implementation confirms every exact witness and bound with margin.
No discrepancies found. Filed as a replication of the merged solution.

## Files
- `verify_phys20911.py` — independent verification script (56 checks)
- `replication_results.json` — full check table with values
- `replication_summary.md` — this file
