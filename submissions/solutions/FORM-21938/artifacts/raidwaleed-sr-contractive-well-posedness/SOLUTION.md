# FORM-21938: Lean 4 formalization of the published answer (WHOLE answer)

**Scope: WHOLE.** Both parts (a) and (b) of Theorem 2.1 of the paper are formalized and proved, in the
paper's generality (T : X → CL(X), values closed but possibly unbounded). Part (a), which the paper leaves "to
the reader", is proved here as well. This is a formalization of a published result; no novelty claimed.

## The problem and the answer

Popescu (Bull. Sci. Math. 137 (2013)) proved that for an (s, r)-contractive multi-valued operator with s ≥ 1 and
a strict fixed point, Fix = SFix = {z}, and the fixed point problem is well-posed if s > 1; he asked whether it
is well-posed also for s = 1. F. Khojasteh, arXiv:2209.03404, Theorem 2.1, answers yes (statement verbatim in
`STATEMENT.md`). All credit for the result and for the estimate used to prove (b) belongs to Khojasteh.

## What `Form21938.lean` proves

(`import Mathlib` only; no `sorry`; `#print axioms` on the three main theorems gave `propext`,
`Classical.choice`, `Quot.sound`. 6 lemmas/theorems and 1 `example`.)

- Definitions: `MT` (= M_T), `IsContractiveOne T r` (= (1, r)-contractive, with `r < 1`), `Fix`, `SFix`,
  `WellPosed T z Y`. Distances are in `ℝ≥0∞`: `D = Metric.infEDist`, `H = Metric.hausdorffEDist`.
- `fix_eq_sfix`: part (a): if `z ∈ SFix T` then `Fix T = SFix T` and `SFix T = {z}` (helper `fix_subsingleton`).
- `well_posed`: part (b): for every `Y`, `WellPosed T z Y` (helpers `eq_zero_of_le_mul`, `real_bound`).
- `khojasteh_theorem_2_1`: the packaged Theorem 2.1 (with `[CompleteSpace X]` and closed values as hypotheses):
  `∃ z, Fix T = SFix T ∧ SFix T = {z} ∧ ∀ Y, WellPosed T z Y`.
- One `example` checks the hypotheses can hold: on `ℝ`, the constant operator `T x = {0}` has closed values,
  is `(1, 1/2)`-contractive, has strict fixed point `0`, and the theorem applies.

## Reading choices

- `H` and `D` are valued in `ℝ≥0∞` because `T x` is only assumed closed, not bounded; for bounded sets this
  agrees with the real definitions. `H(x_n, Tx_n)` is read as `H({x_n}, T x_n)`.
- "{x_n} ∈ Y" is read as: the sequence lies in `Y`; the proof does not use `Y`, so it is stated for all `Y`.
- `s = 1`: the contractive condition is `D(y, Tx) ≤ d(y, x) → H(Tx, Ty) ≤ r M_T(x, y)` with `r ∈ [0, 1)`.
- Values `T x` are not required to be nonempty (the paper's CL(X) = closed subsets); the proofs do not need it.
- Completeness of `X` is assumed in `khojasteh_theorem_2_1` as in the paper but is not used by the proof.
- The proof of (b) follows the paper's estimate (H(Tz, Tx_n) ≤ r (D-terms ≤ H(x_n,Tx_n) + H(z,Tx_n))),
  carried out with explicit finiteness bookkeeping in `ℝ≥0∞` and then in `ℝ`.

## Limits

Only Theorem 2.1 is formalized (the paper has nothing else). Compiled with Lean 4.33.1 / Mathlib (not 4.36);
the file uses the current `Metric.infEDist` / `Metric.hausdorffEDist` names (the older `EMetric.infEdist` forms are
deprecated here).
