# Audit of ARXC-30167: Theorem 2 of the source is false as printed

## The entry

The paper (arXiv:2409.18589v2) is an experimental study. Despite its title, its outlook names no precise open
problem: energy consumption with RedCap devices, co-design, further experiments. Its mathematical content is
Section II: Theorem 1 (nominal stability with a terminal region, quoted from Varutti et al., CDC 2009) and
Theorem 2, which removes the terminal constraint and for which the paper gives "a brief sketch of the proof".

## Theorem 2

> Consider Algorithm 1 using OCP (2) such that stability is guaranteed by Theorem 1 for the terminal region
> X_f = {x ∈ X | V_f(x) ≤ γ} with γ > 0. Then, for any initial condition from which x = 0 can be reached in
> finite time, there exists β < ∞, such that the OCP without terminal constraint X_f = X and weighted terminal
> penalty V_{f,β}(x) = βV_f(x) guarantees asymptotic convergence.

## Counterexample (`Theorem2Counterexample.lean`), for every horizon T > 0

States (p, s), inputs |v|, |w| ≤ 1, dynamics ṗ = c(p,s)·v, ṡ = w with
c = min(1, max(0, 2 − |p|) + max(0, |s| − T)), no state constraints. Costs as in Section III-A of the source:
ℓ = ½xᵀQx + ½uᵀRu, V_f = ½xᵀPx with Q = R = I, and P = I solves the Riccati equation of the linearization ẋ = u.

* The dynamics are continuous and globally Lipschitz in the state (`lipschitz_f`), the inputs form a compact
  convex set (`convex_isCompact_U`), the stage cost is positive definite (`cost_posdef`).
* All terminal conditions hold with γ = ½, the closed unit disc, using u = −x (`terminalConditions`).
* From (T + 2, 0) the origin is reached in time 3T + 4: raise s to T + 1, drive p to 0, lower s (`reachable`).
* Within the horizon p cannot move at all (`stuck`), so for every β ≥ 0 resting is the only optimal motion
  (`rest_optimal`, `optimal_is_rest`).
* Hence for every β ≥ 0 and all delays and triggering thresholds, every closed loop rests at (T + 2, 0) forever
  (`closedLoop_rests`, `no_closedLoop_converges`), such closed loops exist (`exists_closedLoop`), and Theorem 2 as
  printed fails (`theorem2_false`).

The gap is the phrase "in finite time": no weight β helps if the origin cannot be approached within T. The
experiments of the paper do not contradict this; they remark that "the prediction horizon is long enough to
swing the pendulum up", which is the hypothesis that the theorem should contain.

## Theorem 1

As printed, conditions i)-v) and ℓ : X × U → ℝ₊ admit ℓ = 0, for which the conclusion fails
(`theorem1_false`). A positive definite stage cost has to be assumed; the costs used in the experiments satisfy this.

## Reading

Closed loops are nominal, as in the source: delay compensation is exact, so each plan is optimal from the true
state at its activation time; activation times are arbitrary with δ ≤ s(k+1) − s(k) < T. The hypothesis "stability is
guaranteed by Theorem 1" is read as conditions i)-iv), the conditions on the problem data and timing. If
condition v), feasibility of OCP (2) *with* terminal constraint at the same initial state, is read into
Theorem 2 as well, the counterexample does not apply. Then the companion reduction proves the conclusion when the
feasible pair ends with V_f < γ; the boundary case V_f = γ is not treated. I have not compared with the text of
[27, Theorem 3] (Limón et al. 2006), so nothing is claimed about that discrete-time theorem.

## Relation to other audits

The open pull request #1671 (phase-shift-lab) reports the truncated statement, the missing single problem and
the subfield. This audit concerns the mathematical statements of the source.

## Check

    python tools/lean_check.py submissions/solutions/ARXC-30167/artifacts/unbowedgod-theorem2-false-lean4/Theorem2Counterexample.lean
