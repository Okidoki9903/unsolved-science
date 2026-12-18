# Closed-loop stability without terminal constraint reduces to one open-loop check

## Target

Theorem 2 of arXiv:2409.18589v2 (event-triggered NMPC, nominal stability without terminal constraint) is stated
with a brief sketch and is false as printed (companion audit in this folder). This file proves the repaired
theorem completely, in continuous time.

## Setting

Normed state space, inputs for which f(x, u) and ℓ(x, u) are integrable along the trajectory, Carathéodory
solutions; state and input constraints; stage cost nonnegative and positive definite (ℓ ≥ c(ε) > 0 for ‖x‖ ≥ ε); V_f ≥ 0; f bounded on X × U. A nominal closed loop is a
sequence of plans; plan k is optimal from the true state at its activation time s(k) (exact delay
compensation) and is followed until s(k+1), with δ ≤ s(k+1) − s(k) < T. Delays and event triggers only determine the
times s(k), which are arbitrary.

## Result (`TerminalFreeStability.lean`)

`theorem2_repaired`. Let (y, w) be an admissible pair on [0, T] from x₀ with V_f(y(T)) < γ and stage cost J_y, and
let β ≥ max(1, J_y / (γ − V_f(y(T)))). Then every nominal closed loop of the scheme with terminal penalty βV_f and
without terminal constraint converges to the origin, and every plan satisfies V_f ≤ γ at its end.

`theorem2_repaired_printed` is the same with the printed conditions (3a)-(3c), for continuous local inputs, and
x(T) = 0 reachable. `LocalControl.localDecrease` shows that (3a)-(3c) imply the integrated decrease used.

## Proof

Values stay at most βγ, which forces V_f ≤ γ at the end of every plan. Then the tail of the plan followed by the
local control is admissible, so the value drops by at least the stage cost spent (`value_decrease`, `invariant`). The
values converge, so the cost per plan tends to 0. Since f is bounded and plans last at least δ, a state far
from the origin at any time of a plan costs a fixed amount (`run_lower`); hence x(t) → 0 (`tendsto_zero`).

## What the reduction says

Closed-loop stability for all delays and triggering thresholds reduces to a single open-loop question at the
initial state: is there an admissible pair of length T that ends where V_f < γ? Its cost gives an explicit β.

## What remains

Disturbances, model mismatch, uncompensated downlink delays (to which the paper relates the higher
closed-loop cost at −10 dB), packet loss beyond the activation-time model, and the energy questions of the outlook are not
treated. Existence of optimal plans is part of the hypothesis that a closed loop is given.

## Prior art

The result is the continuous-time, event-triggered form of a known argument: Limón, Alamo, Salas and Camacho (IEEE
TAC 2006) for discrete time, Varutti, Kern, Faulwasser and Findeisen (CDC 2009) for the event-triggered scheme with
terminal constraint. New here are the corrected hypothesis and the complete, machine-checked proof.

## Why this is not filed as a solution

The paper does not pose this as an open problem, and its outlook contains no precise one.

## Check

    python tools/lean_check.py submissions/solutions/ARXC-30167/artifacts/unbowedgod-terminal-free-stability-lean4/TerminalFreeStability.lean
