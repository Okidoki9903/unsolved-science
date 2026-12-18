# Specification audit of ARXC-30150: Assumption 1 does not bound [PV]

## Source

S. Vakili, *Open Problem: Order Optimal Regret Bounds for Kernel-Based Reinforcement Learning*, COLT 2024,
arXiv:2406.15250 (read in full). Assumption 1: for every step h and every next state s', P_h(s'|·) ∈ H_k and
‖P_h(s'|·)‖ ≤ u. Section 4 asks, "under Assumption 1", (a) whether a no-regret algorithm can be designed and
(b) for the optimal growth rate of the regret.

## The loophole

The function that has to be learned is [P_h V] = Σ_{s'} V(s') P_h(s'|·). Assumption 1 bounds each summand
separately and puts no normalization on the state space, so it does not bound ‖[P_h V]‖. Splitting a next state
into N copies divides every ‖P_h(s'|·)‖ by N and changes nothing for the learner. Hence the constant u carries
no information and the class "all MDPs satisfying Assumption 1 with constant u" has linear minimax regret,
already for a continuous kernel on a compact action space.

## Lean results (`LinearRegret.lean`)

* Kernel k(a,b) = 1 + min(a,b) on [0,1]: continuous (`k_cont`), with an explicit feature map in L²(ℝ)
  (`exists_feature`). It is the kernel of a first-order Sobolev space.
* One initial state, horizon 2, actions [0,1], known rewards (0 at the first step; 1 in good and 0 in bad
  second states). From the initial state, action a leads to (i, good) with probability f_j(a)/N and to (i, bad)
  with probability (1 − f_j(a))/N, where f_0, …, f_{2T−1} are disjoint tents of height one
  (`P_sum`, `value`, `value_max`).
* `assumption_one`: for every u > 0 and all large N, all these laws satisfy Assumption 1 with constant u.
* `linear_regret`, `linear_regret_randomized`: for every u > 0 and T ≥ 1, every algorithm (randomized ones
  included) has expected regret at least T/2 on one of the 2T instances.

The state space is finite and depends on T and u; the kernel, the actions, the horizon and u are fixed.

## Proposed fix

Require transition densities with respect to a fixed reference measure μ with finite mass (as in the concrete
models of the literature, S = [0,1]^d with Lebesgue measure), or directly sup over V : S → [0,1] of
‖[P_h V]‖_{H_k} ≤ u'. State also that Z is compact and k continuous, which the source only suggests through
Mercer's theorem. With this fix question (a) has a positive answer for every continuous kernel: see the
companion reduction `unbowedgod-no-regret-all-kernels-lean4`. Question (b) should be listed separately, per
kernel class. For Sobolev kernels it is partially settled by Hu and Simchi-Levi (arXiv:2610.34045).

## Check

    python tools/lean_check.py submissions/solutions/ARXC-30150/artifacts/unbowedgod-assumption-one-linear-regret-lean4/LinearRegret.lean
