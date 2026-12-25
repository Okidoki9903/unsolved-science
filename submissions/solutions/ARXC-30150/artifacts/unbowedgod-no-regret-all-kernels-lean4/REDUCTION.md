# Question (a) of ARXC-30150 is a theorem; the entry reduces to question (b)

## Target

S. Vakili, arXiv:2406.15250, Section 4: "Under Assumption 1, (a) Can a no-regret learning algorithm be
designed? (b) What is the minimum regret growth rate with T (and also H)? And, can a learning algorithm be
designed to achieve order-optimal (or near-optimal) regret performance […]?"

## Result (`NoRegret.lean`)

Setting: S and A compact metric spaces, k continuous on S × A (given by a feature map Φ into a real inner
product space, k(z,z') = ⟨Φz, Φz'⟩), transition densities P_h(s'|z) with respect to a reference measure μ on S
of finite mass, P_h(s'|·) ∈ H_k with norm at most u for all s', rewards in [0,1], known and continuous,
horizon H. The environment picks the initial state of each episode arbitrarily, depending on the learner's
past choices and coins.

* `no_regret_uniform`. For every ε > 0 one learner, independent of the number of episodes, has expected
  regret at most C + εT for all T, all transition laws in the class and all initial-state choices.
* `no_regret`. Hence regret at most εT for all large T, uniformly over the class: the answer to (a) is yes.
* `isLUB_values`. The benchmark, defined by the Bellman optimality equation, is the supremum of the policy
  values, so this is the regret of the source.

## Proof

By Assumption 1, |[P_h V](z) − [P_h V](z')| ≤ H·u·μ(S)·‖Φz − Φz'‖ for 0 ≤ V ≤ H, so all optimal state-action
values share one modulus of continuity. Policies that are constant on the cells of a fine partition of S, with
actions from a finite net, form a finite family that contains a near-optimal policy for every transition law
(`exists_net`). Exponential weights over the family, fed with one coin per episode whose bias is the normalized
return, competes with the best member from every sequence of initial states (`exp3_regret`).

## What remains

Question (b), the order-optimal rate, is not addressed; the learner is not efficient and its implicit rate is
far from optimal. For Sobolev kernels (b) is partially settled by Hu and Simchi-Levi (arXiv:2610.34045).

## Prior art

Sublinear regret was known for Matérn kernels (Maran et al., arXiv:2410.24071, as reported by Hu
and Simchi-Levi) and is optimal up to logarithms for Sobolev kernels (arXiv:2610.34045). The covering and
exponential-weights arguments are standard. What is added is the statement for every continuous kernel, with no
eigenvalue-decay or information-gain condition, and a complete formal proof. Finite reference measure is
needed in some form: see the companion audit `unbowedgod-assumption-one-linear-regret-lean4`.

## Why this is not filed as a solution

The title question of the entry is (b), which stays open in general.

## Check

    python tools/lean_check.py submissions/solutions/ARXC-30150/artifacts/unbowedgod-no-regret-all-kernels-lean4/NoRegret.lean
