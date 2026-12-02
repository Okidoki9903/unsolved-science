# Necessary disposal and a sharp total-variation bound for connected proportional envy-free cake cutting

Suppose the discarded set has value zero to every agent on every input. Order the n allocated intervals by position and use the right endpoints of the first n−1 intervals as the cuts of a full partition. Give each enlarged interval to its original owner. Each enlarged interval contains its original allocation and only adds parts of the discarded set, so all agents' values for all allocated pieces are preserved. This uses no additional valuation queries and would produce a finite protocol for full connected envy-free allocation, contrary to Stromquist's theorem.

Define total-variation distance by dTV(V_i, μ) = sup_S |V_i(S) − μ(S)| over measurable sets S. From V_i(X_i) ≥ 1/n, it follows that μ(X_i) ≥ 1/n − δ. Summing over the disjoint allocated intervals gives μ(remainder) ≤ nδ. The probability normalization also bounds μ(remainder) by 1. Only proportionality is used in this estimate.

For an exact four-agent example, take μ to be length on [0,1]. Partition the cake into four consecutive pairs X_i, W_i of lengths 9/40 and 1/40, respectively. The seven cuts are 9/40, 1/4, 19/40, 1/2, 29/40, 3/4 and 39/40. Agent i has density 10/9 on X_i, 1 on the other three allocated intervals, and 3/4 on every gap. Assign X_i to agent i and discard the four gaps. Each agent values its own interval at 1/4, each other interval at 9/40, and the discarded set at 3/40. These values sum to 1 for each agent. The excess mass on X_i is 1/40, balanced by a deficit of 1/160 on each gap, so dTV(V_i, μ) = 1/40. The discarded μ-mass is 1/10 = 4δ, attaining the bound with strictly positive densities and an envy-free allocation.

## Acceptance rule

Restore the target for n ≥ 4 agents with normalized, nonnegative, additive, nonatomic valuations on [0,1] accessed through interval evaluation and cut queries. Require each agent to receive one interval, with the intervals pairwise disjoint up to endpoints. Allow an unallocated remainder. For every agent i, require V_i(X_i) ≥ 1/n and V_i(X_i) ≥ V_i(X_j) for every agent j. Ask whether a protocol terminates after finitely many queries on every input for each fixed n. Ask separately for bounds on the worst-case number of queries as a function of n. Reject a proposed protocol if it always leaves a remainder that every agent values at zero. When a profile comes with a common reference measure μ and a total-variation bound δ, require every proportional output to satisfy μ(remainder) ≤ min(1, nδ).

Run `python3 check.py` to reproduce the numerical example.

[1 2 Segal-Halevi, Erel; Hassidim, Avinatan; Aumann, Yonatan (2016-11-19). "Waste Makes Haste". ACM Transactions on ](https://arxiv.org/abs/1511.02599) · [↑ Stromquist, Walter (2008). "Envy-free cake divisions cannot be found by finite protocols" (PDF) . Electronic Jour](https://doi.org/10.37236/735)
