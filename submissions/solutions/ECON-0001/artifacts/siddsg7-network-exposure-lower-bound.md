# ECON-0001 · Rare exposure can make accurate network inference impossible even with an oracle graph

The flagship problem asks for confidence intervals for causal effects on partially observed networks. This audit isolates a necessary condition for one candidate estimand, the population effect of treating everyone versus treating no one. Missing edges are unnecessary for the obstruction. Under individual randomization, the two candidate outcome models are usually indistinguishable even when the full graph and assignment probabilities are supplied. This is a finite-sample constraint on every estimator and interval, including the full-network oracle. [Aronow and Samii](https://arxiv.org/abs/1305.6156) · [Ugander et al.](https://arxiv.org/abs/1305.6979)

## Exact construction

Partition the network into B known disjoint cliques of size k. Treat each individual independently with probability 1/2. The outcome of a person in world 0 is zero for all assignments. In world 1 it is one exactly when the person and every neighbor in the clique are treated. Outcomes are bounded and only depend on the closed one-hop neighborhood. The global all-treated versus all-control contrast is 0 in world 0 and 1 in world 1.

Let q = (1 − 2⁻ᵏ)ᴮ be the probability that no clique is fully treated. Use the same treatment draw in the two worlds. When no clique is fully treated, all observations are identical. When one is fully treated, its outcomes reveal which world generated them. Thus the overlap of the two joint observed-data distributions is exactly q.

- For a point estimator, the two absolute errors sum to at least 1 whenever the data agree, including when the estimator uses shared randomization. The maximum mean absolute error over the two worlds is at least q/2. This is attained on the two-model subproblem by reporting 1/2 when the outcomes are ambiguous and the true effect otherwise.
- For an interval with coverage at least 95% in each world, let E be the common-data event. On E, missing either 0 or 1 has probability at most 0.05 for the respective world. By the union bound, the interval must contain both 0 and 1 with probability at least max(0, q − 0.10), measured unconditionally in either world. The interval must then have width at least 1, the entire separation between the two effects.
- If the experiment randomizes whole cliques instead, q becomes 2⁻ᴮ on the same two-model subproblem. This demonstrates a change in identifying exposure under a different design.

## Exact calculations

| Individuals assigned separately | Clique size | No fully treated clique | Minimum probability of width ≥ 1 for 95% coverage in both worlds |
| ---: | ---: | ---: | ---: |
| 400 | 4 | 0.1574% | 0% |
| 800 | 8 | 67.6116% | 57.6116% |
| 1,200 | 12 | 97.5879% | 87.5879% |
| 2,000 | 20 | 99.9905% | 89.9905% |

Taking B = 2ᵐ and k = 2m gives a maximum degree on the order of log(n). Yet the probability of ever observing a fully treated clique is at most B 2⁻ᵏ = 2⁻ᵐ. The minimum possible maximum mean absolute error therefore approaches 1/2, and the minimum probability of a width-one interval approaches 90%.

The script enumerates the full observed-data distributions in small instances and verifies the formula. It evaluates the larger examples using exact rational probabilities. These are constructed models, so the result bounds the behavior of estimators over an unrestricted class that includes them. It does not estimate a treatment effect in a field experiment.

## Proposed benchmark adjustment

For each estimand and assignment design, report the distribution of realized independent clusters with each identifying exposure, including the rate of zero such clusters. Put oracle-efficiency and interval-width targets on regimes with enough exposure or impose justified structure on the outcome model, such as a bound on interaction order. Report the uninformative regime separately as an exercise in honest uncertainty. A full-network oracle cannot repair an assignment design that almost never produces the exposure relevant to the estimand.

## Reproduce

```bash
python3 siddsg7-network-exposure-lower-bound.py > network-replayed.json
diff -u siddsg7-network-exposure-lower-bound-results.json network-replayed.json
```
