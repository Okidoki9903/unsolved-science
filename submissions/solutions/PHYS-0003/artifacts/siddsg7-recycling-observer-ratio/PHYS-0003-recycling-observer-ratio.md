# Observer-count bounds in a finite recycling landscape

December 1, 2026 · PHYS-0003

In a finite causal-patch model with recycling, a Boltzmann observer rate below the local vacuum departure rate can coexist with Boltzmann-observer dominance. In an exact two-vacuum example, each visit produces **0.01 expected Boltzmann observers**, but the patch recycles an average of **2,000 visits** before making the one transition that produces an ordinary observer. The resulting ratio of expected counts is **20 to 1**. A Bellman inequality gives the exact worst-case ratio when transition probabilities and event rates vary within a declared set at each visit. This is a result for an absorbing worldline model. It leaves the ultraviolet completion and the choice of a cosmological measure open. [Causal-patch motivation](https://doi.org/10.1103/PhysRevD.74.103516) · [Initial-condition sensitivity](https://doi.org/10.1103/PhysRevD.87.103504) · [Scale-factor cutoff comparison](https://doi.org/10.1103/PhysRevD.82.063520)

## Recycling example

The worldline starts in vacuum A and always goes from A to B. On leaving B, it exits to a terminal with probability \(p\) and otherwise returns to A. An exit creates one ordinary observer. In either vacuum, the ratio of the Boltzmann-observer Poisson rate to the total departure rate is \(\beta=0.01\). One cycle visits both vacua, so the expected Boltzmann-to-ordinary count ratio is \(2\beta/p\). The rate condition compares with departure from a vacuum. Repeated departures accumulate rewards until terminal absorption.

| Terminal exit probability per cycle | Boltzmann observers per ordinary observer |
| ---: | ---: |
| 10% | 0.2 |
| 2% | 1 |
| 0.1% | 20 |
| 0.01% | 200 |

At the 0.1% exit probability, the path produces one or more Boltzmann observers with probability **95.26%**. If \(q=(1+\beta)^{-2}\) is the chance of zero within one cycle, averaging over the geometrically distributed number of cycles gives \(pq/[1-(1-p)q]\) for the chance of zero overall. In 40,000 simulated paths, 4.60% had zero, compared with the exact 4.739%. A terminal exit probability chosen anew on every visit from **[0.05%, 0.2%]** gives an exact worst-case ratio of **40**. If the initial distribution places only a fraction \(\eta\) in this recycling sector and otherwise starts in an ordinary-only sector with one expected ordinary observer, the worst-case ratio is \(40\eta\). The dominance threshold is then \(\eta=2.5\%\) for this example.

## Sharp inequality with uncertain transitions

For each transient vacuum \(i\), a row choice \(a\) gives a substochastic transition row \(P_{ij}(a)\) among transient vacua and nonnegative expected counts \(b_i(a)\), \(o_i(a)\) for the visit. Missing row mass represents terminal exit. The row choice can depend on all earlier states or observed events. Assume some weight vector \(w>0\) and \(\gamma<1\) satisfy \(P(a)w\leq\gamma w\) for every row choice. For each allowed initial distribution \(\mu\), assume the expected ordinary count has a positive lower bound across all policies.

A vector \(v\) satisfying the following inequalities bounds the expected ratio above by \(r\) whenever \(\mu v\leq0\).

\[
v_i\geq b_i(a)-r o_i(a)+\sum_j P_{ij}(a)v_j\qquad\text{for every }i,a.
\]

Condition on the history and sum the inequalities through the first \(N\) visits. The accumulated expected difference is at most \(\mu v-\mathbb E[v(X_N)]\), with terminal potential zero. The weighted contraction forces the second term to zero and bounds the expected total number of visits. This establishes the bound even when the choices depend on the realized path.

For finite row sets, replacing the inequality by equality with a maximum over rows defines a contraction in the \(w\)-weighted supremum norm. Its unique fixed point is the smallest feasible potential, and a stationary policy choosing a maximizing row attains that value. Taking the convex hull of the rows leaves the inequalities unchanged. As \(r\) increases, the maximal expected difference crosses zero exactly once because the denominator is uniformly positive. The root gives the largest attainable expected ratio. For uncertain initial conditions in a convex hull, checking \(\mu v\leq0\) at every vertex certifies the same proposed threshold for the entire hull.

The exact rational checker exhausts all 12 stationary policies in a separate three-vacuum example. Its ratio ranges from **0.0353 to 1.7387** for the displayed initial mixture. The largest ratios for the three pure initial vacua are **2.3800, 2.6307 and 1.2275**. For the dominance threshold \(r=1\), a separate 180-step Bellman calculation agrees with the exact infinite-horizon result to within \(3.2\times10^{-19}\) in each component. The rates are deliberately synthetic. They supply examples and counterexamples to rules for this model and do not estimate how often Boltzmann observers arise in a real vacuum.

## Reproduction

The bundle includes the exact transition rows, all expected counts, the stationary policies and Bellman certificate potentials. It needs Python’s standard library only.

```sh
python check_landscape.py reproduced.json
cmp reproduced.json results.json
```
