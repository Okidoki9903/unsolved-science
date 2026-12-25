# Estimating subgroup treatment effects with missing network edges

When influence extends two steps through a network, failing to observe a single edge can hide several exposed people. We give a correction that uses only sampled edges and their known observation probabilities. The correction identifies the all-treated versus all-control contrast within each specified baseline subgroup under the assumptions below. It works even when several paths connect the same pair of people.

## Design and estimand

Observe independent, identically distributed clusters of bounded size. Each contains a simple latent undirected graph $A$. The true graph and baseline covariates may be random. Conditional on the graph and covariates, each existing edge is independently retained with a known probability $p_{ij}$ bounded away from zero. There are no spurious edges. The analyst knows the retention probability for any sampled edge. The audit is independent of randomized treatments and potential outcomes conditional on the graph and covariates. A fresh trial draws a fresh audit. Conditional inference after permanently fixing one erroneous network is a different design.

Assign independent fair binary treatments inside every cluster and put $S_j=2Z_j-1$. Unit $i$ can depend on treatments on the true closed two-hop neighborhood $H_i$. Suppose its conditional mean is a multilinear polynomial of degree at most two in those signs. Coefficients may vary by unit, graph and covariates. Random outcome noise has conditional mean zero given treatments, graph, covariates and audit. Cluster scores have finite second moments and positive limiting variance. There is no interference between clusters.

For a specified subgroup, assume each cluster has the same positive number of group members, as in the experiment. Our target is the expected cluster average of their potential outcome contrast between treating everybody and treating nobody. The same construction estimates the overall contrast with the whole cluster as group. Reported group intervals have marginal coverage.

## Two identities

Write $B_{ij}$ for a sampled edge, $V_{ij}=B_{ij}/p_{ij}$ on distinct units, and set diagonal entries of $V$ to zero. A missing edge contributes zero. For distinct $i,j$ set
$$
 W_{ij}=1-(1-V_{ij})\prod_{k\ne i,j}(1-V_{ik}V_{kj}),\qquad W_{ii}=1.
$$
For fixed $i,j$ the direct edge and the pairs of edges indexed by different $k$ are disjoint collections of edge variables. They are independent in this audit design. Each $V$ has expectation $A$ conditional on the graph. Multiplying expectations proves $E[W_{ij}\mid A,X]=\mathbf 1\{j\in H_i\}$. A realized $W$ may be negative or greater than one; it estimates an indicator in expectation.

For an outcome polynomial $f(S)$ supported on $H_i$, orthogonality of the independent signs gives
$$
 E\left[2 f(S)\sum_{j\in H_i}S_j\right]=f(+\mathbf 1)-f(-\mathbf 1).
$$
Indeed only singleton monomials survive the expectation. On the right the constant and all quadratic monomials cancel and the linear terms double. This degree restriction matters for cubic and higher odd interactions. Known-neighborhood estimators for low-order effects are developed by Cortez-Rodriguez, Eichhorn and Yu. Here we combine that idea with the edge-audit identity for a union of overlapping two-edge paths. [Low-order interference under unit randomization](https://arxiv.org/abs/2208.05553)

## Estimator and inference

Fit any fixed own-treatment predictor $g_i(Z_i,X_i)$ on independent training data, or specify it in advance. Subtract it from the observed outcome, apply the two identities, and add its exact treatment contrast back:
$$
 U_i=g_i(1,X_i)-g_i(0,X_i)
       +2\{Y_i-g_i(Z_i,X_i)\}\sum_j W_{ij}S_j .
$$
The conditional mean of $U_i$ given graph, baseline covariates and the independent training fit equals the desired unit contrast, averaging over the edge audit, treatment assignment and outcome noise. This remains true with a misspecified predictor. Averaging within group in each cluster and then across clusters gives an unbiased estimate of the stated target. Dependence between units inside a cluster is unrestricted.

Conditional on the frozen fit, the cluster averages are iid. The law of large numbers gives consistency, and their sample variance consistently estimates the variance of one cluster score. The studentized central limit theorem yields asymptotic marginal 95% intervals. Resampling clusters reproduces the sampling unit, giving the usual consistent bootstrap for a studentized iid mean in the nondegenerate finite-variance case (with increasing numbers of clusters and bootstrap replicates). The finite check uses the reported fixed bootstrap sizes. We estimate effects with and without full edge observation. No true neighborhood or hidden edge is an estimator input. The simulator caches the same matrix calculation for repeated sampled configurations.

## What the experiments found

Each setting used 10,000 trials. The eight-unit clusters had one of two graph topologies, a two-step spillover and an own-treatment/neighbor interaction. The validation regression was frozen after 128 independent training clusters. For one setting the retention probability was 0.5 for some edges and 0.8 for the others. Results below are for the two-sided cluster bootstrap-t interval. Width is in outcome units. Each subgroup has four units per cluster.

| Edge observation | Overall coverage, 64 clusters | Overall mean width | Group with effect 4.1, 128 clusters | Group with effect 5.7, 128 clusters |
| --- | ---: | ---: | ---: | ---: |
| Complete | 95.20% | 1.823 | 94.91% | 95.22% |
| 75% | 94.27% | 2.015 | 94.61% | 94.73% |
| 50% | 94.06% | 2.392 | 94.49% | 94.36% |
| Unequal | 94.69% | 2.142 | 95.02% | 95.06% |

At 50% observation the initial naive estimator had bias -1.897 and coverage 4.55%. The unadjusted inverse estimator removed almost all the bias, but its basic Student interval covered only 93.34%. On fresh draws, bootstrapping alone reached 93.45% in that regime. The independent regression adjustment reduced the final RMSE to 0.567 and improved interval coverage. The earlier results and seeds accompany the final runs. Coverage figures are empirical estimates. No coverage guarantee at exactly 64 or 128 clusters follows from the asymptotic argument.

The catalog names a standardized verifier that is absent in the repository revision used here. The experiments use our two graph topologies and known sampling design. Unknown or dependent edge retention, arbitrary higher-order spillovers, a single connected population without independent clusters, and the official benchmark remain unresolved.

## Replay

The exact four-node tests enumerate all 64 graphs, every possible edge thinning, and all treatment sign patterns for the degree-zero, one and two basis functions. The statistical simulations require NumPy and SciPy. The four simulation commands reproduce the four recorded experiments in order.

```sh
python3 exact.py
uv run --no-project --python 3.12 --with numpy --with scipy python sim.py
uv run --no-project --python 3.12 --with numpy --with scipy python bootstrap.py
uv run --no-project --python 3.12 --with numpy --with scipy python residual.py
uv run --no-project --python 3.12 --with numpy --with scipy python subgroups.py
```
