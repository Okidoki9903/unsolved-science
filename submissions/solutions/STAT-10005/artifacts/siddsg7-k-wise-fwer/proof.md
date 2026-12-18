# Sharp family-wise error for k-wise independent p-values

Consider `n` exact uniform null p-values. Require every group of up to `k` p-values to have a joint independent uniform law. A common threshold `t` rejects each null with p-value at most `t`. For `0 <= n t <= 1`, both ends of the possible family-wise error interval have a closed form and are attained by continuous p-values. For 20 pairwise independent null p-values, testing each at 0.05 gives a possible error range of 52.50% to 95.25%, with 64.15% under full independence.

This specializes the classical binomial-moment formulation of sharp union bounds to equal-threshold, k-wise independent null p-values. The contribution gives the extremizing continuous p-value laws, a calibration rule, and a finite exact benchmark. [Kwerel's sharp binomial-moment bounds](https://www.cambridge.org/core/journals/journal-of-applied-probability/article/abs/most-stringent-bounds-on-the-probability-of-the-union-and-intersection-of-m-events-for-systems-partially-specified-by-s-1-s-2-sk-2-k-m/FC1D79CF03535C4CF0769BEFA825D808) · [Ramachandra and Natarajan on pairwise independence](https://doi.org/10.1137/21M1408294)

## The exact interval

Put `S = number of p-values <= t` and `M_j = C(n,j) t^j`. These are the binomial moments `E C(S,j)` for `j <= k` by k-wise independence. Use `B_0=0` and let

```text
B_j = M_1 - M_2 + ... + (-1)^(j+1) M_j.
C_k = B_(k-1) + (-1)^(k+1) (k/n) M_k.
```

The exact range of `P(S >= 1)` is bounded by `B_k` and `C_k`. If `k` is odd, `B_k` is the upper endpoint. If `k` is even, `C_k` is the upper endpoint. The interval has width `(1-k/n) M_k`. Under full independence the two endpoints coincide.

The two polynomials in a count `s` are the same sums with `C(s,j)` in place of `M_j`. They vanish at zero. For `1 <= s <= n`, their differences from 1 are, respectively,

```text
(-1)^(k+1) C(s-1,k)
(-1)^k C(s-1,k-1) (1-s/n).
```

Thus each polynomial bounds the indicator `1{s>=1}` on the appropriate side. The first is tight on counts `0,...,k`. The second is tight on `0,...,k-1,n`.

To attain the first endpoint, put all mass on `0,...,k` and invert the binomial moments by setting

```text
q_j = sum from l=j to k of (-1)^(l-j) C(l,j) M_l .
```

To attain the second endpoint, put mass `t^k` at `n` and apply the same inversion up to `k-1` to the residual moments `C(n,l)(t^l-t^k)`. Both resulting laws are nonnegative. In the first inversion, the ratio of successive unsigned terms is `(n-l)t/(l+1-j) <= n t <= 1`. For the second, the ratio is at most the same value, since `t^(l+1)-t^k <= t (t^l-t^k)`. The sums consequently alternate with nonincreasing terms. Binomial inversion sets the zeroth moment to 1 and matches the required moments through degree `k`. The mass at `n` supplies the entire highest moment for the second law.

For either count law, choose the `S` rejected indices uniformly among size-`S` subsets. Every set of `j<=k` indices is jointly selected with probability `E C(S,j)/C(n,j)=t^j`. Inclusion-exclusion gives the product law for each subset of at most `k` selection indicators. Given the indicators, draw the p-values independently, uniformly on `[0,t]` for selected indices and `[t,1]` for the rest. On every subset of size at most `k` this makes the p-values independent uniforms on `[0,1]`. Their threshold count is the chosen count law, up to probability-zero endpoint ties. The `t=0` result follows directly from continuous uniform marginals.

## Calibrating the common threshold

For an error budget `alpha = 0.05`, use the unique root where the upper endpoint equals `alpha`. The upper endpoint is strictly increasing for `0 <= t <= 1/n`. Each `B_j` has positive derivative there by the alternating sum with decreasing terms obtained by differentiation. The modified polynomial is a convex combination of consecutive `B` polynomials, with a positive coefficient on the increasing polynomial even for `k=1`. At `1/n` the independent-family error alone is at least `1-e^-1`, and the worst-case error cannot decrease as the threshold increases. The root therefore gives the largest common cutoff for the dependence class.

The same cutoff controls the probability of rejecting any true null when false nulls are present, provided the true-null p-values still satisfy the stated subset condition. A smaller true-null family can be extended to `n` by adding independent uniform p-values. The original family's rejection event is contained in the extended family's event.

| k among 20 tests | Exact range at t = 0.05 | Largest common t for alpha = 0.05, rounded | Worst error at the independence cutoff |
| ---: | ---: | ---: | ---: |
| 1 | 5.00%–100.00% | 0.002500000000 | 5.12275755% |
| 2 | 52.50%–95.25% | 0.002505965872 | 5.11029230% |
| 3 | 54.6375%–66.75% | 0.002561367918 | 5.00002068% |
| 4 | 63.721875%–66.144375% | 0.002561370108 | 5.00001651% |
| 20 | 64.15140776% | 0.002561378777 | 5.00000000% |

For every `k<n` and positive `t<1` in the stated range, the upper polynomial is strictly above the union indicator at at least one count with positive probability under a fully independent binomial family. The upper bound is consequently strictly greater than the independent-family FWER. This shows why the independence-calibrated cutoff gives an excess even when whole subsets of p-values are independently uniform. The table concerns arbitrary k-wise independent uniform p-values. Šidák's original paper addresses rectangular confidence regions for multivariate normal means. [Šidák's original paper](https://doi.org/10.1080/01621459.1967.10482935)

## Replay

Run `python3 check.py` and compare its output to `results.json`. The script checks the two mass formulas and the prescribed moments in exact rational arithmetic. As an independent check it enumerates candidate supports for all vertices of the small count-law moment polytopes, solving each candidate by Lagrange interpolation against a binomial distribution. It checks 132 parameter combinations for `2 <= n <= 9`, with 5,940 potential supports and 528 feasible ones. Bisection brackets each displayed calibration root with rational evaluations. The published cutoff decimals are rounded summaries.
