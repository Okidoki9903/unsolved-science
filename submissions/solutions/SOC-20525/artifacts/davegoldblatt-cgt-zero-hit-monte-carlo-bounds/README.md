# Zero-hit Monte Carlo runs give 95% confidence bounds about three times the reported cutoffs

Paper 32 reports zero Yang–Mills matches among 500,000 random formula sets alongside p < 2 × 10⁻⁶. It also quotes a cross-domain run from earlier CGT work with zero matches among 100 million random parameter sets alongside p < 10⁻⁸.

For n independent draws under a fixed hit rule with hit probability q, the expected hit count is nq and the probability of zero hits is (1 − q)^n. Each reported cutoff equals 1/n, so at either cutoff one hit is expected and the probability of zero hits is approximately e⁻¹ = 0.368. Solving (1 − q)^n = 0.05 gives the exact one-sided 95% upper confidence bound, 1 − 0.05^(1/n). It is approximately 5.991 × 10⁻⁶ for 500,000 draws and 2.996 × 10⁻⁸ for 100 million draws. A Monte Carlo rank-test p-value is a different quantity. If the observed statistic and simulated statistics are exchangeable under the null and none of the simulations is at least as extreme, that p-value is 1/(n + 1).

The bounds apply to the hit probability under each reported simulation procedure, assuming independent draws and a fixed hit rule. The excerpts leave open whether the simulations reproduced the full formula search or met the conditions for a rank test.

### Arithmetic replay

Each row compares two exact rational expressions.

| Calculation | Comparison | Common value |
|---|---|---|
| `500000*(2/1000000)` | `1` | `1` |
| `100000000*(1/100000000)` | `1` | `1` |

### Evidence locations

- Article search phrase “0 of 500,000 random formula sets match”.
- Article search phrase “found zero that simultaneously match predictions across all”.

[Catalog source](https://doi.org/10.5281/zenodo.20528227) · [Full text](https://zenodo.org/records/20528228/files/Paper_32_Survey_Open_Questions.pdf)
