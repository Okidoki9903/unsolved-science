# ECON-0001 · Inference with cross-group spillovers

Cross-group interference can make the cluster estimator converge to a different effect from treating the whole population. A finite-sample confidence interval for the global effect remains possible when independent group assignments are known and an analyst can bound the strength of external interference. The result needs bounds on both exposure received and influence exerted. It does not require the identities of the hidden edges.

## Estimands and guarantee

Let each group receive a binary assignment independently with probability \(p\). Let its mean outcome \(Y_g(z)\) lie in \([0,1]\), with any interference across the groups. The average inverse-probability score is the marginal contrast \(\theta\) in expectation, comparing own treatment versus own control over the same randomized external assignments. The global effect \(\tau\) instead compares the all-treated and all-control outcomes.

Let \(L^{(s)}_{gh}\) bound the change in group \(g\)'s mean when flipping group \(h\), with \(g\)'s own assignment fixed to \(s\). Write \(B_s=n^{-1}\sum_g\sum_{h\ne g} L^{(s)}_{gh}\). Telescoping one changed assignment at a time gives

\[
|\tau-\theta| \le (1-p)B_1+pB_0 = B.
\]

For monotone nondecreasing external spillovers, \(0\le\tau-\theta\le B\). Additive ring interference reaches the bound. An own-treatment-by-neighbor interaction also reaches the directional bound with \(B_0=0\).

For concentration, subtract \(1/2\) from each observed outcome before calculating its inverse-probability score. This leaves its expected contrast unchanged. Flipping assignment \(h\) changes the estimator by at most

\[
c_h=\frac{\tfrac12[p^{-1}+(1-p)^{-1}]
+\max(p^{-1},(1-p)^{-1})\sum_{g\ne h}\max_s L^{(s)}_{gh}}{n}.
\]

The first term bounds the group’s own contribution. The second accounts for its influence on outcomes elsewhere. Let \(r=\sqrt{\tfrac12\log(40)\sum_h c_h^2}\). McDiarmid’s inequality gives at least 95% coverage for the marginal contrast in \([\hat\theta-r,\hat\theta+r]\). Under monotone external influence, extend the upper end by \(B\) to cover the global effect. Without monotonicity, extend both ends by \(B\). Concentration and identification widths have different sources. Related work addresses cross-cluster interference by altering exposure designs or imposing spatial restrictions. [McDiarmid](https://www.cambridge.org/core/books/abs/surveys-in-combinatorics-1989/on-the-method-of-bounded-differences/AABA597B562BDA7D89C6077E302694FB) · [Leung](https://arxiv.org/abs/2310.18836)

## Exact and simulated checks

Exact enumeration over 64 assignments in each six-group example checks the global effect, the estimator expectation, attainment of the bias bound, and the maximum effect of changing each assignment. The simulation uses \(p=0.35\), known spillover budgets, and 10,000 assignments per scenario. Below are results at 1,920 groups.

| Interference | True global effect | Expected naive estimate | Ordinary 95% interval coverage of global effect | Centered sensitivity interval width | Sensitivity coverage |
|---|---:|---:|---:|---:|---:|
| None | 0.180 | 0.180 | 95.22% | 0.136 | 100% |
| Ring | 0.340 | 0.180 | 0.00% | 0.325 | 100% |
| Own-treatment interaction | 0.340 | 0.236 | 0.00% | 0.269 | 100% |
| One external hub | 0.340 | 0.180 | 0.00% | 1.412 | 100% |

Centering reduced the ring interval’s mean width from 0.461 to 0.325. The hub case stays wide because one assignment affects nearly everyone. The coverage guarantee uses the supplied influence ceilings. Unknown ceilings and arbitrary long-range interference remain outside the guarantee. The simulation coverage of 100% reflects conservative intervals in these examples.

## Reproduce

Use Python 3.11 or newer. The recorded run used NumPy 2.2.6 and SciPy 1.15.3.

```sh
python -m pip install -r requirements.txt
python cross_group.py replay.json
diff results.json replay.json
```
