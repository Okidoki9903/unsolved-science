# soc-20781-irr-bound verifier

Exact rational check of Cuthbert's (2023, [doi:10.3390/jrfm16080348](https://doi.org/10.3390/jrfm16080348))
Section 6 bound on one transaction. For cashflows `a_0 < 0 < a_n` with Cuthbert partition into pure investments,
`H`/`L` the largest/smallest block gross return and `r` the number of positive gross-return roots of
`sum_j a_j beta^-j` (with multiplicity, negative net rates included):

    H/L >= (n/(n-r+1))^2 * mean(beta) * mean(1/beta) >= (n/(n-r+1))^2

```bash
python verifiers/soc-20781-irr-bound/verify.py verifiers/soc-20781-irr-bound/example_five_distinct_roots.json
```

## Payload

```json
{"verifier": "soc-20781-irr-bound",
 "cashflows": ["-1", "5", "-10", "10", "-5", "1"],
 "blocks": [{"length": 2, "rate": "5"}, {"length": 2, "rate": "1"}, {"length": 2, "rate": "1/5"}],
 "claimed_positive_roots": 5}
```

Numbers are integers or strings (`"1/2"`); floats are rejected. `claimed_positive_roots` is optional and only
compared with the exact count. `blocks` are consecutive; each needs a positive gross `rate`, strictly decreasing.

## What is checked (all `fractions.Fraction`)

1. Partition: lengths add up, rates positive and strictly decreasing, each block has every discounted prefix sum
   `<= 0`, total `0` and a positive last flow.
2. `r` is computed, never trusted: Yun squarefree decomposition, then Sturm sequences on `(0, inf)`.
3. The outer inequality `H/L >= (n/(n-r+1))^2`, exactly.
4. The middle term with rational isolating intervals refined by bisection (exact when roots are rational).
   `mean_product_bound` is `verified`, or `inconclusive` if 80 halvings do not decide an equality case with an
   irrational root. A violation of the inequality fails the run.

Exit codes: 0 pass, 1 invalid or violated.

## What is not checked

One instance only. A pass does not prove the theorem for all `n` and `r`; the report carries
`claim_type: single_instance` and `spec_targets_not_checked`. The all-`n` proof is PR #261 (merged), and its Lean
formalization is PR #2078. The four fixtures of `jakeybakeypants-irr-certificate.py` pass (`tests/test_irr_bound_verifier.py`).
