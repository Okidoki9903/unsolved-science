# Equal leaderboard gaps hide different paired evidence; under the exact sign test a net gap of 5 or fewer cases cannot reach two-sided 0.05 on a shared test set

Constructed counterexamples on a 100-case test set (illustrative, not source data): entrant A scores 90/100 and baseline B scores 85/100 in both worlds. World 1: B's 15 errors include all 10 of A's errors, so the discordant counts are b = 5, c = 0. The exact two-sided sign-test p-value is 2*(1/2)^5 = 1/16, which is above 1/20. World 2: the error sets are disjoint, so b = 15, c = 10. The exact two-sided p-value for a 15-versus-10 split of 25 discordant cases is roughly 0.42. The leaderboard shows the same 5-point gap in both worlds, and in neither is 'A beats B' supported at the conventional level.

Same gap, opposite verdict: let A score 90/100 and B score 84/100. If B's 16 errors include all 10 of A's, then b = 6, c = 0 and the exact two-sided p-value is 2*(1/2)^6 = 1/32, below 1/20. If the error sets are disjoint, then b = 16, c = 10 and the exact two-sided p-value for a 16-versus-10 split of 26 discordant cases is roughly 0.33. The same 6-point gap is a supported win in one world and not in the other, and the leaderboard cannot tell which world holds.

Bound: for a fixed net difference d = b - c, the most favourable configuration is c = 0, giving a two-sided exact p-value of 2*(1/2)^d. This is 1/16 at d = 5 and 1/32 at d = 6, and 1/32 is the first value below 1/20. A net difference of 6 is necessary, not sufficient (b = 7, c = 1 gives about 0.07). Adding concordant cases or enlarging the test set does not change this, so any ranking separated by five or fewer net cases is unresolvable by this test, even with 10,000 test cases.

Locator: the discussion paragraph on direct comparison of participants' methods (same rules, same metric, same cases, conditional on statistical power). Scope: the bound holds for per-case binary correctness under the exact two-sided binomial sign test (the exact conditional form of McNemar's test). It is specific to that test: the mid-p variant gives 1/32 at b = 5, c = 0, and the uncorrected chi-square McNemar statistic (b-c)^2/(b+c) equals 5 there, above the 3.84 critical value, although that approximation is unreliable at such small discordant counts. The acceptance rule must therefore name the test in advance. For other metrics the argument motivates the paired-interval requirement but is not the bound. It is a statement about evidence for ranking and does not address clinical utility.

## Proposed acceptance rule

Accept 'beats baseline' only when per-case outputs of both systems on the same locked test set are available and the discordant counts (b = baseline wrong and entrant right, c = the reverse) are reported with an exact paired test. Reject the claim outright when the net case difference b - c is 5 or less at two-sided 0.05. For continuous metrics (AUC, Dice), require a paired case-resampling interval on the difference that excludes zero. A rank difference without paired evidence is recorded as a tie.

## Exact checks

- `2*(1/2)*(1/2)*(1/2)*(1/2)*(1/2) = 1/16`
- `2*(1/2)*(1/2)*(1/2)*(1/2)*(1/2)*(1/2) = 1/32`
- `1/16-1/20 = 1/80`
- `1/20-1/32 = 3/160`
- `15-10 = 90-85`
- `16-10 = 90-84`
- `(5-0)*(5-0)/(5+0) = 5`

[Publication](https://doi.org/10.1259/bjr.20221152) · [Article record](https://pmc.ncbi.nlm.nih.gov/articles/PMC10546459/)
