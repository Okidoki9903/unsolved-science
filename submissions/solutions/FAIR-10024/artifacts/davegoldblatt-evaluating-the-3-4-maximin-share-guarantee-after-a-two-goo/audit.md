# Evaluating the 3/4 maximin-share guarantee after a two-good allocation

Each agent values the six distinct goods at (2,2,2,1,1,1). Total value 9 gives an upper bound of 3 on the three-agent MMS, attained by three bundles each containing a 2 and a 1. The original target is 9/4. Fix a first award of two 2s. The remaining values (2,1,1,1) have two-agent MMS 2 by integrality, total value 5, and the split 2 | 1+1+1. Of the 16 labeled completions, eight give both remaining agents at least the residual target of 3/2. In four of these, B receives value 2 by taking the 2 or two of the three 1s. In the other four, C receives value 2. Meeting the original target would require integer value at least 3 for each, exceeding the remaining total. For a fixed first award of a 2 and a 1, the remaining values (2,2,1,1) have MMS 3. Exactly four completions give B one of each value and C the other two goods. Across all 15 possible first pairs, three pairs of 2s leave no valid completion, nine mixed pairs each have four valid completions, and three pairs of 1s already miss the first agent’s original target.

## Acceptance rule

State that for n equally entitled agents with nonnegative additive valuations over a finite set M of indivisible goods, there exists a complete allocation in which each agent i receives value at least (3/4) MMS_i(M,n). Define MMS_i(M,n) as the maximum, over n-bundle partitions of M, of the smallest bundle value according to i. To verify a proposed allocation, check that its bundles partition M and compare each final bundle with its owner’s original target. The bound is a lower bound on the universal guarantee.

Run `python3 check.py` to reproduce the numerical example.

[↑ Ghodsi, Mohammad; Hajiaghayi, Mohammadtaghi; Seddighin, Masoud; Seddighin, Saeed; Yami, Hadi (2018). "Fair Alloca](https://doi.org/10.1145/3219166.3219238)
