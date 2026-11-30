# 'Majority of methods improved' rests on 11 of 20 sites, a split a fair coin produces 41% of the time; the average per-lesion score was negative

Source locator: abstract, Results (22 submissions, 2 excluded, 11 of 20 with numeric JAFROC gain, mean and range of per-lesion and per-case scores) and Conclusion (majority of methods improved). Sign-test calculation: with 20 exchangeable sites and probability 1/2 each, the number above the comparator is Binomial(20, 1/2). Since C(20,10) = 184756 and 2^20 = 1048576, P(X >= 11) = (1048576 - 184756)/2 / 1048576 = 431910/1048576, about 0.412 one-sided and about 0.82 two-sided. An 11 to 9 split is the single most likely way for a set of ineffective methods to produce a 'majority'.

Selection effect, as a constructed thought case: if all 20 entries had identical true performance, one would still be declared winner and a couple would sit nearest the full-dose reference by noise alone, so 'two sites comparable to full dose' has the same shape as a no-effect outcome. The abstract itself notes the study was not designed for these comparisons and that intervals were wide, which is consistent with this reading. The score structure adds to the problem: the cross-site means combine to (47 - 24.2)/2 = 11.4%, and since the best per-lesion value was 3% and the best per-case value 70%, no entry's total can exceed 36.5%. The ranking was therefore decided within a compressed, penalty-dominated range.

Scope: the independence assumption in the sign test is a simplification and is optimistic. The calculation says nothing about any individual method, which may well be effective. It shows only that the vote count and the ranking, as summarized, cannot establish it. Only the abstract was available, so per-site intervals in the full text may support stronger claims for specific entries.

## Proposed acceptance rule

Accept 'method improves on unprocessed quarter-dose' only if a paired multi-reader multi-case interval for that method's figure-of-merit difference excludes zero after adjusting for the number of methods compared (20 here), not if it is merely numerically higher. Accept 'comparable to full dose' only against a pre-stated non-inferiority margin whose bound is met. Report the winner's score with an interval and the rank uncertainty (for example the probability that the top-ranked entry is truly top under resampling of readers and cases), and do not use a vote count of numeric improvements as the summary claim.

## Exact checks

- `22-2 = 20`
- `(1048576-184756)/2 = 431910`
- `431910/1048576 = 215955/524288`
- `(47-242/10)/2 = 57/5`
- `(3+70)/2 = 73/2`

[Publication](https://doi.org/10.1002/mp.12345)
