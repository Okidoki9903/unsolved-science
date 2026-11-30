# Identical species-sampling histories can give different unseen-species forecasts

Specify a finite-prediction version of the catalogue question. Draw `n` training observations independently from a fixed discrete distribution. The target over the next `m` observations is the expected number of distinct species absent from training and present at least once in the new observations. Labels carry no side information. This is the unseen-species extrapolation target studied by Orlitsky, Suresh and Wu. Moment matching is an established tool in the related support-size problem. The benchmark below gives exact finite matches of training laws and checks the separation of the forecast targets. [Unseen-species extrapolation](https://doi.org/10.1073/pnas.1607774113), [moment matching and support size](https://arxiv.org/abs/1504.01227).

## A four-observation benchmark

Each row describes species with equal probability. The probability of an individual species is the listed numerator divided by 11,200.

| Numerator per species | Multiplicity in A | Multiplicity in B |
| ---: | ---: | ---: |
| 1 | 2,048 | 0 |
| 4 | 0 | 1,540 |
| 8 | 990 | 0 |
| 12 | 0 | 420 |
| 16 | 77 | 0 |
| Support size | 3,115 | 1,960 |

All power sums of probabilities through degree four coincide. For example, the probability that all four observations are distinct in either world is `109313786439/109760000000`. The law of each exact equality pattern of the four draws is identical, including which positions repeat.

Conditional on four distinct training draws, the forecasts for 10,000 more observations are 2,271.9316 new species in A and 1,912.7821 in B. The absolute difference is between 359.149430 and 359.149431. The unconditional forecasts differ by about 359.149 as well. Even the unconditional probability that the single next draw is new differs, by the exact amount `99/2458624000000000`. The exact one-draw difference is small, while the specified longer horizon distinguishes the forecasts substantially.

## Why the training laws agree

Let `s_j=sum_i p_i^j`. For a partition of training positions into blocks, the probability that all observations within each block are equal, allowing additional equalities across blocks, is the product of `s_j` over the block sizes `j`. This follows from independence across disjoint groups of draw positions. That probability is also the sum of the probabilities of all exact partitions coarser than the specified partition. Subtracting in order of increasing numbers of blocks recovers the exact probability of every partition. Thus the first `n` power sums determine the equality-pattern law for `n` draws.

This gives an identical law for the full labelled sample under two explicit mixtures. Embed both probability vectors into the same label set using zero padding, then assign masses to labels by a uniform random permutation before drawing the sample. Conditional on an exact equality pattern, the distinct observed labels are assigned uniformly without replacement under either mixture. The fixed support size within each mixture differs. In particular, under these two mixtures the conditional mean forecast given any particular ordered sample of four distinct labels takes the respective values above.

## Construction for arbitrary fixed training size

For an integer `n≥1` and integer `c≥2`, take `n+2` distinct nodes `x = (0,1,c,2c,…,nc)`. Assign each node the rational weight `w_j = 1 / product_(i ≠ j)(x_j−x_i)`. Lagrange interpolation of a monomial `t^k` shows that `sum_j w_j x_j^k` is its degree-`n+1` coefficient. It is zero for `0≤k≤n` and one for `k=n+1`.

Clear denominators to get nonzero integer weights. In A, use the positive weights as multiplicities. In B, use the magnitudes of the negative weights. Omit the zero node from both supports. The signed first moment is zero, so the total mass numerator `M` agrees. Give each species corresponding to node `x_j>0` probability `x_j/M`. All probability power sums from degree one through `n` match. The signed zeroth moment before removing the zero node is zero, so removing it leaves the two support sizes different by its multiplicity.

For fixed `n`, the magnitudes of the weights at nodes 0 and 1 are both of order `c^(−n)` before integer scaling, and their signs are opposite. All other weights have magnitude of order `c^(−n−1)`. After dropping node zero, the support on the side containing node 1 is therefore larger by a ratio of order `c`. Thus the ratio of support sizes can grow without bound for any fixed training size when the label universe may grow. This is an explicit benchmark with no lower bound on positive species probabilities.

For the unconditional forecast use `sum_i (1−p_i)^n [1−(1−p_i)^m]` by independence of the two sampling stages. To condition on a distinct training history, for each species replace the first factor with the conditional probability of its being absent. Compute that probability by dividing the probability of `n` distinct draws avoiding that species by the probability of `n` distinct draws. The omission removes one species from its mass group while keeping the original probability denominator.

## Exact verification

Run `python3.10 siddsg7-matched-species-occupancy.py` or a newer Python interpreter. In addition to matching the power sums, the program assigns distinct species to each block of every occupancy shape and counts the possible partitions of positions with that shape. This verifies equality and normalization independently of the interpolation argument. It covers five constructions at training sizes three, four, six and eight, including all 4,140 set partitions by shape at size eight. The forecast calculations use integer powers and rational arithmetic. The printed intervals round results outward to six decimal places. This makes a reproducible case for separating next-draw novelty, finite-horizon discovery and total support in the catalogue. [Prior catalogue specification audit](https://github.com/Okidoki9903/unsolved-science/blob/82dd7acb7e1ef3edb005567ecf5ba890182bf8f3/submissions/solutions/STAT-10008/0jz-spec-audit-species-sampling-philosophical.json).
