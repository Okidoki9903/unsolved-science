# Fewer test permutations for constructing a fixed Shellsort schedule

Du and Wan's November 2026 preprint gives a fixed decreasing gap sequence with optimal average comparison cost `Theta(n log n)` on uniform permutations. Its randomized preprocessing constructs such a sequence with high probability by testing candidate gaps. The construction can use `O(n^(2/3) log(n/delta))` test permutations and `O(n^(4/3) log(n/delta))` candidate-pass evaluations, where `delta` is the allowed failure probability. These are upper bounds for the preprocessing counts. The schedule has the same comparison guarantee once fixed. [Du and Wan, arXiv:2611.27671v1, Corollary 1.2 and Theorem 1.3](https://arxiv.org/html/2611.27671v1)

## A bound from the surviving inversions

Use the paper's scale `s`, its three fixed passes, and its eight candidate intervals. Each interval has `s/16` gaps. Its potential is `Q(A) = sum_i (A_i-i)^2` on permutations of ranks 1 through n. Lemmas 2.2 and 2.3 say that after the fixed passes and throughout that scale there is no inversion at distance at least `U = 8 s^(3/2)`. Lemma 2.1 says any further pass decreases `Q` weakly. [Fixed gaps and potential, §2](https://arxiv.org/html/2611.27671v1#S2)

For a position `i` with `A_i > i`, there must be at least `A_i-i` smaller ranks to its right. Of the `A_i-1` smaller ranks, at most `i-1` can lie to its left. Each smaller rank to the right forms an inversion with endpoint `i`, and these endpoints have distinct distances. If `A_i < i`, there must be at least `i-A_i` larger ranks to its left by the same count. Thus the absolute displacement of any rank is bounded by the largest surviving inversion distance, taken as zero for the sorted array. Every candidate score observation after the three fixed passes therefore lies in

```text
[0, R_s],   R_s = n min(n^2, 64 s^3).
```

This uses the range of an actual score at this stage of the construction. The paper uses the larger range `[0,n^3]` at every stage.

## The modified sample count

Write `t_s = n s^2`, the accuracy per candidate needed in the preprint's proof. Put `r_s = R_s/t_s = min(n^2/s^2, 64s)` and `B = ceil(log2(4n/delta))`. Let `D = 17,926,820,018,157`, the ceiling of `max(64, 8 (30 · 2^34 + 2)/(1 - 0.77))`, as in the scale induction of Theorem 1.3 up to integer rounding. For each of the eight intervals at scale `s`, use a fresh batch of

```text
m_s = B min(ceil(r_s^2), ceil(2(D+1) r_s))
```

uniform test permutations. Within a batch reuse the same starting permutations for all candidate gaps, as the preprint does. Keep its minimization rule and its fixed passes. [Construction, §3](https://arxiv.org/html/2611.27671v1#S3)

Condition on any realized training history through the preceding interval with all earlier estimates accurate to their respective `t_s`. At entry to the current scale, the true mean potential over a fresh uniform input is at most `D n s^2`. This holds at the first scale from `Q <= n^3` and the definition of the largest scale. Within the scale it remains true for every prefix and candidate extension since each pass weakly decreases potential. Hence for each current candidate the score observation `X` satisfies

```text
Var(X) <= E[X^2] <= R_s E[X] <= R_s D t_s.
```

With `m` fresh permutations, Bernstein's inequality gives

```text
P(|mean(X) - E[X]| > t_s)
  <= 2 exp(-m t_s^2 / (2 Var(X) + 2 R_s t_s/3))
  <= 2 exp(-m / (2(D+1/3) r_s)).
```

The Bernstein batch size makes this at most `delta/(2n)`. The other batch size gives the same bound by applying Hoeffding to the interval `[0,R_s]`. Taking their minimum chooses whichever proof has the smaller requirement. The estimates for different gaps on the same trials may be dependent. The first-error bound uses a union bound and needs independence only across the trials of each fixed score. [Bernstein inequality, Theorem 1.11](https://assets.cambridge.org/97805217/38415/excerpt/9780521738415_excerpt.pdf#page=9)

When every estimate at the current interval is accurate, the empirically selected gap has true mean score at most the best true score plus `2t_s`. The paper's contraction therefore gives a mean after that pass of at most `0.77` times the incoming mean plus `(30 · 2^34 + 2) n s^2`. Eight passes give a coefficient less than `1/8` and an additive constant at most `D n s^2/8`. This gives `D n (s/2)^2` on exit and closes the induction on histories with no earlier error. That induction justifies the mean assumption in the Bernstein step. There are fewer than `n` candidate scores. Summing the conditional probabilities of the first inaccurate score gives a total of at most `delta/2`. The paper's bounded-bit sampling scheme reserves at most `delta/2` for any tie in the random keys, using the revised deterministic total batch count for its bit length. Conditional on no ties the permutations in all batches are independent and uniform. The comparison analysis in Theorem 1.3 then applies on the accurate-estimate event.

## Count the work

Let `s* = n^(2/3)/4` be the point where `n^2/s^2 = 64s`. Summing `r_s` over the dyadic scales below this point uses the geometric sum of `64s`. Above it, the geometric sum uses `n^2/s^2`. Both are `O(n^(2/3))`. There are eight batches per scale. To count candidate-pass evaluations, multiply a batch size by the total of `s/2` gaps tried at that scale. The resulting sum of `s r_s` is `O(n^(4/3))`, using `64s^2` below the crossing and `n^2/s` above it. Applying the already chosen prefixes costs an additional `O(n^(2/3) log n log(n/delta))` gap-pass evaluations. These are counts of gap-pass evaluations, each of which processes an array of length n.

At the fixed terminal scale 64 the preprint prescribes a batch size of order `n^4 log(n/delta)`, and the earlier dyadic batches sum to the same order. The modified count is at most the preprint's count at every scale because `r_s <= n^2/s^2`. The constants inherited from the contraction argument are large. The finite counts below quantify the guaranteed batch formula and do not predict practical sorting speed.

## Replay

Run `python3 check.py` from this directory and compare its output with `results.json`. It checks the displacement inequality on all 46,232 permutations of lengths 2 through 8. It also checks the preprint's representation bound on 120 large-scale distance and interval pairs, including both ends of the distance range, with direct pair enumeration on 4,455 small counting controls. The minimum observed count divided by `w^2/(2b)` in the large-scale checks was about 1.02134, against the preprint's lower bound 0.99. The budget check computes exact integer counts for the two constructions with the common factor `B` removed. For example, at `n=65,536` it yields 9,382,499,223,552 test permutations in the paper's formula and 5,109,221,376 with the revised formula, both before multiplying by `B`. These budgets were computed, with no training run required.

The preprint's fixed-sequence existence result is due to Du and Wan. This contribution supplies the stagewise range and variance bounds and the resulting preprocessing count. The finite checks exercise these ingredients and the key counting lemma at selected inputs.
