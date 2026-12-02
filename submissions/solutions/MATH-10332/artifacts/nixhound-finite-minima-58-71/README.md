# Exact finite minimum overlaps at 58 and 71

**M(58) = 23 and M(71) = 28** for the signed, all-pairs Erdős minimum-overlap problem. For each n, partition the integers from 1 to 2n into equally large sets A and B. For each integer k, count all pairs (a,b) in A × B with a−b=k. M(n) is the smallest possible peak across all signed shifts.

The contribution is two explicit partitions and verification of their finite optimality using an existing lower bound. The limiting constant remains open.

| n | Ordered pairs | Maximum in the supplied word | Signed shifts attaining it | Ratio a smaller peak would require |
|---:|---:|---:|---:|---:|
| 58 | 3,364 | 23 | 32 | 22/58 = 11/29 |
| 71 | 5,041 | 28 | 41 | 27/71 |

## Upper certificates

The first character in each [binary word](witnesses.json) represents position 1. Ones belong to A and zeros to B. The [checker](verify.py) visits every ordered pair. It independently multiplies the generating polynomials for A and the reflected B in an integer base large enough to prevent carries. Both methods agree at **every** signed shift, including those with zero count.

Run the certificate with standard Python and assertions enabled.

```sh
python verify.py
```

A separate [Lean certificate](MinimumOverlapWitnesses.lean) checks that each literal word is balanced and computes the larger of the two oriented overlap counts at every lag. Its two theorems certify the finite upper witnesses. It imports only `Std`.

```sh
lean MinimumOverlapWitnesses.lean
```

The optional [search program](search.cpp) starts from balanced words, biased toward more ones in the center. It uses pair swaps and short reversals and penalizes lags exceeding the target. Each returned word is sufficient for the upper proof independently of the search trajectory. On GCC 16.2 with libstdc++, these commands reproduced the two saved words.

```sh
g++ -std=c++20 -O3 -march=native search.cpp -o /tmp/minoverlap-search
/tmp/minoverlap-search 58 23 99 17
/tmp/minoverlap-search 71 28 36 71
```

## Lower bound and external premise

Let μ be the limiting ratio M(n)/n. For a fixed balanced word w, write D(k) for its signed multiplicities, taking zero outside its support. Replace each symbol by q consecutive copies. At shift qd+r, for integer d and 0≤r<q, the enlarged word has count

```text
(q−r) D(d) + r D(d+1).
```

For q−r positions within a repeated block, the two positions use base symbols separated by d. For the other r positions they use separation d+1. The peak of the enlarged word is therefore exactly q times its original peak. Applying this to a minimizing word gives M(qn)/(qn) ≤ M(n)/n. Taking q to infinity yields μ ≤ M(n)/n. Haugland describes the limiting formulation, and this finite dilation argument is also recorded by Bert Dobbelaere in the OEIS entry. [Haugland](https://arxiv.org/abs/1609.08000) · [OEIS A393584](https://oeis.org/A393584)

Price reports the computer-assisted lower bound μ > 0.38055470. Wetch's later certificate reports μ > 0.380627425 and builds on earlier work including Price's. Either bound suffices, since both 11/29 and 27/71 are strictly below 0.38055470. Thus a peak of 22 at order 58 or 27 at order 71 would contradict the cited lower bound. Integrality and the two witnesses give the equalities. [Price, pinned proof and certificate](https://github.com/Leeham06972452/erdos-36-lower-bound/tree/6bc610e40083ef61a40966dfb5d38612cabc4c5b) · [Wetch, pinned proof and certificate](https://github.com/justinwetch/erdos-36-minimum-overlap/blob/27b1cba5f929da7182e97d2e8c42c78c5ee5d4a8/TECHNICAL_NOTE.md)

The local checks reproduce both finite upper bounds and the exact rational comparisons. The external interval-arithmetic lower-bound certificates were used as cited and were not rerun here. White’s published 0.379005 lower bound by itself is insufficient at these two orders. [White](https://arxiv.org/abs/2201.05704)

## Comparison with previous finite results

The OEIS entry reviewed on December 2, 2026 lists values through n=33. Catalog PR #3700 gives nine further finite minima, with largest order 63, and omits 58 and 71. Directly doubling the known order-29 word gives peak 24 at 58. The order-58 witness improves that construction by one. The prior catalog reduction gave the signed-count identity and checked small orders, while PR #3750 concerns the limiting lower bound. This result leaves the intervening unlisted finite orders and the limiting constant undetermined. [OEIS version reviewed](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A393/A393584.seq) · [Finite values in PR #3700](https://github.com/Okidoki9903/unsolved-science/pull/3700) · [Earlier signed-count identity](https://github.com/Okidoki9903/unsolved-science/pull/1431) · [Limiting bound in PR #3750](https://github.com/Okidoki9903/unsolved-science/pull/3750)
