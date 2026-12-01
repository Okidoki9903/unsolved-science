# A bounded reverse-path sieve for Collatz

Searching up to nine inverse steps at each of the first 24 accelerated Collatz iterates eliminated **369,528 of the 8,023,681 residue classes** left by the published four-rule baseline, a 4.61% reduction at modulus (2^{24}3^4=1{,}358{,}954{,}496\). Extending the baseline one forward step lowered survivor density by 6.69%. In a high-integer trajectory sample, the reverse sieve removed only 3.65–3.70% of the remaining forward iterations. The comparison gives little evidence for adopting this reverse search as a speed optimization at these horizons. [Angeltveit's four sieves](https://arxiv.org/html/2602.10466v1#S2) · [Bařina's verification through (2^{71})](https://doi.org/10.1007/s11227-025-07337-0)

## Exact residue census

For the shortcut map (T(n)=n/2\) on even inputs and (T(n)=(3n+1)/2\) on odd inputs, fix a progression (n=a+Mt\) with (2^F\mid M\). Each of its first (F\) iterates is (c+st\) with (s\ge1\). The split (M=2^F3^j\) additionally fixes some of these iterates modulo powers of three. The baseline checks descent, the mod 9 preimage classes, one-step merging from a smaller odd predecessor, and Angeltveit's odd–even–even rule.

The extension tests chains of the two inverse maps (E(m)=2m\) and (O(m)=(2m-1)/3\). An odd inverse is legal on an entire progression (c+st\) when (c\equiv2\pmod3\) and (3\mid s\). If its final source is positive and strictly below (a\) at (t=0\), with slope at most (M\), it is smaller for every (t\ge0\). If a least positive counterexample existed in that progression, its trajectory would merge with the trajectory of a smaller positive integer and converge.

| Forward steps | Ternary exponent in modulus | Reverse limit | Classes after baseline | Classes after reverse search | Additional removal |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 16 | 0 | 9 | 1,371 | 1,364 | 0.51% |
| 18 | 2 | 9 | 23,286 | 23,016 | 1.16% |
| 20 | 2 | 9 | 81,321 | 79,531 | 2.20% |
| 24 | 0 | 9 | 178,305 | 173,959 | 2.44% |
| 24 | 2 | 16 | 891,521 | 865,416 | 2.93% |
| 24 | 4 | 9 | 8,023,681 | 7,654,153 | 4.61% |
| 25 | 4 | 0 | 14,973,256 | 14,973,256 | — |

At the largest reverse-sieve modulus, **178,304** exclusions come from upgrading the direct preimage rule to the already reported extra class (n\equiv10\pmod{81}\). Its six-step inverse chain is `EOEOOO` and gives (y=(64n-73)/81\). The other **191,224** exclusions are later merges, a 2.44% improvement over the baseline with that mod 81 rule. These exclusions equal the 4,346 additional purely dyadic classes, each contributing 44 surviving refinements modulo 81. The direct and later exclusions are counted separately by the earliest forward step at which an inverse witness exists. [Published discussion of mod 81 and path merging](https://arxiv.org/html/2602.10466v1#S2.SS2)

## High-integer trajectory check

For each of 250,456 fixed, hash-selected baseline survivor classes, the check takes the smallest representative at or above (2^{60}\), and repeats at (2^{71}\). It starts from the iterate after 24 steps and counts subsequent shortcut iterations to first strict descent below the starting integer. The extended sieve excludes 11,317 of those sampled classes. It would have avoided 164,221 of 4,440,051 tail iterations near (2^{60}\), and 162,482 of 4,447,575 near (2^{71}\). All sampled descents were observed within the exact 128-bit run. These are sampled workload counts, with no new full-interval convergence claim.

## Independent and formal checks

The first implementation explores legal inverse paths from each affine forward iterate. The second compiles each inverse word of length (h\) with (o\) odd inverse steps into ((2^h m-C)/3^o\). Its required residue modulo (3^o\) makes all intermediate divisions exact. Within each group of (h,o\) and residue, the largest (C\) gives the smallest source. The two implementations agree on the census totals. A separate Python breadth-first search on pairs of concrete anchors reproduces all the 16-step controls.

Lean 4.12 checks the seven additional purely dyadic classes found at forward horizon 16 and reverse horizon 9. For example, for every natural (t\), the source (8{,}679+46{,}656t\) is smaller than (12{,}191+65{,}536t\). The two trajectories have identical values after five and 15 steps, respectively. The Lean theorems exclude each class from containing a least counterexample. They use `propext` and `Quot.sound`, with no assumed Collatz theorem.

## Reproduction

The bundle contains the C++ searches, Python replay, Lean lemmas and census records. Use a C++20 compiler with 128-bit integer support and Lean 4.12.0. From the extracted archive run:

```sh
c++ -O3 -std=c++20 merging.cpp -o merging
./merging 24 4 9 > tree-replay.csv
./merging 24 4 9 table probe > table-replay.csv
./merging 25 4 0 > forward-replay.csv
cmp records/f24-k4-r9.csv tree-replay.csv
cmp records/probe-f24-k4-r9.csv table-replay.csv
cmp records/f25-k4-r0.csv forward-replay.csv
python replay.py 16 0 9 > small-replay.json
cmp records/replay-f16-k0-r9.json small-replay.json
python make_lean.py small-replay.json > MergeReplay.lean
cmp MergeCertificates.lean MergeReplay.lean
lean MergeReplay.lean
```
