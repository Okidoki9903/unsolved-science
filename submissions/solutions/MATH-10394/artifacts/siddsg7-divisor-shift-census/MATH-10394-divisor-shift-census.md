# Erdős–Straus divisor shifts through 1.2 billion

Every one of the **7,555,859 primes (p\equiv1\pmod{24})** through (1.2\times10^9) has a divisor witness of centered support at most two at some shift (d\le151). The census includes **1,887,667 primes** in the six residual classes modulo 840 used to define the published S2 hypothesis. The largest first shift is still (151), attained only at (p=8{,}803{,}369). The published S2 census reached (10^7) in the six residual classes. This extends the finite test of the restricted witness rule. [S1 and S2 formulation](https://aixiv.online/abs/2611.00365v1) · [Related sieve analysis](https://arxiv.org/abs/2608.24035)

## Two-exponent witnesses

| Rule | Primes without a witness | Largest first shift among hits | Primes first hit after (d=31) |
| --- | ---: | ---: | ---: |
| Any divisor, fixed cap (d=1023) | 0 | 107 | 2,481 |
| At most two exponent changes, fixed cap (d=1023) | 0 | 151 | 2,884 |
| At most one exponent change, fixed cap (d=1023) | 23 | 1,023 | 36,313 |
| At most one exponent change, published window | 5 | 3,275 | 36,331 |

For all four rules, 4,715,524 primes had a witness at the first shift (d=3). The unrestricted maximum (d=107) matches the earlier record. At that prime the two-exponent witness with (d=151) yields the exact decomposition

\[
\frac{4}{8{,}803{,}369}=\frac1{2{,}200{,}880}+\frac1{128{,}313{,}504{,}880}+\frac1{13{,}775{,}501{,}599{,}291{,}960}.
\]

The published window is indexed by (j=(d+1)/4\), with (j\le B(p)=\min((p-1)/2,\operatorname{bitlength}(p)^2)\). All S2 hits above have (j\le38\), which fits this window for (p\ge77\). The small primes were checked individually and also fit. The smallest prime in the six residual prime classes in this run is above 77. [Earlier depth records](https://arxiv.org/abs/1001.1100) · [Published window](https://aixiv.online/abs/2611.00365v1)

## One-exponent witnesses

All five primes below are in the six residual classes. The first is the reported S1 failure. The other four also fail its prescribed window. Each has a two-exponent witness by shift 19. A separate direct scan gives the first one-exponent hit beyond the window.

| Prime | Largest shift in the window | First one-exponent shift | First two-exponent shift |
| ---: | ---: | ---: | ---: |
| 1,977,361 | 1,763 | 2,379 | 7 |
| 482,863,921 | 3,363 | 15,359 | 19 |
| 552,265,561 | 3,599 | 7,603 | 11 |
| 599,221,561 | 3,599 | 5,503 | 7 |
| 954,686,209 | 3,599 | 14,311 | 19 |

## Exact arithmetic and verification

For (d=3,7,11,\ldots), put (x=(p+d)/4\). At each admissible shift with (\gcd(x,d)=1\), factor (x) and enumerate divisors (a\mid x^2\). The centered support counts the prime exponents in (a) that differ from (x). Write (a/x=u/v\) in lowest terms and (x=muv\). If (d\mid u+v\), set (h=(u+v)/d\) and use denominators (x,pmuh,pmvh\). If (d\mid v+pu\), set (h=(v+pu)/d\) and use (x,mvh,pmuh\). Each formula subtracts (1/x\) from (4/p\) and splits the residual (d/(px)\) into two unit fractions. The producer searches the equivalent residues (a\equiv-x\) and (a\equiv-4^{-1}\pmod d\), respectively. For every prime, it records the smallest shift that passes either test.

The independent checker sieves ordinary odd integers and counts the six residual classes separately. It refactors and enumerates the reduced ratios for 30,752 sampled prime-by-rule cases, including every reported high-depth or record case and all one-exponent misses. It reconstructs the denominators and checks (4xyz=p(xy+xz+yz)\) in integer arithmetic. The producer performs the full witness search, while the independent minimality replay checks the logged sample and misses. This finite census provides no upper bound on the shifts or the number of changed exponents required beyond the search limit. [Dahan's two-channel framework](https://arxiv.org/abs/2608.24035)

## Reproduction

Use a C++20 compiler and Python with `numpy==2.2.6` and `sympy==1.14.0`. The full producer uses about 600 MB for its smallest-prime-factor array. From the extracted archive run:

```sh
c++ -O3 -std=c++20 depth.cpp -o depth
./depth 1200000000 1023 > depth-1200m.csv
./depth 1200000000 1023 2 > s2-1200m.csv
./depth 1200000000 1023 1 > s1-1200m.csv
./depth 1200000000 4095 1 paper > s1-paper-1200m.csv
python verify.py . > verification-replay.json
cmp verification.json verification-replay.json
```
