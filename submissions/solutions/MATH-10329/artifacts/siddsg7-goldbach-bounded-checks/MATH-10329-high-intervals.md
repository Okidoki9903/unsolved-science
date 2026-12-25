# MATH-10329.M1 · Goldbach checks in three high integer intervals

Every even integer in three declared windows of 20 million consecutive even values had a Goldbach partition. The highest window ends at \(2^{64}-2\), the largest even unsigned 64-bit integer. The table gives the smallest usable first prime \(p(n)\) for each input, summarized across each window. [Goldbach catalog problem](https://unsolvedscience.org/problems/#MATH-10329) · [Oliveira e Silva, Herzog and Pardi](https://doi.org/10.1090/S0025-5718-2013-02787-1)

| First even | Last even | Median \(p(n)\) | 99th percentile | Largest \(p(n)\) |
|---:|---:|---:|---:|---:|
| 9,000,000,000,000,000,000 | 9,000,000,000,039,999,998 | 53 | 647 | 3,547 |
| 15,000,000,000,000,000,000 | 15,000,000,000,039,999,998 | 53 | 659 | 3,511 |
| 18,446,744,073,669,551,616 | 18,446,744,073,709,551,614 | 59 | 661 | 3,331 |

The largest minimum in the selected windows occurs at **9,000,000,000,038,834,258 = 3,547 + 9,000,000,000,038,830,711**. As a positive control, the same program recovered the published minimum of **9,781** for **3,325,581,707,333,960,528** within a 20,001-value window around that integer. These are local checks. The intervals between the windows remain outside this calculation. [Published minimal Goldbach partitions](https://doi.org/10.1090/S0025-5718-2013-02787-1) · [Separate continuous verification project near \(4\times10^{18}\)](https://goldbach.net01.io/)

## Exact method

A sieve of Eratosthenes generates the small prime candidates up to 20,000 and prefilters composites in the relevant interval of odd complements. The primality test on the remaining odd values uses strong probable-prime tests to the first 12 prime bases. Sorenson and Webster proved that the smallest composite passing those tests exceeds \(2^{64}\). Products in modular arithmetic use unsigned 128-bit intermediates. Ascending prime order makes the first match the minimum. An independently implemented SymPy check confirmed the reported minimum and partition for **59,536** logged inputs in the high windows, including all in-window records. The archive includes the histograms, sample and record witnesses, and exact endpoints. [Deterministic primality range](https://doi.org/10.1090/mcom/3134)

## Reproduce

Use a C++20 compiler with unsigned 128-bit support. The independent check uses Python 3.12 and SymPy 1.14.0.

```sh
c++ -O3 -std=c++20 interval.cpp -o interval
./interval 9000000000000000000 20000000 > wide-9e18.csv
./interval 15000000000000000000 20000000 > wide-15e18.csv
./interval 18446744073669551616 20000000 > wide-u64-top.csv
./interval 3325581707333940528 20001 > interval-published-control.csv
python check_intervals.py replay.json wide-9e18.csv wide-15e18.csv wide-u64-top.csv interval-published-control.csv
```
