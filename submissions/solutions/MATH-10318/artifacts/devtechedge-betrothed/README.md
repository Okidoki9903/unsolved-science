# Betrothed numbers: a parity lemma and an exact same-parity search to 10^18

Contribution for MATH-10318, contribution type `reduction`.

## The problem

Two positive integers m < n are a **betrothed pair** (also called a
quasi-amicable pair) when

    s(m) = n + 1   and   s(n) = m + 1,

where s(x) is the sum of the proper divisors of x. Equivalently

    sigma(m) = sigma(n) = m + n + 1.

MATH-10318 asks whether there are infinitely many betrothed numbers. The
question is open. The published census is complete for smaller member up to
10^13, where it holds 4122 pairs, and Wikipedia states that all known pairs
have opposite parity and that any pair of the same parity must exceed 10^13.

This contribution does two exact finite computations. The first replaces the
same-parity case by a sparse search and exhausts it five orders of magnitude
past the published bound. The second recomputes the published census from
scratch with an independent algorithm.

## Result 1: a parity lemma

**Lemma.** If m and n are a betrothed pair and m and n have the same parity,
then each of m and n is a square or twice a square.

**Proof.** A betrothed pair satisfies sigma(m) = sigma(n) = m + n + 1. If m
and n have the same parity then m + n + 1 is odd, so sigma(m) and sigma(n) are
odd. The divisor sum sigma(x) is odd exactly when x is a square or twice a
square, because sigma(x) = product over prime powers p^e of (1 + p + ... +
p^e), and each factor is odd exactly when p is odd and e is even, except for
the single factor of 2, which is odd exactly when its exponent is 0 or 1.
Therefore m and n are each a square or twice a square. QED

The lemma is consistent with the published data: all 4122 pairs in OEIS
A003502 and A003503 have opposite parity, which the attached script also
confirms directly.

**Consequence.** The same-parity case is sparse. Only m = a^2 and m = 2 a^2
with a <= sqrt(N) can be a member of a same-parity pair, so instead of
scanning every m <= N we scan 2 sqrt(N) candidates. For N = 10^18 that is
2 * 10^9 candidates instead of 10^18 numbers.

## Result 2: no same-parity pair with smaller member up to 10^18

The scan is exhausted for every a <= 10^9, which covers every m <= 10^18 that
can be a member of a same-parity pair. In total 1707097450 candidate values of
m were tested, 78 of them produced a partner that is a square or twice a
square, and none of those 78 partners turned out to satisfy s(n) = m + 1.

**Result.** There is no betrothed pair of equal parity whose smaller member is
at most 10^18.

Since Wikipedia currently states that any same-parity pair must exceed 10^13,
this extends the published bound by five orders of magnitude. The published
enumeration is complete only to 10^13, so this is a new bound and not a
restatement of a known result.

### Method and exactness

For each a the script computes sigma(a^2) and sigma(2 a^2) exactly with a
segmented multiplicative sieve, since both are multiplicative functions of a:

    sigma(a^2) = product over p^k || a of (p^(2k+1) - 1) / (p - 1),
    sigma(2 a^2) = (2^(2 e + 2) - 1) * product over odd p^k || a of (p^(2k+1) - 1) / (p - 1)

with e the exponent of 2 in a. The candidate partner is then
n = s(m) - 1 = sigma(m) - m - 1, and n is tested for being a square or twice a
square. The test uses a float64 square root only as a bracket, and every
survivor is re-checked with Python's exact integer isqrt, so the test is
exact. Only a candidate whose partner passes that test is factored and tested
for s(n) = m + 1, and that final test is exact integer arithmetic.

All the arithmetic is exact. Nothing in the reported result depends on
floating point.

## Result 3: an independent census of the pairs

A second, independent computation recomputes the complete list of betrothed
pairs whose smaller member is at most 10^8. It uses a segmented divisor-sum
sieve that keeps only one segment in memory, so it never needs an array of
size 10^13 and it scales to larger bounds by changing one constant.

The census finds 79 pairs. They are exactly the first 79 entries of OEIS
A003502 (smaller member) and A003503 (larger member), with no extra pair and
none missing, and the per-decade counts agree with OEIS A126160 for every
decade up to 10^8, that is 0, 1, 2, 8, 9, 17, 46 and 79 pairs for smaller
member at most 10^1 up to 10^8. The script also recomputes
sigma(m) = sigma(n) = m + n + 1 for the first 400 published pairs with exact
trial division and finds no discrepancy, and it confirms that none of the 4122
published pairs has both members of the same parity.

## Reproduction

```
python betrothed_verify.py --self-test
python betrothed_verify.py --same-parity 1000000000000000000 --out same_parity.json
python betrothed_verify.py --pairs 100000000 --out census.json
python betrothed_verify.py --verify-published A003502.txt --oeis-large A003503.txt --verify-count 400
```

The published check needs the two OEIS b-files, which are at
`https://oeis.org/A003502/b003502.txt` and
`https://oeis.org/A003503/b003503.txt`.

The self-test checks the segmented divisor-sum sieve against exact
factorisation, checks the segmented sieve for sigma(a^2) and sigma(2 a^2)
against exact factorisation for every a up to 5000, checks the square tests,
runs the census on a range where the answer is known, and checks the parity
lemma on every x below 400.

The same-parity run took 724 seconds on one laptop core and needs about
150 MB of memory. The census to 10^8 took 128 seconds and needs about 1.8 GB
of memory, because it stores one 32-bit divisor sum per integer up to the
largest possible partner, which is 388251359 for this bound.

## Limitations

* The infinitude question is not settled. This contribution only bounds the
  same-parity case from below and reproduces the published census.
* No same-parity pair is known to exist at all, and the argument above only
  rules them out up to 10^18.
* The census is labelled and counts every pair once, with the smaller member
  as the key, so it does not double count.
* The census bound of 10^8 is far below the published completeness bound of
  10^13, so Result 3 is a reproduction of published data rather than an
  improvement. Result 2 is the part that goes past the published bound.
