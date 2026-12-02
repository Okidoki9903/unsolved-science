"""Smarandache Problem 27: R_m(k) = prod_{n=1}^m (p_n + k)/(p_n - k), exact rational arithmetic.
Lists, for each k <= K, the m <= M with R_m(k) an integer (m stops at the first p_n = k, where R is undefined).
Standard library only."""
import sys
from fractions import Fraction
K, M = int(sys.argv[1]), int(sys.argv[2])
primes, c = [], 2
while len(primes) < M:
    if all(c % q for q in primes if q * q <= c):
        primes.append(c)
    c += 1
for k in range(1, K + 1):
    r, hits, undefined_at = Fraction(1), [], None
    for m, p in enumerate(primes, 1):
        if p == k:
            undefined_at = m
            break
        r *= Fraction(p + k, p - k)
        if r.denominator == 1:
            hits.append(m)
    tag = 'k=2 mod 8, k>=10 (theorem: no integer R_m)' if k % 8 == 2 and k >= 10 else ''
    print('k=%d integer R_m at m=%s%s %s' % (k, hits, ' (undefined from m=%d)' % undefined_at if undefined_at else '', tag))
