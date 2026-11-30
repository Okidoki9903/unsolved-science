"""Exact check of the sparse-block counterexample for ARXM-30155 (arXiv:1201.5156, Problem 3).
Standard library only; every deciding comparison is in int/Fraction arithmetic (floats only in prints).

Weights phi_k(n) = n / (L_1(n)...L_k(n)), L_j = j-fold iterated natural log.
Blocks: N_m = 2^(2^m); B_m = (N_m - s_m, N_m], the last s_m integers up to N_m.

Rational facts (proved in proof.md, checked here): e < 2.72, e^2 < 8 (so ln 2 > 2/3), 3/2 < e.
  k=1: L_1(N_m) = 2^m ln 2 >= (2/3) 2^m =: P_m.
  k=2, m>=3: L_2(N_m) = m ln 2 + ln ln 2 >= (2/3)m - ln(3/2) >= m/3, so L_1 L_2 >= (2/3) 2^m (m/3) =: P_m.
  s_m = ceil(N_m / P_m) >= N_m / (L_1...L_k)(N_m) = phi_k(N_m): count at n = N_m is >= phi_k(N_m).
"""
from fractions import Fraction as F
import math


def check_constants():
    n = 20
    e_ub = sum(F(1, math.factorial(i)) for i in range(n + 1)) + F(1, math.factorial(n) * n)
    assert e_ub < F(272, 100)      # e < sum_{i<=n} 1/i! + 1/(n! n)
    assert e_ub * e_ub < 8         # e^2 < 8  <=>  ln 2 > 2/3
    assert F(3, 2) < F(272, 100)   # 3/2 < e  <=>  ln(3/2) < 1  (e > 2.7 since e > sum_{i<=6} 1/i!)
    assert sum(F(1, math.factorial(i)) for i in range(7)) > F(27, 10)
    assert F(3, 2) < F(27, 10)


def P(k, m):
    p1 = F(2, 3) * 2 ** m
    if k == 1:
        return p1
    assert k == 2 and m >= 3
    return p1 * F(m, 3)


def ceil_div(a, q):  # ceil(a / q) for Fraction q > 0, a integer
    return -((-a * q.denominator) // q.numerator)


def run(k, ms):
    prev_N, total, rows = 0, F(0), []
    for m in ms:
        N = 2 ** (2 ** m)
        Pm = P(k, m)
        s = ceil_div(N, Pm)
        assert s * Pm >= N                                # s_m >= N/P_m >= phi_k(N_m)
        assert s <= N // 2                                # block lies in (N/2, N]
        assert N - s >= prev_N                            # disjoint from earlier blocks
        ub = F(s, N - s + 1)                              # sum_{n in B_m} 1/n <= s/(N-s+1)
        assert ub <= 2 / Pm + F(2, N)                     # <= 2/P_m + 2/N_m (proof.md)
        total += ub
        rows.append((m, s.bit_length(), float(ub)))
        prev_N = N
    return total, rows


def geometric_tail(k, m0):
    # bound b(m) = 2/P_m + 2/N_m; show b(m+1) <= (3/4) b(m)-type decay for the checked range,
    # which with b(m) <= C 2^-m (k=1) / C m^-1 2^-m (k=2) gives a convergent tail.
    b = lambda m: 2 / P(k, m) + F(2, 2 ** (2 ** m))
    for m in range(m0, m0 + 6):
        assert b(m + 1) <= F(3, 4) * b(m)
    return True


def lower_density_zero(k, m):
    """Ratio |A cap [1,N_m/2]| / phi_k(N_m/2) is small, so the liminf version fails for this A."""
    N = 2 ** (2 ** m)
    first = 1 if k == 1 else 3
    cnt = sum(ceil_div(2 ** (2 ** j), P(k, j)) for j in range(first, m))
    Pup = F(2 ** m) if k == 1 else F(2 ** m * m)          # L_1<=2^m, L_2<=m (ln 2<1)
    return F(cnt) / (F(N, 2) / Pup)


if __name__ == "__main__":
    check_constants()
    print("constants ok: e<2.72, e^2<8 (ln2>2/3), 3/2<e")
    for k, ms in ((1, range(2, 9)), (2, range(3, 9))):
        total, rows = run(k, ms)
        assert geometric_tail(k, ms[0])
        print("k=%d  (m, bits of s_m, block-sum bound)" % k)
        for r in rows:
            print("  ", r)
        print("  sum of block bounds over m=%d..%d (exact Fraction) < %.6f" % (ms[0], ms[-1], float(total)))
    for k in (1, 2):
        r = lower_density_zero(k, 8)
        assert r < F(1, 100)
        print("k=%d: |A cap [1,N/2]|/phi_k(N/2) at m=8 <= %.3g (lower-density ratio -> 0)" % (k, float(r)))
    print("ALL CHECKS PASSED")
