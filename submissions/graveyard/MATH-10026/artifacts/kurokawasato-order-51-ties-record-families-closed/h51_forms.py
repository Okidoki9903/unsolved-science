"""Exact arithmetic for order-51 Gram targets: integer determinant, squarefree parts, Hilbert symbols and the
Hasse-Minkowski test for rational congruence to the identity. A Gram matrix G = A A^T of a square sign matrix must
have a square determinant and be rationally congruent to I; both are checked here."""
import math, random
from fractions import Fraction


def bareiss(M):
    M = [list(map(int, r)) for r in M]
    n, sign, prev = len(M), 1, 1
    for k in range(n - 1):
        if M[k][k] == 0:
            p = next((r for r in range(k + 1, n) if M[r][k]), None)
            if p is None:
                return 0
            M[k], M[p], sign = M[p], M[k], -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) // prev
        prev = M[k][k]
    return sign * M[-1][-1]


def is_square(x):
    return x >= 0 and math.isqrt(x) ** 2 == x


def _is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, r = n - 1, 0
    while d % 2 == 0:
        d, r = d // 2, r + 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(r - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def _rho(n):
    if n % 2 == 0:
        return 2
    while True:
        c, x = random.randrange(1, n), random.randrange(2, n)
        y, d = x, 1
        while d == 1:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            d = math.gcd(abs(x - y), n)
        if d != n:
            return d


def factorint(n):
    out = {}
    def rec(n):
        if n == 1:
            return
        if _is_prime(n):
            out[n] = out.get(n, 0) + 1
            return
        for p in range(2, 1000):
            if n % p == 0:
                out[p] = out.get(p, 0) + 1
                return rec(n // p)
        d = _rho(n)
        rec(d)
        rec(n // d)
    rec(n)
    return out


def sqfree(x):
    """Squarefree integer in the square class of a nonzero rational."""
    x = Fraction(x)
    num = x.numerator * x.denominator
    out = -1 if num < 0 else 1
    for q, e in factorint(abs(num)).items():
        if e % 2:
            out *= q
    return out


def hilbert(a, b, p):
    def split(x):
        v = 0
        while x % p == 0:
            x, v = x // p, v + 1
        return v, x
    va, ua = split(a)
    vb, ub = split(b)
    if p == 2:
        eps = lambda u: ((u - 1) // 2) % 2
        om = lambda u: ((u * u - 1) // 8) % 2
        return -1 if (eps(ua) * eps(ub) + va * om(ub) + vb * om(ua)) % 2 else 1
    leg = lambda u: pow(u % p, (p - 1) // 2, p) == 1
    s = (-1) ** (va * vb * ((p - 1) // 2))
    return s * (1 if va % 2 == 0 or leg(ub) else -1) * (1 if vb % 2 == 0 or leg(ua) else -1)


def congruent_to_identity(diag):
    """Hasse-Minkowski for a positive definite rational form given in diagonal form: True iff it is rationally
    congruent to I (square determinant and every Hasse invariant equal to 1); else the first failing prime."""
    d = [sqfree(x) for x in diag]
    if not is_square(abs(math.prod(d))) or math.prod(d) < 0:
        return False, 0
    primes = {2}
    for x in d:
        primes |= set(factorint(abs(x)))
    for q in sorted(primes):
        h = 1
        for i in range(len(d)):
            for j in range(i + 1, len(d)):
                h *= hilbert(d[i], d[j], q)
        if h != 1:
            return False, q
    return True, None


def ldl_diagonal(G):
    n = len(G)
    A = [[Fraction(v) for v in row] for row in G]
    d = []
    for k in range(n):
        piv = A[k][k]
        if piv == 0:
            return None
        d.append(piv)
        for i in range(k + 1, n):
            f = A[i][k] / piv
            if f:
                for j in range(k, n):
                    A[i][j] -= f * A[k][j]
    return d


def gram_test(G):
    """(log10 sqrt det, det is a square, rationally congruent to I) for an integer Gram matrix."""
    d = ldl_diagonal(G)
    if d is None or min(d) <= 0:
        return None
    det = math.prod(d)
    ok, _ = congruent_to_identity(d)
    return math.log10(det) / 2, det.denominator == 1 and is_square(det.numerator), ok
