"""Reduction of the converse of Wolstenholme's theorem (catalog MATH-10424).

Jones' Conjecture asks: for n >= 5, does C(2n-1, n-1) = 1 (mod n^3) force n to be
prime? Write b_n = C(2n-1, n-1). This module enumerates every composite n with
n | b_n - 1, that is every n that could possibly violate the conjecture, and
tests the n^3 condition on each of them exactly.

Structure used, each fact checked by --self-test:

* b_n is odd exactly when n is a power of 2, and v_2(b_{2^j} - 1) = 1, so an
  even n never satisfies n^3 | b_n - 1.
* For a prime p >= 5 and every a >= 1, v_p(b_{p^a} - 1) = 3, so a prime power
  n = p^a with a >= 2 never satisfies n^3 | b_n - 1 because 3 < 3a.
* Stripping the p-part: for n = p^a * t with p not dividing t,
  b_n = b_t (mod p^3) for p >= 5.
* Therefore a counterexample must be an odd composite with at least two
  distinct prime factors, and it is enough to look at the largest prime factor:
  if P^a is the largest prime power dividing n and t = n / P^a, then P | b_t - 1
  is necessary, which turns the search into one scan of t per prime.

Everything is exact integer arithmetic. No floating point, no probability.

Usage:
    python jones_reduction.py --bound 1000000
    python jones_reduction.py --self-test
"""

import json
import os
import sys
from math import comb

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))


# ---------------------------------------------------------------- arithmetic

def vp_factorial(m, p):
    """v_p(m!) by Legendre's formula."""
    s = 0
    while m:
        m //= p
        s += m
    return s


def b_mod_p_power(n, p, L):
    """C(2n-1, n-1) modulo p^L, exactly, in O(n) modular operations.

    Uses the p-free part of a factorial: with G(x) = prod of the i <= x that are
    not divisible by p, the p-free part of m! is the product of G(m), G(m//p),
    G(m//p^2), ...
    """
    if n <= 0:
        return 1 % (p ** L)
    V = vp_factorial(2 * n - 1, p) - vp_factorial(n - 1, p) - vp_factorial(n, p)
    if V >= L:
        return 0
    K = L - V
    mod = p ** K

    def G(x):
        r = 1
        q, rest = divmod(x, p)
        for t in range(q):
            base = t * p
            for j in range(1, p):
                r = r * (base + j) % mod
        base = q * p
        for j in range(1, rest + 1):
            r = r * (base + j) % mod
        return r

    def U(m):
        res = 1
        while m:
            res = res * G(m) % mod
            m //= p
        return res

    u1 = U(2 * n - 1)
    u2 = U(n - 1)
    u3 = U(n)
    inv = pow(u2 * u3 % mod, -1, mod)
    return (p ** V) * (u1 * inv % mod) % (p ** L)


def vp_of_b_minus_1(n, p, cap=8):
    """The exact exponent of p in b_n - 1, or cap if it is at least cap.

    For n = p^a * t with t > 1 the strip relation gives b_n = b_t (mod p^3).
    If the valuation at t is below 3 the two valuations agree, and the cheap
    value at t is exact. If it reaches 3 the relation says only that the
    valuation at n is at least 3, so b_n itself is computed.
    """
    p = int(p)
    n = int(n)
    t = n
    while t % p == 0:
        t //= p
    if t > 1 and p >= 5:
        for L in (1, 2, 3):
            val = (b_mod_p_power(t, p, L) - 1) % (p ** L)
            if val:
                v = 0
                while val % p == 0:
                    val //= p
                    v += 1
                if v < 3:
                    return v
                break
    elif t > 1 and p == 3:
        # Babbage's congruence holds mod p^2 for every prime p >= 3
        for L in (1, 2):
            val = (b_mod_p_power(t, p, L) - 1) % (p ** L)
            if val:
                v = 0
                while val % p == 0:
                    val //= p
                    v += 1
                if v < 2:
                    return v
                break
    for L in range(1, cap + 1):
        val = (b_mod_p_power(n, p, L) - 1) % (p ** L)
        if val:
            v = 0
            while val % p == 0:
                val //= p
                v += 1
            return v
    return cap


def factor_small(n):
    """Exact factorisation of n by trial division."""
    out = {}
    d = 2
    while d * d <= n and n > 1:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def primes_upto(n):
    """All primes <= n by a sieve, returned as a numpy array."""
    if n < 2:
        return np.zeros(0, dtype=np.int64)
    s = np.ones(n + 1, dtype=np.uint8)
    s[0:2] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i:: i] = 0
    return np.nonzero(s)[0].astype(np.int64)


def prime_stream(limit, segment=4_000_000):
    """Yield the primes <= limit in blocks, so memory stays bounded.

    Each block is sieved with numpy, which keeps a bound of 10^10 practical.
    """
    if limit < 2:
        return
    base = primes_upto(int(limit ** 0.5) + 1)
    lo = 2
    while lo <= limit:
        hi = min(lo + segment - 1, limit)
        s = np.ones(hi - lo + 1, dtype=np.uint8)
        for p in base:
            if p * p > hi:
                break
            start = max(p * p, ((lo + int(p) - 1) // int(p)) * int(p))
            s[start - lo:: int(p)] = 0
        idx = np.nonzero(s)[0]
        if idx.size:
            yield idx.astype(np.int64) + lo
        lo = hi + 1


def b_mod_p_table(P, K):
    """The t in 1..K with C(2t-1, t-1) = 1 (mod P), t not divisible by P.

    Uses b_1 = 1 and b_{t+1} = b_t * 2(2t+1) / (t+1).
    """
    if K < 1:
        return []
    inv = [0] * (K + 2)
    inv[1] = 1
    for i in range(2, K + 2):
        inv[i] = P - (P // i) * inv[P % i] % P
    hits = []
    b = 1
    for t in range(1, K + 1):
        if b == 1 and t % P:
            hits.append(t)
        b = b * (4 * t + 2) % P * inv[t + 1] % P
    return hits


# ------------------------------------------------------------------ the check

def binom_mod(a, b, p):
    """C(a, b) mod p for 0 <= b <= a < p."""
    if b > a:
        return 0
    b = min(b, a - b)
    num = den = 1
    for i in range(b):
        num = num * (a - i) % p
        den = den * (i + 1) % p
    return num * pow(den, p - 2, p) % p


def b_mod_p_lucas(m, p):
    """C(2m-1, m-1) mod p for any m, by Lucas' theorem. O(log_p m)."""
    if m == 0:
        return 1
    top, bot = 2 * m - 1, m - 1
    res = 1
    while bot:
        a, b = top % p, bot % p
        if b > a:
            return 0
        res = res * binom_mod(a, b, p) % p
        top //= p
        bot //= p
    return res


def classify(n):
    """Classify a composite n against the Jones condition.

    Returns a dict with the per-prime valuations of b_n - 1, whether n divides
    b_n - 1 at all (the candidate condition) and whether n^3 divides b_n - 1.
    The cheap test modulo each prime runs first, so a candidate that fails is
    rejected without any expensive arithmetic.
    """
    fac = factor_small(n)
    info = {"n": n, "factors": {str(p): a for p, a in fac.items()}, "valuations": {}}
    for p, a in fac.items():
        t = n
        while t % p == 0:
            t //= p
        if p == 2:
            info["valuations"]["2"] = 1 if n & (n - 1) == 0 else 0
            continue
        if b_mod_p_lucas(t, p) != 1:
            info["valuations"][str(p)] = 0
            info["rejected_at"] = p
            info["candidate"] = False
            info["jones_violation"] = False
            return info
    candidate = True
    jones = True
    for p, a in fac.items():
        if p == 2:
            v = info["valuations"]["2"]
        else:
            v = vp_of_b_minus_1(n, p, cap=3 * a + 1)
        info["valuations"][str(p)] = v
        if v < a:
            candidate = False
        if v < 3 * a:
            jones = False
    info["candidate"] = candidate
    info["jones_violation"] = candidate and jones
    return info


def enumerate_candidates(X, verbose=True):
    """Every composite n <= X with n | b_n - 1, with the exact verdicts.

    Returns (prime_power_count, exotic_list). Prime powers p^a with a >= 2 are
    counted but not listed, since v_p(b_{p^a} - 1) = 3 rules them out for the
    conjecture by the self-test.
    """
    exotic = []
    prime_power_count = 0
    limit = X // 2
    scanned = 0
    for block in prime_stream(limit):
        for P in block:
            P = int(P)
            if P == 2:
                continue
            # odd prime powers with exponent at least 2 are composite candidates
            q = P * P
            while q <= X:
                prime_power_count += 1
                q *= P
            K = min(P - 1, X // P)
            if K < 2:
                scanned += 1
                continue
            for t in b_mod_p_table(P, K):
                if t == 1:
                    continue
                Ppow = P
                while Ppow * t <= X:
                    n = Ppow * t
                    info = classify(n)
                    if info["candidate"]:
                        exotic.append(info)
                    Ppow *= P
            scanned += 1
        if verbose:
            print("  ... %d primes scanned, %d exotic candidates" % (scanned, len(exotic)),
                  flush=True)
    return prime_power_count, exotic


# ------------------------------------------------------------------ self test

def self_test():
    ok = True

    # 1. b_n is odd exactly when n is a power of 2
    for n in range(1, 200):
        assert (comb(2 * n - 1, n - 1) % 2 == 1) == (n & (n - 1) == 0), n

    # 2. v_2(b_{2^j} - 1) = 1
    for j in range(1, 8):
        n = 2 ** j
        x = comb(2 * n - 1, n - 1) - 1
        v = 0
        while x % 2 == 0:
            x //= 2
            v += 1
        assert v == 1, (n, v)

    # 3. v_p(b_{p^a} - 1) = 3 for primes p >= 5 and small a
    for p in (5, 7, 11, 13, 17, 19):
        for a in (1, 2, 3):
            n = p ** a
            if n > 3000:
                continue
            x = comb(2 * n - 1, n - 1) - 1
            v = 0
            while x % p == 0:
                x //= p
                v += 1
            assert v == 3, (p, a, v)

    # 3b. the same fact over a wider prime range, using the exact p-adic routine
    for p in primes_upto(300):
        if p < 5:
            continue
        for a in (1, 2):
            n = int(p) ** a
            assert vp_of_b_minus_1(n, int(p), cap=8) == 3, (p, a)
    for p in primes_upto(60):
        if p < 5:
            continue
        for a in (3, 4):
            n = int(p) ** a
            if n > 60000:
                continue
            assert vp_of_b_minus_1(n, int(p), cap=8) == 3, (p, a)

    # 4. the strip relation b_{p^a t} = b_t (mod p^3)
    for p in (5, 7, 11, 13):
        for t in range(1, 9):
            if t % p == 0:
                continue
            for a in (1, 2, 3):
                n = p ** a * t
                if n > 3000:
                    continue
                assert comb(2 * n - 1, n - 1) % p ** 3 == comb(2 * t - 1, t - 1) % p ** 3, (p, t, a)

    # 5. b_mod_p_power agrees with the direct computation
    for p in (5, 7, 11):
        for n in range(1, 60):
            for L in (1, 2, 3):
                assert b_mod_p_power(n, p, L) == comb(2 * n - 1, n - 1) % p ** L, (p, n, L)

    # 6. the per-prime scan finds the same solutions as a direct computation
    for P in (7, 11, 13, 17, 19, 23, 29, 31, 37, 41):
        K = P - 1
        scan = set(b_mod_p_table(P, K))
        direct = {t for t in range(1, K + 1)
                  if comb(2 * t - 1, t - 1) % P == 1 and t % P}
        assert scan == direct, (P, sorted(scan), sorted(direct))

    # 7. the classification agrees with the direct computation on small n
    for n in range(4, 400):
        if n % 2 == 0:
            continue
        b = comb(2 * n - 1, n - 1)
        info = classify(n)
        fac = factor_small(n)
        direct = {}
        for p, a in fac.items():
            x = b - 1
            v = 0
            while x % p == 0:
                x //= p
                v += 1
            direct[str(p)] = v
        if not info["candidate"]:
            if "rejected_at" in info:
                pp = str(info["rejected_at"])
                assert direct[pp] == 0, (n, pp, direct[pp])
            else:
                bad = [pp for pp, a in fac.items() if direct[str(pp)] < a]
                assert bad, (n, info)
            continue
        for p, a in fac.items():
            assert info["valuations"][str(p)] == direct[str(p)], (n, p, info["valuations"][str(p)], direct[str(p)])
        assert info["jones_violation"] == all(direct[str(p)] >= 3 * a for p, a in fac.items()), n

    # 8. the two published exotic candidates behave as stated
    for n in (27173, 2001341):
        info = classify(n)
        assert info["candidate"] and not info["jones_violation"], (n, info)

    print("self-test passed")
    return ok


def main():
    if "--self-test" in sys.argv:
        return 0 if self_test() else 1

    X = 10 ** 6
    if "--bound" in sys.argv:
        X = int(sys.argv[sys.argv.index("--bound") + 1])
    print("enumerating composite candidates n <= %d" % X, flush=True)
    prime_power_count, exotic = enumerate_candidates(X)
    report = {
        "bound": X,
        "odd_prime_power_count": prime_power_count,
        "exotic_count": len(exotic),
        "exotic": exotic,
        "jones_violations": [e["n"] for e in exotic if e["jones_violation"]],
    }
    out = os.path.join(HERE, "jones-reduction-%d.json" % X)
    with open(out, "w", encoding="utf-8", newline="\n") as fh:
        json.dump(report, fh, indent=1, sort_keys=True)
    print("odd prime powers p^a (a >= 2): %d" % prime_power_count)
    print("exotic candidates: %d -> %s" % (len(exotic), [e["n"] for e in exotic]))
    print("Jones violations: %s" % report["jones_violations"])
    print("wrote", out)
    return 0


if __name__ == "__main__":
    sys.exit(main())
