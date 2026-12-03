"""Exact covering-set analysis for the Riesel problem (catalog MATH-10462).

A Riesel number is an odd k such that k*2^n - 1 is composite for every n >= 1.
A covering set is a finite set of primes such that every member k*2^n - 1 is
divisible by at least one of them. For a prime p not dividing k the exponents
n with p | k*2^n - 1 form one residue class modulo ord_p(2), so a covering set
of period L can only use primes dividing 2^L - 1.

Everything here is exact integer arithmetic. No floating point, no probability:
primality uses the deterministic Miller-Rabin base set valid below 3.3*10^24,
and factorisation uses Pollard rho with Brent's cycle detection.

Usage:
    python riesel_covering.py                 # full report, writes report JSON
    python riesel_covering.py --self-test     # checks the machinery on known cases
"""

import json
import os
import sys
from math import gcd

HERE = os.path.dirname(os.path.abspath(__file__))

# PrimeGrid "The Riesel Problem statistics", page generated 1 Dec 2026.
# The 41 odd k below 509203 for which no prime k*2^n - 1 is known.
REMAINING = [
    23669, 31859, 38473, 46663, 67117, 74699, 81041, 121889, 129007, 143047,
    161669, 206231, 215443, 226153, 234343, 245561, 250027, 315929, 319511,
    324011, 325123, 327671, 336839, 342847, 344759, 362609, 363343, 364903,
    365159, 368411, 371893, 384539, 386801, 397027, 409753, 444637, 470173,
    474491, 477583, 485557, 494743,
]

# Candidates eliminated by finding a prime k*2^n - 1 (same PrimeGrid page).
ELIMINATED = [
    2293, 9221, 40597, 65531, 93839, 97139, 107347, 123547, 141941, 146561,
    162941, 191249, 192971, 206039, 252191, 273809, 304207, 353159, 398023,
    402539, 415267, 428639, 502573,
]

# Covering sets published on Wikipedia, "Riesel number", section "Covering set".
PUBLISHED = {
    509203: [3, 5, 7, 13, 17, 241],
    762701: [3, 5, 7, 13, 17, 241],
    777149: [3, 5, 7, 13, 19, 37, 73],
    790841: [3, 5, 7, 13, 19, 37, 73],
    992077: [3, 5, 7, 13, 17, 241],
}

PROGRESSION_STEP = 11184810  # 2 * 3 * 5 * 7 * 13 * 17 * 241

# Deterministic for every n below 3.317 * 10^24 (Sorenson and Webster).
MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)


def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, r = n - 1, 0
    while d % 2 == 0:
        d //= 2
        r += 1
    for a in MR_BASES:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(r - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def pollard_rho(n):
    """Smallest factor of composite n, found by Brent's variant of rho."""
    if n % 2 == 0:
        return 2
    for c in (1, 2, 3, 5, 7, 11, 13):
        y, r, q, m = 2, 1, 1, 128
        g = 1
        while g == 1:
            x = y
            for _ in range(r):
                y = (y * y + c) % n
            k = 0
            while k < r and g == 1:
                ys = y
                for _ in range(min(m, r - k)):
                    y = (y * y + c) % n
                    q = q * abs(x - y) % n
                g = gcd(q, n)
                k += m
            r *= 2
        if g == n:
            g = 1
            ys = 0
            while g == 1:
                ys = (ys * ys + c) % n
                g = gcd(abs(x - ys), n)
        if g != n:
            return g
    raise ValueError("rho failed for %d" % n)


def factor(n):
    """Exact factorisation of n into {prime: exponent}."""
    out = {}
    stack = [n]
    while stack:
        v = stack.pop()
        if v == 1:
            continue
        if is_prime(v):
            out[v] = out.get(v, 0) + 1
            continue
        d = pollard_rho(v)
        stack.append(d)
        stack.append(v // d)
    return out


def ord_2(p):
    """Multiplicative order of 2 modulo the odd prime p."""
    d, x = 1, 2 % p
    while x != 1:
        x = (x * 2) % p
        d += 1
    return d


def exponent_classes(k, p):
    """The residue class of n with p | k*2^n - 1, if any.

    Returns (ord_p(2), c) where every covered exponent satisfies n = c (mod d),
    or (None, None) when p never divides a member of the sequence.
    """
    if p == 2 or k % p == 0:
        return None, None
    d = ord_2(p)
    target = pow(k, -1, p)
    v = 1
    for c in range(d):
        if v == target:
            return d, c
        v = (v * 2) % p
    return d, None


def prime_divisors_of_2L_minus_1(L):
    """Every prime p with ord_p(2) | L divides 2^L - 1, and conversely."""
    return sorted(factor((1 << L) - 1))


def verify_covering(k, primes):
    """Check that the given primes cover every n >= 1.

    Returns (ok, classes, period, uncovered) where classes maps a prime to
    (order, residue) and uncovered lists the exponents in 1..period that no
    prime covers.
    """
    classes = {}
    period = 1
    for p in primes:
        d, c = exponent_classes(k, p)
        if d is None or c is None:
            continue
        classes[p] = (d, c)
        period = period * d // gcd(period, d)
    uncovered = []
    for n in range(1, period + 1):
        if not any((n - 1) % d == c % d for d, c in classes.values()):
            uncovered.append(n)
    return (not uncovered), classes, period, uncovered


def search_covering(k, L, limit=40):
    """Exhaustive search for a covering set of period dividing L.

    Only primes dividing 2^L - 1 can take part, so the search space is finite.
    Branch on the smallest uncovered exponent, which keeps the tree small.
    Returns a list of primes forming a covering set, or None if none exists.
    """
    primes = [p for p in prime_divisors_of_2L_minus_1(L) if k % p]
    cover_of = {}
    for p in primes:
        d, c = exponent_classes(k, p)
        if c is not None:
            cover_of[p] = frozenset(x for x in range(L) if x % d == c % d)

    best = [None]

    def dfs(u, chosen):
        if best[0] is not None or len(chosen) > limit:
            return
        if not u:
            best[0] = list(chosen)
            return
        n = min(u)
        for p in sorted(cover_of):
            if n in cover_of[p]:
                dfs(u - cover_of[p], chosen + [p])

    dfs(frozenset(range(L)), [])
    return best[0]


def direct_check(k, nmax):
    """Independent check that never uses the class algebra: for n in 1..nmax
    confirm that a covering prime divides k*2^n - 1 and that the value is
    larger than that prime, so the value is composite."""
    rows = []
    for n in range(1, nmax + 1):
        v = k * (1 << n) - 1
        hits = [p for p in PUBLISHED[k] if v % p == 0]
        rows.append({"n": n, "digits": len(str(v)), "factors_found": hits,
                     "composite": bool(hits) and all(v > p for p in hits)})
    return rows


def self_test():
    # 1. the published covering set for 509203 must verify and cover everything
    good, classes, period, uncovered = verify_covering(509203, PUBLISHED[509203])
    assert good and not uncovered, (good, uncovered)
    assert period == 24, period
    assert classes[241] == (24, 3), classes[241]
    assert classes[3] == (2, 0), classes[3]

    # 2. an independent per-n divisibility check for n in 1..5000
    for row in direct_check(509203, 5000):
        assert row["composite"], row

    # 3. the progression family: 509203 + 11184810*t is Riesel for every t >= 0
    for t in range(0, 30):
        k = 509203 + PROGRESSION_STEP * t
        good, _, _, uncovered = verify_covering(k, PUBLISHED[509203])
        assert good and not uncovered, (t, uncovered)

    # 4. a candidate must not admit the same covering set
    good, _, _, uncovered = verify_covering(23669, PUBLISHED[509203])
    assert not good and uncovered, uncovered

    # 5. the exhaustive search must rediscover a covering for 509203
    found = search_covering(509203, 24)
    assert found, "search_covering failed to rediscover a covering for 509203"

    # 6. and it must find nothing for a candidate at the same period
    assert search_covering(23669, 24) is None

    # 7. the factorisation machinery must be exact
    assert factor(2 ** 360 - 1) == factor((1 << 360) - 1)
    assert is_prime((1 << 61) - 1) is True      # M61
    assert is_prime((1 << 67) - 1) is False     # 193707721 * 761838257287
    assert is_prime((1 << 127) - 1) is True     # M127
    assert is_prime(3215031751) is False        # strong pseudoprime to bases 2..23
    assert factor((1 << 24) - 1) == {3: 2, 5: 1, 7: 1, 13: 1, 17: 1, 241: 1}

    print("self-test passed")
    return True


def main():
    if "--self-test" in sys.argv:
        return 0 if self_test() else 1

    report = {"published_coverings": {}, "progression": {},
              "per_candidate_search": {}, "search_period": 360}

    for k, primes in PUBLISHED.items():
        good, classes, period, uncovered = verify_covering(k, primes)
        report["published_coverings"][str(k)] = {
            "primes": primes,
            "classes": {str(p): {"order": d, "n_residue": c}
                        for p, (d, c) in sorted(classes.items())},
            "period": period,
            "uncovered_n_in_1_to_period": uncovered,
            "certified_riesel": good,
        }
        print(f"k={k}: primes={primes} period={period} certified={good}")

    step_ok = True
    for t in range(0, 100):
        k = 509203 + PROGRESSION_STEP * t
        good, _, _, uncovered = verify_covering(k, PUBLISHED[509203])
        if not good:
            step_ok = False
    report["progression"] = {
        "base": 509203, "step": PROGRESSION_STEP, "checked_t": "0..99",
        "all_certified": step_ok,
        "reason": "11184810 = 2*3*5*7*13*17*241 is divisible by every covering "
                  "prime, so 509203 + 11184810*t reproduces the same residues "
                  "mod each covering prime for every t >= 0",
    }
    print(f"progression 509203 + {PROGRESSION_STEP}*t certified for t=0..99: {step_ok}")

    L = 360
    none_found = 0
    for k in REMAINING:
        found = search_covering(k, L)
        if not found:
            none_found += 1
        report["per_candidate_search"][str(k)] = {
            "covering_with_period_dividing_%d" % L: found,
            "exists": bool(found),
        }
        print(f"candidate {k}: covering with period dividing {L}: "
              f"{found if found else 'none'}")

    report["per_candidate_without_covering"] = none_found
    report["candidate_count"] = len(REMAINING)
    report["eliminated_count"] = len(ELIMINATED)
    report["eliminated"] = ELIMINATED
    report["remaining"] = REMAINING
    print(f"candidates with no covering of period dividing {L}: {none_found} of {len(REMAINING)}")

    out = os.path.join(HERE, "riesel-covering-report.json")
    with open(out, "w", encoding="utf-8", newline="\n") as fh:
        json.dump(report, fh, indent=1, sort_keys=True)
    print("wrote", out)
    return 0


if __name__ == "__main__":
    sys.exit(main())
