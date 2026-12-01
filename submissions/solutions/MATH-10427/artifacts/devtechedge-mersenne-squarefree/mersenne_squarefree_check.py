#!/usr/bin/env python3
"""
mersenne_squarefree_check.py - exact verification for MATH-10427.

Question (Wikipedia, List of unsolved problems in mathematics, Prime numbers):
    "Are all Mersenne numbers of prime index square-free?"

This script verifies, with exact integer arithmetic only:

  T1. For prime p, if q^2 | 2^p - 1 for a prime q, then ord_q(2) = p and q is a
      base-2 Wieferich prime.  (Checked here as: for every prime p <= P and every
      prime q <= isqrt(2^p - 1), q^2 does not divide 2^p - 1; the implication is
      then vacuously confirmed on this range, and each q that would trigger it is
      additionally tested.)

  T2. The base-2 Wieferich primes q <= W are exactly reported, and the
      multiplicative order of 2 modulo q and modulo q^2 is computed for each.

  T3. Neither ord_q(2) for the known Wieferich primes is prime, so neither can be
      a prime index p with q^2 | 2^p - 1.

No floating point is used anywhere.  Run:  python mersenne_squarefree_check.py
"""

import json
import math
import os
import sys
import time

P_MAX = 43          # primes p checked by direct trial division
W_LIMIT = 10_000_000  # Wieferich scan bound


def sieve(n):
    """Return a bytearray `s` with s[i] == 1 iff i is prime, for 0 <= i <= n."""
    s = bytearray([1]) * (n + 1)
    if n >= 0:
        s[0] = 0
    if n >= 1:
        s[1] = 0
    for i in range(2, math.isqrt(n) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return s


def primes_upto(n):
    s = sieve(n)
    return [i for i in range(2, n + 1) if s[i]]


def factor(n, primes):
    """Full factorisation of n as {prime: exponent}, trial division by `primes`."""
    f = {}
    for q in primes:
        if q * q > n:
            break
        while n % q == 0:
            f[q] = f.get(q, 0) + 1
            n //= q
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def mult_order(a, modulus, group_order, primes):
    """Multiplicative order of a modulo modulus, given the factored group order."""
    order = group_order
    for r in factor(group_order, primes):
        while order % r == 0 and pow(a, order // r, modulus) == 1:
            order //= r
    return order


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def main():
    t0 = time.time()
    primes = primes_upto(W_LIMIT)
    print(f"sieve: {len(primes)} primes <= {W_LIMIT:,}  ({time.time() - t0:.1f}s)")

    # ---- T2: base-2 Wieferich primes q <= W_LIMIT -------------------------
    wieferich = []
    for q in primes:
        if pow(2, q - 1, q * q) == 1:
            wieferich.append(q)
    print(f"base-2 Wieferich primes <= {W_LIMIT:,}: {wieferich}  ({time.time() - t0:.1f}s)")

    orders = {}
    for q in wieferich:
        o_q = mult_order(2, q, q - 1, primes)
        o_q2 = mult_order(2, q * q, q * (q - 1), primes)
        orders[q] = {
            "ord_mod_q": o_q,
            "ord_mod_q2": o_q2,
            "ord_is_prime": is_prime(o_q),
            "ord_factorisation": factor(o_q, primes),
        }
        print(f"  q={q}: ord_q(2)={o_q}, ord_q^2(2)={o_q2}, prime={is_prime(o_q)}")

    # ---- T1 + T3: direct square-free test for prime index p --------------
    direct = {}
    for p in [x for x in primes if x <= P_MAX]:
        M = (1 << p) - 1
        limit = math.isqrt(M)
        hit = None
        for q in primes:
            if q > limit:
                break
            if M % (q * q) == 0:
                hit = q
                break
        direct[p] = {
            "square_free": hit is None,
            "witness_q_dividing_square": hit,
            "trial_division_limit": limit,
        }
    bad = {p: v for p, v in direct.items() if not v["square_free"]}
    print(f"direct square-free test for primes p <= {P_MAX}: "
          f"{len(direct)} primes checked, non-square-free: {bad if bad else 'none'}")

    # ---- T3 corollary: known Wieferich primes cannot supply a prime index
    blocker = []
    for q, info in orders.items():
        if info["ord_is_prime"]:
            blocker.append(q)

    # ---- scan-implied bound -------------------------------------------------
    # q^2 | 2^p - 1 forces q <= 2^(p/2).  The Wieferich scan is exhaustive to
    # W_LIMIT, so it covers every possible q exactly when 2^(p/2) <= W_LIMIT,
    # i.e. 2^p <= W_LIMIT^2.
    implied = [p for p in primes if (1 << p) <= W_LIMIT * W_LIMIT]
    implied_bound = implied[-1] if implied else None
    print(f"scan-implied square-free bound (own scan only): all primes p <= {implied_bound}")

    out = {
        "problem": "MATH-10427",
        "question": "Are all Mersenne numbers of prime index square-free?",
        "method": "exact integer arithmetic, no floating point",
        "constants": {"P_MAX": P_MAX, "W_LIMIT": W_LIMIT},
        "wieferich_primes_found": wieferich,
        "wieferich_orders": {str(k): v for k, v in orders.items()},
        "wieferich_with_prime_order": blocker,
        "scan_implied_prime_bound": implied_bound,
        "direct_square_free": {str(k): v for k, v in direct.items()},
        "all_square_free_in_range": not bad,
        "runtime_seconds": round(time.time() - t0, 2),
    }
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                        "mersenne-squarefree-results.json")
    with open(path, "w", encoding="utf-8") as fh:
        json.dump(out, fh, indent=2)
        fh.write("\n")
    print("wrote", path)

    ok = (not bad) and (not blocker) and wieferich == [1093, 3511]
    print("VERDICT:", "PASS" if ok else "CHECK")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
