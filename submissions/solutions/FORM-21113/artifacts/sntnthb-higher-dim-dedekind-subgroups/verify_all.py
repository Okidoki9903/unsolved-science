#!/usr/bin/env python3
"""
Independent stdlib-only verification of all theorems on higher-dimensional
Dedekind sums over multiplicative subgroups H <= (Z/dZ)*:
  - Equivalence between Zagier's cotangent definition d(d; a_1,...,a_{2m})
    and the exact integer circular-convolution formula I_{2m}(d; a_1,...,a_{2m}).
  - Theorem 1: gcd(d, T(H, d)) > 1 for |H| > 1.
  - Theorem 2: Vanishing when -1 in H.
  - Theorem 3: Composite-modulus cancellation g'^(2m) | gcd(g', n) * I_full(d, H, m).
  - Theorem 4: Unified odd-modulus denominator & exact parity M === (d-1)/2 (mod 2).
  - Theorem 5 & Corollary: Exact prime-modulus denominator 2^(2m-1) and sharpness for p === 3 (mod 4).
  - Bonus: Single-variable subgroup sum threshold for 2m = 4 (n = 3 vs n >= 5).
"""

import math
from fractions import Fraction
from math import gcd


def cot(x: float) -> float:
    return math.cos(x) / math.sin(x)


def d_zagier_cot(d: int, a_list: list[int]) -> float:
    m = len(a_list) // 2
    total = 0.0
    for k in range(1, d):
        prod = 1.0
        for a in a_list:
            prod *= cot(math.pi * k * a / d)
        total += prod
    return ((-1) ** m) * total


def make_vec_int(d: int, a: int) -> list[int]:
    """Integer-cleared centered residue vector v_a(x) = 2*(a^{-1} x mod d) - d for x != 0."""
    v = [0] * d
    for r in range(1, d):
        v[(a * r) % d] = 2 * r - d
    return v


def conv_int(u: list[int], v: list[int]) -> list[int]:
    d = len(u)
    w = [0] * d
    for i in range(d):
        ui = u[i]
        if ui:
            for j in range(d):
                w[(i + j) % d] += ui * v[j]
    return w


def conv_pow_int(v: list[int], k: int) -> list[int]:
    d = len(v)
    res = [0] * d
    res[0] = 1
    base = v
    while k > 0:
        if k & 1:
            res = conv_int(res, base)
        k >>= 1
        if k > 0:
            base = conv_int(base, base)
    return res


def I_exact(d: int, a_list: list[int]) -> int:
    cur = make_vec_int(d, a_list[0])
    for a in a_list[1:]:
        cur = conv_int(cur, make_vec_int(d, a))
    return cur[0]


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    k = 3
    while k * k <= n:
        if n % k == 0:
            return False
        k += 2
    return True


def cyclic_subgroups(d: int) -> list[tuple[int, ...]]:
    units = [a for a in range(1, d) if gcd(a, d) == 1]
    subs = set()
    for a in units:
        H = []
        x = 1
        while x not in H:
            H.append(x)
            x = (x * a) % d
        if len(H) > 1:
            subs.add(tuple(sorted(H)))
    return sorted(subs)


def main() -> None:
    # 1. Cross-check Zagier's cotangent definition vs exact integer circular convolution
    cot_cases = [
        (7, [1, 2]),
        (7, [1, 2, 3, 4]),
        (11, [1, 3, 4, 5]),
        (9, [1, 2, 4, 5]),
        (15, [1, 2, 4, 7]),
        (7, [1, 1, 2, 2, 3, 4]),
        (13, [1, 2, 3, 4, 5, 6]),
    ]
    max_err = 0.0
    for d, a_list in cot_cases:
        dc = d_zagier_cot(d, a_list)
        ie = I_exact(d, a_list)
        dr = Fraction(ie, d ** (len(a_list) - 1))
        err = abs(dc - float(dr))
        max_err = max(max_err, err)
        assert err < 1e-11, f"Cotangent mismatch for d={d}, a={a_list}: {dc} vs {dr}"
    print(f"[PASS] Cotangent vs exact integer convolution ({len(cot_cases)} cases, max_err={max_err:.2e})")

    # 2. Verify Theorems 1, 2, 3, 4 on ALL odd moduli 3 <= d <= 55, ALL cyclic subgroups, 2m in {2,4,6}
    odd_tests = 0
    neg_one_tests = 0
    for d in range(3, 56, 2):
        v1 = make_vec_int(d, 1)
        for H in cyclic_subgroups(d):
            n = len(H)
            T = sum(H)
            g = gcd(d, T)
            # Theorem 1: g > 1
            assert g > 1, f"Theorem 1 failed: d={d}, H={H}"
            vH = [0] * d
            for h in H:
                vh = make_vec_int(d, h)
                for i in range(d):
                    vH[i] += vh[i]
            for m in (1, 2, 3):
                I_full = conv_int(v1, conv_pow_int(vH, 2 * m - 1))[0]
                # Theorem 2: -1 in H => I_full == 0
                if (d - 1) in H:
                    assert I_full == 0, f"Theorem 2 failed: d={d}, H={H}, m={m}"
                    neg_one_tests += 1
                # Theorem 3: g'^(2m) | gcd(g', n) * I_full
                gp = gcd(d, 2 * T)
                assert gp == g
                c = gcd(g, n)
                assert (c * I_full) % (g ** (2 * m)) == 0, f"Theorem 3 failed: d={d}, H={H}, m={m}"
                # Theorem 4 (when n is odd): 2 * g^(2m) | c * I_full and parity == (d-1)/2 mod 2
                if n % 2 == 1:
                    denom = 2 * (g ** (2 * m))
                    assert (c * I_full) % denom == 0, f"Theorem 4 div failed: d={d}, H={H}, m={m}"
                    M = (c * I_full) // denom
                    assert (M % 2) == (((d - 1) // 2) % 2), f"Theorem 4 parity failed: d={d}, H={H}, m={m}"
                    odd_tests += 1
    print(f"[PASS] Theorems 1-4 on odd moduli d <= 55: {odd_tests} odd-order cases, {neg_one_tests} vanishing cases")

    # 3. Verify Theorems 1, 2, 3 on ALL even moduli 4 <= d <= 40, ALL cyclic subgroups, 2m in {2,4,6}
    even_tests = 0
    for d in range(4, 41, 2):
        v1 = make_vec_int(d, 1)
        for H in cyclic_subgroups(d):
            n = len(H)
            T = sum(H)
            assert gcd(d, T) > 1
            gp = gcd(d, 2 * T)
            c = gcd(gp, n)
            vH = [0] * d
            for h in H:
                vh = make_vec_int(d, h)
                for i in range(d):
                    vH[i] += vh[i]
            for m in (1, 2, 3):
                I_full = conv_int(v1, conv_pow_int(vH, 2 * m - 1))[0]
                if (d - 1) in H:
                    assert I_full == 0
                assert (c * I_full) % (gp ** (2 * m)) == 0
                even_tests += 1
    print(f"[PASS] Theorems 1-3 on even moduli d <= 40: {even_tests} cases")

    # 4. Verify Theorem 5 & Corollary (exact sharpness for p === 3 mod 4) on primes up to 43, 2m in {2,4,6,8}
    prime_tests = 0
    sharp_tests = 0
    for p in range(7, 44):
        if not is_prime(p):
            continue
        v1 = make_vec_int(p, 1)
        for H in cyclic_subgroups(p):
            if len(H) % 2 == 0:
                continue
            vH = [0] * p
            for h in H:
                vh = make_vec_int(p, h)
                for i in range(p):
                    vH[i] += vh[i]
            for m in (1, 2, 3, 4):
                I_full = conv_int(v1, conv_pow_int(vH, 2 * m - 1))[0]
                denom = 2 * (p ** (2 * m))
                assert I_full % denom == 0
                M = I_full // denom
                assert (M % 2) == (((p - 1) // 2) % 2)
                prime_tests += 1
                if p % 4 == 3:
                    assert I_full % (2 * denom) != 0
                    sharp_tests += 1
    print(f"[PASS] Theorem 5 & Sharpness Corollary on primes p <= 43, 2m <= 8: {prime_tests} cases ({sharp_tests} sharp p===3 mod 4)")

    # 5. Bonus: Single-variable subgroup sum threshold for 2m = 4 (n = 3 vs n >= 5)
    sing_n3 = 0
    sing_ge5 = 0
    for p in [7, 11, 13, 19, 23, 29, 31]:
        for H in cyclic_subgroups(p):
            n = len(H)
            if n % 2 == 0:
                continue
            s_val = sum(Fraction(I_exact(p, [1, 2, 3, h]), p ** 3) for h in H)
            if n == 3:
                # 15 * (1*2*3) * sum d(p; 1, 2, 3, h) === 1 (mod p)
                assert s_val.denominator == 1
                assert (15 * 6 * s_val.numerator) % p == 1
                sing_n3 += 1
            else:
                assert s_val.denominator == 1
                assert s_val.numerator % p == 0
                sing_ge5 += 1
    print(f"[PASS] Bonus single-variable 2m=4 threshold: {sing_n3} non-cancelling n=3 cases, {sing_ge5} cancelling n>=5 cases")
    print("\nALL VERIFICATIONS PASSED.")


if __name__ == "__main__":
    main()
