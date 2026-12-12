#!/usr/bin/env python3
"""Certificates for DH8 counterexamples, checked without FLINT.

  certify.py find  <low|high> <param> <m>    (FLINT) write out/cert_dh8_<fam><param>_m<m>.json with an
                                              irreducible factor f of degree m of the Q2 or Q3 polynomial
  certify.py check <cert.json> ...           (pure Python, independent) verify the certificate:
      1. E matches the family: E = 3^h + 13 (low) or 13*3^k + 1 (high, h = m - k, and 3^k e = E mod 3^m - 1)
      2. f has degree m and divides P = (x+1)^E +- (x^E + 1) over GF(3)
      3. f is irreducible (Rabin: x^(3^m) = x mod f, and gcd(x^(3^(m/q)) - x, f) = 1 for primes q | m)
  Then every root of f lies in GF(3^m) \\ GF(3) and solves Q2/Q3, so C_(1,e) is not optimal (for prime m >= 5
  the other hypotheses of Ding-Helleseth Thm 4.1, e even, e not in C_1, |C_e| = m, hold).
"""
import json
import sys

P3 = 3


# ---------- pure-Python GF(3)[x] (lists of ints, low degree first) ----------
def trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def add(a, b, s=1):
    n = max(len(a), len(b))
    return trim([((a[i] if i < len(a) else 0) + s * (b[i] if i < len(b) else 0)) % 3 for i in range(n)])


def mul(a, b):
    if not a or not b:
        return []
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] += x * y
    return trim([c % 3 for c in r])


def divmod_(a, b):
    a = a[:]
    inv = b[-1]  # 1 or 2, self-inverse mod 3
    q = [0] * max(0, len(a) - len(b) + 1)
    while len(a) >= len(b) and a:
        c = (a[-1] * inv) % 3
        sh = len(a) - len(b)
        q[sh] = c
        for i, y in enumerate(b):
            a[sh + i] = (a[sh + i] - c * y) % 3
        trim(a)
    return trim(q), a


def mod(a, b):
    return divmod_(a, b)[1]


def powmod(base, e, f):
    r, b = [1], mod(base, f)
    while e:
        if e & 1:
            r = mod(mul(r, b), f)
        b = mod(mul(b, b), f)
        e >>= 1
    return r


def frob_pow(f, times):
    """x^(3^times) mod f by repeated cubing."""
    r = [0, 1]
    for _ in range(times):
        r = powmod(r, 3, f)
    return r


def gcd(a, b):
    while b:
        a, b = b, mod(a, b)
    return a


def pow_poly(a, e):
    r, b = [1], a
    while e:
        if e & 1:
            r = mul(r, b)
        b = mul(b, b)
        e >>= 1
    return r


def primes_dividing(n):
    out, p = [], 2
    while p * p <= n:
        if n % p == 0:
            out.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        out.append(n)
    return out


def check(path):
    c = json.load(open(path))
    m, fam, p, eq, f = c["m"], c["family"], c["param"], c["eq"], c["factor"]
    h = p if fam == "low" else m - p
    E = 3 ** p + 13 if fam == "low" else 13 * 3 ** p + 1
    N = 3 ** m - 1
    e = 3 ** h + 13
    ok_e = E == c["E"] and (fam == "low" or (pow(3, p, N) * e) % N == E % N)
    ok_deg = len(f) - 1 == m
    x1E = pow_poly([1, 1], E)
    xE1 = trim([1] + [0] * (E - 1) + [1])
    P = add(x1E, xE1, 1 if eq == "Q2" else -1)
    ok_div = mod(P, f) == []
    ok_irr = frob_pow(f, m) == [0, 1] and all(
        len(gcd(f, add(frob_pow(f, m // q), [0, 1], -1))) == 1 for q in primes_dividing(m))
    res = {"cert": path, "m": m, "h": h, "e": "3^%d+13" % h, "eq": eq, "E_ok": ok_e, "degree_ok": ok_deg,
           "divides_ok": ok_div, "irreducible_ok": ok_irr, "verdict": "NOT optimal" if all((ok_e, ok_deg, ok_div, ok_irr)) else "certificate FAILED"}
    print(json.dumps(res), flush=True)


def find(fam, p, m):
    import flint
    X = flint.nmod_poly([0, 1], 3)
    E = 3 ** p + 13 if fam == "low" else 13 * 3 ** p + 1
    for eq, P in (("Q2", (X + 1) ** E + X ** E + 1), ("Q3", (X + 1) ** E - X ** E - 1)):
        for f, _ in P.factor()[1]:
            if f.degree() == m:
                out = f"out/cert_dh8_{fam}{p}_m{m}.json"
                json.dump({"problem": "dh8", "family": fam, "param": p, "m": m, "E": E, "eq": eq,
                           "factor": [int(c) for c in f.coeffs()]}, open(out, "w"))
                print(out)
                return
    print("no factor of degree", m)


if __name__ == "__main__":
    if sys.argv[1] == "find":
        find(sys.argv[2], int(sys.argv[3]), int(sys.argv[4]))
    else:
        for path in sys.argv[2:]:
            check(path)
