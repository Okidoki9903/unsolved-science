#!/usr/bin/env python3
"""Classify Ding-Helleseth Q2/Q3 for a whole family (fixed h, or fixed k = m - h) at once.

  classify.py dh9 low  <h>    e = (3^(m-1)-1)/2 + 3^h + 1,   all odd m >= h+1
  classify.py dh9 high <k>    same e with h = m - k,         all odd m >= k+1
  classify.py dh8 low  <h>    e = 3^h + 13
  classify.py dh8 high <k>    e = 3^(m-k) + 13

Why a fixed polynomial suffices (char 3; raising to a power of 3 does not change the zero set):
* dh8 low:  e is a fixed integer E = 3^h + 13.
* dh8 high: 3^k e = 3^m + 13*3^k = 1 + 13*3^k (mod 3^m - 1), so use E = 13*3^k + 1.
  For both: Q2 <-> (x+1)^E + x^E + 1 = 0 and Q3 <-> (x+1)^E - x^E - 1 = 0, with no characters involved.
* dh9 low:  3e = N/2 + 3^(h+1) + 2 (N = 3^m - 1), so x^(3e) = eta(x) x^2 x^T, T = 3^(h+1), where eta is the
  quadratic character. With s0 = eta(x), s1 = eta(x+1) (x != 0, -1):
     Q3^3: s1 (x+1)^2 (x^T + 1) - s0 x^2 x^T - 1 = 0
     Q2^3: s1 (x+1)^2 (x^T + 1) + s0 x^2 x^T + 1 = 0
* dh9 high: 3^k e = N/2 + 2*3^(k-1) + 1 (mod N), so x^(3^k e) = eta(x) x^t, t = 2*3^(k-1) + 1:
     Q3: s1 (x+1)^t - s0 x^t - 1 = 0          Q2: s1 (x+1)^t + s0 x^t + 1 = 0
A root theta of an irreducible factor of degree d lies in GF(3^m) iff d | m, and for odd m (so m/d odd)
eta_m(theta) = eta_d(theta), computed as theta^((3^d-1)/2) in GF(3)[x]/(f). So each factor is either a
solution in every GF(3^m) with d | m, or in none. A pattern polynomial that is identically 0 means every x
with that character pair is a solution (fails for every m large enough to have such x).
Excluded trivial solutions: Q2 x = 1, Q3 x = 0 (and x = 0, -1 are handled directly: never solutions for even e).

Prints JSON: bad factor degrees per equation/pattern, and identically-zero patterns.
"""
import json
import sys
import time

import flint

F = lambda coeffs: flint.nmod_poly(coeffs, 3)  # noqa: E731
X = F([0, 1])
ONE = F([1])


def charpair(f, d):
    """(eta_d(theta), eta_d(theta + 1)) as +-1 for a root theta of irreducible f of degree d."""
    q = (3 ** d - 1) // 2
    a = pow(X, q, f) if d > 0 else None
    b = pow(X + 1, q, f)
    to = lambda p: {1: 1, 2: -1}.get(int(p.coeffs()[0]) if p.degree() == 0 else -9, 0)  # noqa: E731
    return to(a), to(b)


def factor_degrees(P):
    out = []
    for f, _mult in P.factor()[1]:
        out.append(f)
    return out


def analyse(problem, fam, p):
    res = {"problem": problem, "family": fam, "param": p, "bad": [], "identically_zero": [], "f3_bad": []}
    t0 = time.time()
    if problem == "dh8":
        E = 3 ** p + 13 if fam == "low" else 13 * 3 ** p + 1
        res["E"] = E
        for eq, P in (("Q2", (X + 1) ** E + X ** E + 1), ("Q3", (X + 1) ** E - X ** E - 1)):
            if P.is_zero():
                res["identically_zero"].append(eq); continue
            for f in factor_degrees(P):
                d = f.degree()
                if d == 1:
                    r = (-int(f.coeffs()[0]) * pow(int(f.coeffs()[1]), -1, 3)) % 3
                    if (eq == "Q2" and r == 1) or (eq == "Q3" and r == 0):
                        continue
                    res["f3_bad"].append([eq, r]); continue
                res["bad"].append([eq, None, d])
    else:
        if fam == "low":
            T = 3 ** (p + 1)
            mk = lambda s0, s1, sign: s1 * (X + 1) ** 2 * (X ** T + 1) + sign * (s0 * X ** 2 * X ** T + 1)  # noqa: E731
        else:
            t = 2 * 3 ** (p - 1) + 1
            mk = lambda s0, s1, sign: s1 * (X + 1) ** t + sign * (s0 * X ** t + 1)  # noqa: E731
        for eq, sign in (("Q2", 1), ("Q3", -1)):
            for s0 in (1, -1):
                for s1 in (1, -1):
                    P = mk(F([s0 % 3]), F([s1 % 3]), F([sign % 3]))
                    if P.is_zero():
                        res["identically_zero"].append([eq, s0, s1]); continue
                    for f in factor_degrees(P):
                        d = f.degree()
                        if d == 1:
                            r = (-int(f.coeffs()[0]) * pow(int(f.coeffs()[1]), -1, 3)) % 3
                            if r in (0, 2):        # x = 0 or -1: derivation not valid; handled directly
                                continue
                            # r == 1: eta(1) = 1, eta(2) = eta(-1) = -1 for odd m
                            if (s0, s1) == (1, -1) and eq == "Q3":
                                res["f3_bad"].append([eq, r])
                            continue                # Q2 at x = 1 is the expected solution
                        if charpair(f, d) == (s0, s1):
                            res["bad"].append([eq, [s0, s1], d])
    res["bad_degrees"] = sorted({b[2] for b in res["bad"]})
    res["seconds"] = round(time.time() - t0, 2)
    return res


if __name__ == "__main__":
    problem, fam = sys.argv[1], sys.argv[2]
    for p in map(int, sys.argv[3:]):
        print(json.dumps(analyse(problem, fam, p)), flush=True)
