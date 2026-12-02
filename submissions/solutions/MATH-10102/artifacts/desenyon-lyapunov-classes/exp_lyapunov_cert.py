#!/usr/bin/env python3
"""
Exact checker for closed-form GLOBAL Lyapunov functions obtained from a global linearizing
change of coordinates (exponential-type, Koopman-eigenfunction certificates).  ARXC-30164.

Pure Python, exact rationals (fractions.Fraction), no floating point, no dependencies.

Setting: x' = f(x), f polynomial with rational coefficients.
Auxiliary functions a_k = exp(g_k), g_k = N_k / d_k, where N_k is a polynomial in x and the
earlier auxiliaries and d_k is 1 or a single variable x_j.  Coordinates
    y_i = x_{p(i)} * (monomial in the a_k),   i = 1..n,   p a permutation,
and the claim is  dy_i/dt = -r * y_i  exactly (r > 0 rational), i.e. y is a global
linearization and V = sum_i y_i^2 satisfies dV/dt = -2 r V.

Checks, all exact polynomial identities in Q[x, a]:
  (1) consistency of every auxiliary: with the derivation D(x_i) = f_i, D(a_k) = a_k h_k
      (h_k the payload's claimed rate, a polynomial), verify  d_k D(N_k) - N_k D(d_k) = h_k d_k^2,
      i.e. D(g_k) = h_k as rational functions, hence D(exp(g_k)) = exp(g_k) h_k.
  (2) removable singularity: if d_k = x_j, then N_k restricted to x_j = 0 is identically 0
      (auxiliaries whose exponent vanishes at x_j = 0 are set to 1). N_k is real-analytic, so
      N_k / x_j extends to a real-analytic function and a_k is smooth and > 0 on all of R^n.
  (3) triangularity: the multiplier of y_i depends (through the a_k, transitively) only on the
      variables x_{p(j)} with j > i.  Hence x -> y is a bijection of R^n with continuous
      inverse (solve for x_{p(n)}, x_{p(n-1)}, ... in turn, dividing by positive multipliers).
  (4) D(y_i) + r y_i = 0 for every i.

Conclusion (printed): V = |y(x)|^2 is C^infinity, V(0) = 0, V > 0 for x != 0, every sublevel set
{V <= c} is the image of a compact ball under the continuous inverse map, hence compact, so V is
radially unbounded; dV/dt = -2 r V. So x = 0 is GLOBALLY EXPONENTIALLY STABLE in the V-metric:
V(x(t)) = V(x(0)) e^{-2rt}, and globally asymptotically stable.

Usage: python exp_lyapunov_cert.py payload.json      exit 0 = verified
"""
from __future__ import annotations

import json
import pathlib
import sys
from fractions import Fraction

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from lyapunov_cert import p_add, p_clean, p_const, p_diff, p_mul, p_scale, p_str, parse_poly  # noqa: E402


def derivation(p, rates):
    """D(p) for p in Q[z]; rates[i] = D(z_i) as a polynomial."""
    r: dict = {}
    for i, ri in enumerate(rates):
        r = p_add(r, p_mul(p_diff(p, i), ri))
    return r


def substitute(p, idx, value):
    """Set variable idx to the constant value (0 or 1)."""
    r: dict = {}
    for m, c in p.items():
        if m[idx] and value == 0:
            continue
        mm = list(m)
        mm[idx] = 0
        mm = tuple(mm)
        r[mm] = r.get(mm, 0) + c
    return p_clean(r)


def verify(payload):
    xs = list(payload["variables"])
    n = len(xs)
    aux = payload.get("aux", [])
    names = xs + [a["name"] for a in aux]
    N = len(names)
    report = {"name": payload.get("name", "unnamed"), "checks": []}
    ok = True

    def note(cond, msg):
        nonlocal ok
        report["checks"].append({"check": msg, "ok": bool(cond)})
        ok = ok and bool(cond)

    P = lambda s: parse_poly(s, names)  # noqa: E731
    f = [P(s) for s in payload["f"]]
    note(len(f) == n, "one component of f per variable")
    for k, fi in enumerate(f):
        note(all(not any(m[n:]) for m in fi), f"f_{k} is a polynomial in x only")
    note(all(not fi.get((0,) * N) for fi in f), "f(0) = 0")
    hs, Ns, ds = [], [], []
    for k, a in enumerate(aux):
        Nk, dk, hk = P(a["exp_num"]), P(a.get("exp_den", "1")), P(a["rate"])
        for poly, what in ((Nk, "exp_num"), (dk, "exp_den"), (hk, "rate")):
            note(all(not any(m[n + k:]) for m in poly), f"aux {a['name']}: {what} uses only x and earlier aux")
        note(all(not any(m[n:]) for m in dk), f"aux {a['name']}: exp_den is a polynomial in x")
        hs.append(hk), Ns.append(Nk), ds.append(dk)
    rates = list(f)
    for k in range(len(aux)):
        rates.append(p_mul({tuple(1 if j == n + k else 0 for j in range(N)): Fraction(1)}, hs[k]))
    # (1) consistency of auxiliaries
    for k, a in enumerate(aux):
        lhs = p_add(p_mul(ds[k], derivation(Ns[k], rates)), p_mul(Ns[k], derivation(ds[k], rates)), -1)
        rhs = p_mul(hs[k], p_mul(ds[k], ds[k]))
        note(p_add(lhs, rhs, -1) == {}, f"aux {a['name']}: D(exp_num/exp_den) == rate exactly")
    # (2) removable singularities, dependency sets
    deps: list[set[int]] = []
    zero_at: list[set[int]] = []  # variables j such that exponent of aux k vanishes identically at x_j = 0
    for k, a in enumerate(aux):
        dk = ds[k]
        dset = {i for m in list(Ns[k]) + list(dk) for i in range(n) if m[i]}
        for m in Ns[k]:
            for j in range(len(aux)):
                if m[n + j]:
                    dset |= deps[j]
        deps.append(dset)
        const = len(dk) == 1 and not any(next(iter(dk)))
        single = (len(dk) == 1 and list(dk.values())[0] == 1 and sum(next(iter(dk))) == 1)
        note(const or single, f"aux {a['name']}: exp_den is a nonzero constant or a single variable")

        def restrict(poly, j):
            q = substitute(poly, j, 0)
            for jj in range(len(aux)):
                if any(m[n + jj] for m in q):
                    if j in zero_at[jj]:
                        q = substitute(q, n + jj, 1)
                    else:
                        return None
            return q

        zs = set()
        for j in range(n):
            q = restrict(Ns[k], j)
            if q == {} and (const or substitute(dk, j, 0) != {}):
                zs.add(j)
        zero_at.append(zs)
        if single:
            j = [i for i in range(n) if next(iter(dk))[i]]
            note(bool(j) and restrict(Ns[k], j[0]) == {}, f"aux {a['name']}: exp_num vanishes on exp_den = 0 (removable)")
        elif not const:
            pass
        if const:
            note(list(dk.values())[0] != 0, f"aux {a['name']}: exp_den != 0")
    # (3) triangular coordinates, (4) linear decay
    r = Fraction(str(payload["rate"]))
    note(r > 0, "rate r > 0")
    ys = [P(s) for s in payload["coords"]]
    note(len(ys) == n, "one coordinate per variable")
    used = []
    for i, y in enumerate(ys):
        good = len(y) == 1 and list(y.values())[0] == 1
        m = next(iter(y)) if good else None
        if good:
            xv = [j for j in range(n) if m[j]]
            good = len(xv) == 1 and m[xv[0]] == 1
        if not good:
            note(False, f"coordinate {i} is x_j * (monomial in aux)")
            continue
        xi = xv[0]
        used.append(xi)
        mult_deps = set()
        for j in range(len(aux)):
            if m[n + j]:
                mult_deps |= deps[j]
        later = set()
        for y2 in ys[i + 1:]:
            if len(y2) == 1:
                later |= {j for j in range(n) if next(iter(y2))[j]}
        note(mult_deps <= later, f"coordinate {i} ({payload['coords'][i]}): multiplier depends only on later coordinates' variables")
        note(p_add(derivation(y, rates), p_scale(y, r)) == {}, f"coordinate {i}: dy/dt == -{r} * y exactly")
    note(sorted(used) == list(range(n)), "coordinates use each variable exactly once")
    report["V"] = " + ".join(f"({c})^2" for c in payload["coords"])
    report["proved"] = (f"V = |y|^2 is a smooth, positive definite, radially unbounded global Lyapunov function with "
                        f"dV/dt = -{2 * r} V exactly; x = 0 is globally asymptotically stable") if ok else "nothing (a check failed)"
    report["verified"] = ok
    return ok, report


def main() -> int:
    if len(sys.argv) != 2:
        print(__doc__)
        return 2
    try:
        ok, rep = verify(json.load(open(sys.argv[1], encoding="utf-8")))
    except (OSError, ValueError, KeyError, TypeError, StopIteration) as exc:
        print(json.dumps({"verified": False, "error": f"{type(exc).__name__}: {exc}"}))
        return 1
    print(json.dumps(rep, indent=2))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
