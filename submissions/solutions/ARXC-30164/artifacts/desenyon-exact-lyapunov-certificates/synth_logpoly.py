#!/usr/bin/env python3
"""
Convex synthesis of log-polynomial global Lyapunov functions
    V = P(x) + sum_i c_i ln(1 + s_i(x))
for polynomial systems, with the s_i FIXED. Then dV/dt = N/M with M = prod(1+s_i) and
N linear in (coefficients of P, c_i), so all three conditions are SOS constraints in one SDP.
The numeric solution is rounded to a rational V, and exact certificates are then produced by
find_certs.build and checked by lyapunov_cert.verify (floating point never decides anything).

Usage: python synth_logpoly.py systems.json outdir/
spec fields: id, name, variables, f, logs_s (list of s_i strings), P_degree (max total degree of P)
"""
from __future__ import annotations

import itertools
import json
import pathlib
import sys
from fractions import Fraction

import cvxpy as cp
import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import lyapunov_cert as L  # noqa: E402
import find_certs as FC  # noqa: E402


def monos(n, dmin, dmax):
    return [m for m in itertools.product(range(dmax + 1), repeat=n) if dmin <= sum(m) <= dmax]


def sos_constraint(lin_terms, const_poly, n, cons):
    """lin_terms: list of (cvxpy scalar expr, poly) ; require sum expr*poly + const_poly SOS."""
    supp = set(const_poly)
    for _, p in lin_terms:
        supp |= set(p)
    fake = {m: Fraction(1) for m in supp}
    basis = FC.newton_basis(fake, n)
    k = len(basis)
    G = cp.Variable((k, k), symmetric=True)
    cons.append(G >> 0)
    groups: dict = {}
    for i in range(k):
        for j in range(k):
            m = tuple(a + b for a, b in zip(basis[i], basis[j]))
            groups.setdefault(m, []).append((i, j))
    allm = set(groups) | supp
    for m in allm:
        lhs = float(const_poly.get(m, 0)) + sum(e * float(p.get(m, 0)) for e, p in lin_terms if m in p)
        rhs = sum(G[i, j] for i, j in groups.get(m, [])) if m in groups else 0
        cons.append(lhs == rhs)
    return G


def synth(spec):
    names = spec["variables"]
    n = len(names)
    f = [L.parse_poly(s, names) for s in spec["f"]]
    S = [L.parse_poly(s, names) for s in spec.get("logs_s", [])]
    pm = monos(n, 2, spec.get("P_degree", 2))
    a = cp.Variable(len(pm))
    c = cp.Variable(len(S))
    Pbasis = [{m: Fraction(1)} for m in pm]
    one = L.p_const(1, n)
    M = one
    for s in S:
        M = L.p_mul(M, L.p_add(one, s))

    def gd(q):
        acc: dict = {}
        for i in range(n):
            acc = L.p_add(acc, L.p_mul(L.p_diff(q, i), f[i]))
        return acc

    cons = [c >= 0.01] if S else []
    # P >= 0
    sos_constraint([(a[k], Pbasis[k]) for k in range(len(pm))], {}, n, cons)
    # P + sum s - eps |x|^2 >= 0
    eps = Fraction(1, 100)
    const = L.p_scale(L.weighted_norm(Fraction(1), [1] * n, n), -eps)
    for s in S:
        const = L.p_add(const, s)
    sos_constraint([(a[k], Pbasis[k]) for k in range(len(pm))], const, n, cons)
    # -N - delta*sum x^(2r) >= 0
    terms = [(a[k], L.p_scale(L.p_mul(M, gd(Pbasis[k])), -1)) for k in range(len(pm))]
    for i, s in enumerate(S):
        Mi = one
        for j, sj in enumerate(S):
            if j != i:
                Mi = L.p_mul(Mi, L.p_add(one, sj))
        terms.append((c[i], L.p_scale(L.p_mul(Mi, gd(s)), -1)))
    powers = spec.get("decrease_powers", [1] * n)
    sos_constraint(terms, L.p_scale(L.weighted_norm(Fraction(1), powers, n), Fraction(-1, 1000)), n, cons)
    prob = cp.Problem(cp.Minimize(cp.sum(cp.abs(a)) + (cp.sum(c) if S else 0)), cons)
    prob.solve(solver=cp.CLARABEL)
    if prob.status not in ("optimal", "optimal_inaccurate"):
        return None, f"SDP {prob.status}"
    av, cv = a.value, (c.value if S else [])
    # rationalize: try progressively finer denominators until exact certificates exist
    for denom in (1, 2, 4, 10, 20, 100, 1000, 10000):
        P = {m: Fraction(round(av[k] * denom), denom) for k, m in enumerate(pm)}
        P = L.p_clean(P)
        cs = [Fraction(round(v * denom), denom) for v in cv]
        if any(x <= 0 for x in cs):
            continue
        V = {"poly": L.p_str(P, names) if P else "0",
             "logs": [{"c": str(ci), "s": spec["logs_s"][i]} for i, ci in enumerate(cs)]}
        trial = {k: spec[k] for k in ("id", "name", "variables", "f")}
        trial["V"] = V
        payload, why = FC.build(trial)
        if payload is not None:
            ok, _ = L.verify(payload)
            if ok:
                return payload, f"denominator {denom}"
    return None, "rounding failed"


def main():
    specs = json.load(open(sys.argv[1]))
    out = pathlib.Path(sys.argv[2])
    out.mkdir(parents=True, exist_ok=True)
    for spec in specs:
        payload, why = synth(spec)
        if payload is None:
            print(f"{spec['id']}: FAILED ({why})")
            continue
        (out / f"{spec['id']}.json").write_text(json.dumps(payload, indent=1))
        print(f"{spec['id']}: VERIFIED {payload['claim']}  V = {payload['V']}  ({why})")


if __name__ == "__main__":
    main()
