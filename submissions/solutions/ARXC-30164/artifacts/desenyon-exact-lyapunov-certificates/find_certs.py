#!/usr/bin/env python3
"""
Numeric search for the exact rational SOS certificates checked by lyapunov_cert.py.

SDP (cvxpy / Clarabel) -> round Gram matrix to rationals -> exact orthogonal projection onto the
coefficient-matching affine space -> exact PSD test. Only the exact checker's verdict counts;
floating point is used only to *find* candidates.

Usage: python find_certs.py systems.json outdir/
"""
from __future__ import annotations

import itertools
import json
import pathlib
import sys
from fractions import Fraction

import cvxpy as cp
import numpy as np
from scipy.optimize import linprog

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import lyapunov_cert as L  # noqa: E402


def newton_basis(p, n):
    supp = [m for m in p]
    if not supp:
        return []
    S = np.array(supp, dtype=float)
    maxdeg = max(sum(m) for m in supp)
    lo = [min(m[i] for m in supp) for i in range(n)]
    hi = [max(m[i] for m in supp) for i in range(n)]
    cands = []
    for b in itertools.product(*[range(lo[i] // 2, hi[i] // 2 + 1) for i in range(n)]):
        if sum(b) == 0 or 2 * sum(b) > maxdeg:
            continue
        # 2b in conv(supp)?  lambda >= 0, sum lambda = 1, S^T lambda = 2b
        A = np.vstack([S.T, np.ones(len(supp))])
        rhs = np.concatenate([2 * np.array(b, float), [1.0]])
        res = linprog(np.zeros(len(supp)), A_eq=A, b_eq=rhs, bounds=(0, None), method="highs")
        if res.status == 0:
            cands.append(tuple(b))
    # iterative pruning: 2b must be reachable other than as b+b, or have positive coefficient
    changed = True
    while changed:
        changed = False
        bs = set(cands)
        for b in list(cands):
            m2 = tuple(2 * e for e in b)
            if p.get(m2, 0) > 0:
                continue
            other = any(tuple(x + y for x, y in zip(g, h)) == m2 for g in bs for h in bs if g != h)
            if not other:
                cands.remove(b)
                changed = True
                break
    return sorted(cands, key=lambda t: (sum(t), t))


def solve_gram(p, n, basis):
    k = len(basis)
    if k == 0:
        return None
    G = cp.Variable((k, k), symmetric=True)
    t = cp.Variable()
    groups: dict = {}
    for i in range(k):
        for j in range(k):
            m = tuple(x + y for x, y in zip(basis[i], basis[j]))
            groups.setdefault(m, []).append((i, j))
    if any(m not in groups for m in p):
        return None
    cons = [G - t * np.eye(k) >> 0, t <= 1]
    for m, ij in groups.items():
        cons.append(sum(G[i, j] for i, j in ij) == float(p.get(m, 0)))
    prob = cp.Problem(cp.Maximize(t), cons)
    try:
        prob.solve(solver=cp.CLARABEL)
    except Exception:
        try:
            prob.solve(solver=cp.SCS, eps=1e-9)
        except Exception:
            return None
    if G.value is None or prob.status not in ("optimal", "optimal_inaccurate"):
        return None
    return G.value, groups, t.value


def round_project(Gv, groups, p, k, denom):
    G = [[Fraction(round(Gv[i][j] * denom), denom) for j in range(k)] for i in range(k)]
    for i in range(k):
        for j in range(i + 1, k):
            G[j][i] = G[i][j]
    for m, ij in groups.items():
        err = Fraction(p.get(m, 0)) - sum(G[i][j] for i, j in ij)
        if err:
            adj = err / len(ij)
            for i, j in ij:
                G[i][j] += adj
    return G


def find_sos(p, n, label=""):
    basis = newton_basis(p, n)
    sol = solve_gram(p, n, basis)
    if sol is None:
        return None
    Gv, groups, tval = sol
    if tval is None or tval < -1e-7:
        return None
    k = len(basis)
    for denom in (10**3, 10**4, 10**5, 10**6, 10**8, 10**10, 10**12):
        G = round_project(Gv, groups, p, k, denom)
        ok, _ = L.psd_exact(G)
        if ok and L.p_add(L.gram_poly(basis, G), p, -1) == {}:
            return {"basis": [list(b) for b in basis], "gram": [[str(v) for v in row] for row in G]}
    return None


def build(sys_spec):
    names = sys_spec["variables"]
    n = len(names)
    f = [L.parse_poly(s, names) for s in sys_spec["f"]]
    P = L.parse_poly(sys_spec["V"].get("poly", "0"), names)
    logs = [(Fraction(str(t["c"])), L.parse_poly(t["s"], names)) for t in sys_spec["V"].get("logs", [])]
    certs: dict = {}
    if logs:
        c = find_sos(P, n) if P else {"basis": [[0] * n], "gram": [["0"]]}
        if c is None:
            return None, "P not SOS"
        certs["P_nonneg"] = c
        certs["s_nonneg"] = []
        for _, s in logs:
            c = find_sos(s, n)
            if c is None:
                return None, "s_i not SOS"
            certs["s_nonneg"].append(c)
    sum_ps = P
    for _, s in logs:
        sum_ps = L.p_add(sum_ps, s)
    # V_lower
    found = None
    for powers in sorted(itertools.product([1, 2, 3], repeat=n), key=sum):
        for eps in ("1/10", "1/100", "1/1000"):
            tgt = L.p_add(sum_ps, L.weighted_norm(Fraction(eps), list(powers), n), -1)
            c = find_sos(tgt, n)
            if c:
                found = dict(c, eps=eps, powers=list(powers))
                break
        if found:
            break
    if not found:
        return None, "no V_lower certificate"
    certs["V_lower"] = found
    # N
    M = L.p_const(1, n)
    for _, s in logs:
        M = L.p_mul(M, L.p_add(L.p_const(1, n), s))

    def gd(q):
        acc: dict = {}
        for i in range(n):
            acc = L.p_add(acc, L.p_mul(L.p_diff(q, i), f[i]))
        return acc

    N = L.p_mul(M, gd(P))
    for i, (c, s) in enumerate(logs):
        Mi = L.p_const(1, n)
        for j, (_, sj) in enumerate(logs):
            if j != i:
                Mi = L.p_mul(Mi, L.p_add(L.p_const(1, n), sj))
        N = L.p_add(N, L.p_scale(L.p_mul(Mi, gd(s)), c))
    negN = L.p_scale(N, -1)
    found = None
    for powers in sorted(itertools.product([1, 2, 3, 4], repeat=n), key=sum):
        for d in ("1/10", "1/100", "1/1000", "1/10000"):
            tgt = L.p_add(negN, L.weighted_norm(Fraction(d), list(powers), n), -1)
            c = find_sos(tgt, n)
            if c:
                found = dict(c, delta=d, powers=list(powers))
                break
        if found:
            break
    if not found:
        c = find_sos(negN, n)
        if c is None:
            return None, "no decrease certificate (even non-strict)"
        found = dict(c, delta="0", powers=[1] * n)
    certs["decrease"] = found
    out = dict(sys_spec)
    out["certificates"] = certs
    out["claim"] = "global_asymptotic_stability" if found["delta"] != "0" else "lyapunov_stability"
    return out, "ok"


def main():
    specs = json.load(open(sys.argv[1]))
    outdir = pathlib.Path(sys.argv[2])
    outdir.mkdir(parents=True, exist_ok=True)
    for spec in specs:
        payload, why = build(spec)
        tag = spec["id"]
        if payload is None:
            print(f"{tag}: FAILED ({why})")
            continue
        ok, rep = L.verify(payload)
        (outdir / f"{tag}.json").write_text(json.dumps(payload, indent=1))
        print(f"{tag}: exact verify={ok} claim={payload['claim']} "
              f"V_lower powers={payload['certificates']['V_lower']['powers']} "
              f"decrease delta={payload['certificates']['decrease']['delta']} powers={payload['certificates']['decrease']['powers']}")


if __name__ == "__main__":
    main()
