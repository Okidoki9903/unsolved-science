#!/usr/bin/env python3
"""
Exact NON-EXISTENCE of short 1D heavy-ball cycles at a given (gamma, beta, mu, L).

For a sort order `order` (order[0] = 0 WLOG by cyclic time shift; ties allowed since d >= 0), a K-cycle exists
iff the system  A X >= 0  (rows of hb_cycles._rows),  n1.X = 1 (x_max - x_min = 1),  n2.X = 0 (x_min = 0)
is feasible (the cycle is non-constant, so after translation and scaling these normalizations hold).
Farkas certificate of infeasibility: y >= 0 and scalars a > 0, b with  A^T y + a n1 + b n2 = 0.
Then for any feasible X:  0 <= y.(A X) = -a n1.X - b n2.X = -a < 0, contradiction.
Enumerating all (K-1)! orders with exact certificates proves: no 1D K-cycle exists.
Cycles in dimension d >= 2 are NOT excluded by this.
"""
from __future__ import annotations

import itertools
import sys
from fractions import Fraction as Fr

import hb_cycles as C


def check(K, order, gamma, beta, mu, L, y, a, b):
    rows = C._rows(K, list(order), Fr(gamma), Fr(beta), Fr(mu), Fr(L))
    if len(y) != len(rows) or any(v < 0 for v in y) or a <= 0:
        return False
    n1 = [Fr(0)] * K
    n1[order[-1]] += 1
    n1[order[0]] -= 1
    n2 = [Fr(0)] * K
    n2[order[0]] = Fr(1)
    tot = [sum(y[r] * rows[r][i] for r in range(len(rows))) + a * n1[i] + b * n2[i] for i in range(K)]
    return all(v == 0 for v in tot)


def find(K, order, gamma, beta, mu, L):
    import numpy as np
    from scipy.optimize import linprog
    rows = C._rows(K, list(order), Fr(gamma), Fr(beta), Fr(mu), Fr(L))
    R = np.array([[float(v) for v in r] for r in rows])
    m = len(rows)
    n1 = np.zeros(K); n1[order[-1]] += 1; n1[order[0]] -= 1
    n2 = np.zeros(K); n2[order[0]] = 1
    # variables: y (m) >= 0, b free; a fixed = 1;  R^T y + b n2 = -n1
    Aeq = np.hstack([R.T, n2.reshape(-1, 1)])
    res = linprog(np.concatenate([np.ones(m), [0]]), A_eq=Aeq, b_eq=-n1,
                  bounds=[(0, None)] * m + [(None, None)], method="highs")
    if res.status != 0:
        return None
    yv, bv = res.x[:m], res.x[m]
    # exact: solve on the support of y (vertex) exactly
    supp = [i for i in range(m) if yv[i] > 1e-10]
    cols = [[rows[i][k] for i in supp] + [Fr(int(k == order[0]))] for k in range(K)]  # K equations, |supp|+1 unknowns
    rhs = [-(Fr(int(k == order[-1])) - Fr(int(k == order[0]))) for k in range(K)]
    sol = _solve_exact(cols, rhs)
    if sol is None:
        return None
    y = [Fr(0)] * m
    for idx, i in enumerate(supp):
        y[i] = sol[idx]
    b = sol[-1]
    return (y, Fr(1), b) if check(K, order, gamma, beta, mu, L, y, Fr(1), b) else None


def _solve_exact(A, b):
    n, m = len(A), len(A[0])
    M = [row[:] + [bb] for row, bb in zip(A, b)]
    piv, r = [], 0
    for c in range(m):
        p = next((i for i in range(r, n) if M[i][c] != 0), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        M[r] = [v / M[r][c] for v in M[r]]
        for i in range(n):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [x - f * y for x, y in zip(M[i], M[r])]
        piv.append(c)
        r += 1
    if any(all(v == 0 for v in M[i][:m]) and M[i][m] != 0 for i in range(r, n)):
        return None
    x = [Fr(0)] * m
    for i, c in enumerate(piv):
        x[c] = M[i][m]
    return x


def prove_no_cycles(gamma, beta, mu, L, Kmax):
    out = {}
    for K in range(2, Kmax + 1):
        certs = []
        for rest in itertools.permutations(range(1, K)):
            order = (0,) + rest
            c = find(K, order, gamma, beta, mu, L)
            if c is None:
                return out, (K, order)
            y, a, b = c
            certs.append({"order": list(order), "y": {str(i): str(v) for i, v in enumerate(y) if v}, "a": str(a), "b": str(b)})
        out[K] = certs
    return out, None


if __name__ == "__main__":
    import json
    g, bt, mu, Km = Fr(sys.argv[1]), Fr(sys.argv[2]), Fr(sys.argv[3]), int(sys.argv[4])
    certs, fail = prove_no_cycles(g, bt, mu, Fr(1), Km)
    print("failed at" if fail else "all orders certified infeasible", fail or {k: len(v) for k, v in certs.items()})
    json.dump({"gamma": str(g), "beta": str(bt), "mu": str(mu), "L": "1", "Kmax": Km if not fail else fail[0] - 1,
               "certs": {str(k): v for k, v in certs.items()}}, open(sys.argv[5], "w"))
