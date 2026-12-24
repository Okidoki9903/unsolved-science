"""Survey of the open questions on random rational rank-one SIR-PH models.

FA: exact (Fractions) check of existence coefficient, fixed point, det identity;
    float eigenvalues for local stability of the endemic point.
IA: exact root count of the quadratic in (0, (Lam+gr)/d); float eigenvalues.
Usage: survey.py <seed> <count>
"""
import os
import random
import sys
from fractions import Fraction as Fr

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from model import Model, det

VALS = [Fr(1, 1000), Fr(1, 100), Fr(1, 20), Fr(1, 10), Fr(1, 5), Fr(1, 2), Fr(1), Fr(2), Fr(5), Fr(10),
        Fr(30), Fr(100)]


def rv(rng, pzero=0.0):
    if rng.random() < pzero:
        return Fr(0)
    return rng.choice(VALS) * Fr(rng.randint(1, 9), rng.randint(1, 9))


def random_model(rng):
    n = rng.choice([2, 2, 3, 4])
    A = [[0] * n for _ in range(n)]
    for k in range(n):
        for j in range(n):
            if k != j:
                A[k][j] = rv(rng, 0.5)  # rate j -> k
    for j in range(n):
        out = sum(A[k][j] for k in range(n) if k != j) + rv(rng, 0.3)
        if out == 0:
            out = rv(rng)
        A[j][j] = -out
    w = [rv(rng, 0.4) for _ in range(n)]
    if sum(w) == 0:
        w[0] = Fr(1)
    alpha = [x / sum(w) for x in w]
    b = [rv(rng, 0.3) for _ in range(n)]
    delta = [rv(rng, 0.4) for _ in range(n)]
    return Model(A, alpha, b, delta, rv(rng), rv(rng, 0.2), rv(rng, 0.2))


def maxre(J):
    return max(np.linalg.eigvals(np.array([[float(x) for x in r] for r in J])).real)


def main():
    seed, count = int(sys.argv[1]), int(sys.argv[2])
    rng = random.Random(seed)
    stats = {'tried': 0, 'r0gt1': 0, 'fa_coef_nonpos': 0, 'fa_resid': 0, 'det_fail': 0,
             'fa_unstable': 0, 'ia_roots': {}, 'ia_unstable': 0, 'ia_none': 0}
    worst_fa = (-1e9, None)
    for _ in range(count):
        m = random_model(rng)
        if m.Lam == 0 or m.Rv == 0:
            continue
        stats['tried'] += 1
        if m.R0 <= 1:
            continue
        stats['r0gt1'] += 1
        if m.fa_coef() <= 0:
            stats['fa_coef_nonpos'] += 1
            print('FA_COEF_NONPOS', m.A, m.alpha, m.b, m.delta, m.Lam, m.gr, m.gs, flush=True)
            continue
        s, i, r = m.fa_ee()
        if any(x != 0 for x in m.fa_check(s, i, r)) or min(i) < 0 or r < 0:
            stats['fa_resid'] += 1
        J = m.fa_jac(s, i, r)
        sdB_V = [[m.sd * m.B[k][j] - m.V[k][j] for j in range(m.n)] for k in range(m.n)]
        dJdfe = m.Lam * m.v0 * det(sdB_V)
        if det(J) != -dJdfe:
            stats['det_fail'] += 1
            print(f'DET_FAIL n={m.n} det(Jee)={float(det(J))} -det(Jdfe)={float(-dJdfe)}', flush=True)
        mr = maxre(J)
        if mr > worst_fa[0]:
            worst_fa = (mr, (m.n, float(m.R0)))
        if mr >= 0:
            stats['fa_unstable'] += 1
            print('FA_UNSTABLE', mr, m.A, m.alpha, m.b, m.delta, m.Lam, m.gr, m.gs, flush=True)
        # IA
        c2, c1, c0, d, _al, _beta = m.ia_quadratic()
        if d == 0:
            continue
        top = (m.Lam + m.gr) / d
        roots = []
        disc = c1 * c1 - 4 * c2 * c0
        if disc >= 0:
            for sg in (-1, 1):
                x = (-c1 + sg * float(disc) ** 0.5) / (2 * float(c2))
                if 0 < x < float(top) * (1 - 1e-9):
                    roots.append(x)
        k = len(roots)
        stats['ia_roots'][k] = stats['ia_roots'].get(k, 0) + 1
        if k == 0:
            stats['ia_none'] += 1
            print(f'IA_NONE R0={float(m.R0):.4g}', 'gr=', m.gr, 'gs=', m.gs, flush=True)
        for x in roots:
            fl = Model([[float(y) for y in row] for row in m.A], [float(y) for y in m.alpha],
                       [float(y) for y in m.b], [float(y) for y in m.delta], float(m.Lam), float(m.gr), float(m.gs))
            s2, i2, r2 = fl.ia_point(x)
            if maxre(fl.ia_jac(s2, i2, r2)) >= 0:
                stats['ia_unstable'] += 1
    print('STATS', stats)
    print('WORST_FA_MAXRE', worst_fa)


if __name__ == '__main__':
    main()
