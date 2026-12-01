"""Exact (Fraction) checks of the three closed-form identities proved in PROOFS.txt,
on random rational rank-one SIR-PH models (n = 2..4), plus float stability of the IA points.

 (I1) (b - Rv gr/(gr+Lam) a) i0 = Rv (Lam/(gr+Lam) a.i0 + delta.i0 + Lam 1.i0)
 (I2) det J_ee^FA = (-1)^n det V Lam v0 (R0-1) = -det J_dfe^FA
 (I3) IA quadratic: Q(Lam/d) = -gr Rv Lam^2 (1.i0)/d,  Q(0) = Lam (Lam+gr)(Rv - 1/sd),
      Q((Lam+gr)/d) = gr (gs + Rv a.i0 (Lam+gr)/d)
Usage: certify.py <seed> <count>
"""
import os
import random
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from model import Model, det, dot
from survey import random_model


def main():
    seed, count = int(sys.argv[1]), int(sys.argv[2])
    rng = random.Random(seed)
    tally = {'models': 0, 'R0>1': 0, 'I1': 0, 'I2': 0, 'I3': 0, 'ia2': 0, 'ia_small_n<1_stable': 0,
             'ia_large_n>1_unstable': 0, 'ia_R0<1_one_root_n>1': 0}
    for _ in range(count):
        m = random_model(rng)
        if m.Lam == 0 or m.Rv == 0:
            continue
        tally['models'] += 1
        n, R, L, gr, gs = m.n, m.Rv, m.Lam, m.gr, m.gs
        al, d, ell = dot(m.a, m.i0), dot(m.delta, m.i0), sum(m.i0)
        assert m.fa_coef() == R * (L / (gr + L) * al + d + L * ell)
        tally['I1'] += 1
        c2, c1, c0, _, _, _ = m.ia_quadratic()

        def Q(x, c2=c2, c1=c1, c0=c0):
            return c2 * x * x + c1 * x + c0

        if d > 0:
            assert Q(L / d) == -gr * R * L * L * ell / d
            assert Q(0) == L * (L + gr) * (R - 1 / m.sd)
            assert Q((L + gr) / d) == gr * (gs + R * al * (L + gr) / d)
            tally['I3'] += 1
        if m.R0 <= 1:
            if d > 0 and gr > 0 and m.R0 < 1 and c2 > 0:
                disc = float(c1 * c1 - 4 * c2 * c0)
                roots = [(-float(c1) + sg * disc ** 0.5) / (2 * float(c2)) for sg in (-1, 1)]
                inside = [x for x in roots if 0 < x < float((L + gr) / d)]
                if len(inside) == 1 and inside[0] > float(L / d):
                    tally['ia_R0<1_one_root_n>1'] += 1
            continue
        tally['R0>1'] += 1
        s, i, r = m.fa_ee()
        J = m.fa_jac(s, i, r)
        sign = (-1) ** n
        dV = det(m.V)
        assert det(J) == sign * dV * L * m.v0 * (m.R0 - 1)
        sdBV = [[m.sd * m.B[k][j] - m.V[k][j] for j in range(n)] for k in range(n)]
        assert det(J) == -L * m.v0 * det(sdBV)
        tally['I2'] += 1
        if d > 0 and gr > 0:
            disc = float(c1 * c1 - 4 * c2 * c0)
            roots = sorted((-float(c1) + sg * disc ** 0.5) / (2 * float(c2)) for sg in (-1, 1))
            # exact: convex Q (c2 > 0) with Q(0) > 0 > Q(L/d) and Q(top) >= 0
            assert c2 > 0 and Q(0) > 0 and Q(L / d) < 0 and Q((L + gr) / d) >= 0
            if Q((L + gr) / d) == 0:
                continue
            tally['ia2'] += 1
            fl = Model([[float(y) for y in row] for row in m.A], [float(y) for y in m.alpha],
                       [float(y) for y in m.b], [float(y) for y in m.delta], float(L), float(gr), float(gs))
            for k, x in enumerate(roots):
                if not 0 < x < float((L + gr) / d) * (1 - 1e-9):
                    continue  # float root collapsed onto the endpoint; exact signs above still hold
                s2, i2, r2 = fl.ia_point(x)
                ntot = s2 + sum(i2) + r2
                mr = np.linalg.eigvals(np.array(fl.ia_jac(s2, i2, r2))).real.max()
                if k == 0 and ntot < 1 and mr < 0:
                    tally['ia_small_n<1_stable'] += 1
                if k == 1 and ntot > 1 and mr > 0:
                    tally['ia_large_n>1_unstable'] += 1
    print('ALL ASSERTIONS PASSED', tally)


if __name__ == '__main__':
    main()
