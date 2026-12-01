"""Exact rank-2 SIR-PH-FA example: does det J_ee = -det J_dfe (paper Prop. 3, item 2) survive rank(B) = 2?

A = [[-3,1],[1,-3]] (irreducible), delta = 0, Lam = 1, gr = gs = 0, B = [[5,4],[4,5]].
V and B commute: B V^{-1} has eigenvalues 3 (PF, eigenvector (1,1)) and 1/5, so Rv = R0 = 3 exactly.
"""
import os
import sys
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from model import det, matvec

L, gr, gs = Fr(1), Fr(0), Fr(0)
A = [[Fr(-3), Fr(1)], [Fr(1), Fr(-3)]]
B = [[Fr(5), Fr(4)], [Fr(4), Fr(5)]]
V = [[L - A[k][j] if k == j else -A[k][j] for j in range(2)] for k in range(2)]
b = [B[0][j] + B[1][j] for j in range(2)]
a = [-(A[0][j] + A[1][j]) for j in range(2)]
v0 = L + gr + gs
sd = (L + gr) / v0
R = Fr(3)
s = 1 / R
i0 = [Fr(1), Fr(1)]
M = [[s * B[k][j] - V[k][j] for j in range(2)] for k in range(2)]
assert matvec(M, i0) == [0, 0]
coef = sum(b[j] * i0[j] for j in range(2)) - R * gr / (gr + L) * sum(a[j] * i0[j] for j in range(2))
lam = L * (R - 1 / sd) / coef
i = [lam * x for x in i0]
r = (sum(a[j] * i[j] for j in range(2)) + gs * s) / (gr + L)
# fixed-point residuals
Bi = matvec(B, i)
res_s = L - s * sum(b[j] * i[j] for j in range(2)) - (L + gs) * s + gr * r
res_r = sum(a[j] * i[j] for j in range(2)) + gs * s - (gr + L) * r
assert res_s == 0 and res_r == 0 and matvec(M, i) == [0, 0]
J = [[-sum(b[j] * i[j] for j in range(2)) - (L + gs), -s * b[0], -s * b[1], gr],
     [Bi[0], M[0][0], M[0][1], 0],
     [Bi[1], M[1][0], M[1][1], 0],
     [gs, a[0], a[1], -(gr + L)]]
Jdfe = [[-(L + gs), -sd * b[0], -sd * b[1], gr],
        [0, sd * B[0][0] - V[0][0], sd * B[0][1] - V[0][1], 0],
        [0, sd * B[1][0] - V[1][0], sd * B[1][1] - V[1][1], 0],
        [gs, a[0], a[1], -(gr + L)]]
print('EE: s =', s, 'i =', i, 'r =', r)
print('det J_ee  =', det(J))
print('det J_dfe =', det(Jdfe), ' -> -det J_dfe =', -det(Jdfe))
print('rank-one formula (-1)^n detV Lam v0 (R0-1) =', det(V) * L * v0 * (sd * R - 1))
