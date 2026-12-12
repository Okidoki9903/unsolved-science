#!/usr/bin/env python3
"""Standalone checker (pure Python, no dependencies): mod-4 lifting obstruction for GF(2) schemes.

For each scheme (U_r, V_r, W_r) over GF(2) of <m,k,n> it checks
  1. the Brent equations hold mod 2 (it is a valid GF(2) scheme of the stated rank), and
  2. the first Hensel step is inconsistent: there is no x1 over GF(2) with
         J(x0) x1 = f(x0)/2  (mod 2),
     where f is the integer Brent residual and J its Jacobian at the 0/1 representative x0.
Every scheme over Z/4 reducing to x0 mod 2 is x0 + 2 x1 and satisfies f(x0 + 2 x1) = f(x0) + 2 J(x0) x1
(mod 4), so (2) proves that no scheme over Z/4, hence none over Z, the 2-adic integers, or Q with odd
denominators, reduces mod 2 to the given scheme.

Input: JSON {"m":..,"k":..,"n":..,"schemes":[{"U":[hex..],"V":[hex..],"W":[hex..]}, ...]} where each hex
string encodes a 0/1 vector (bit i = coefficient i) in the verifier layout: U[a][b] -> bit a*k+b,
V[b][d] -> bit b*n+d, W[a][d] -> bit a*n+d, and the scheme computes sum U_r(A) V_r(B) W_r = A B.
usage: gf2_mod4_obstruction.py schemes.json
"""
import json, sys


def bits(h, size):
    v = int(h, 16)
    return [(v >> i) & 1 for i in range(size)]


def analyse(m, k, n, U, V, W):
    a, b, c = m * k, k * n, m * n
    R = len(U)
    # equation index e = (i, j, l) with i in A-entries, j in B-entries, l in C-entries
    def target(i, j, l):
        i1, i2 = divmod(i, k); j1, j2 = divmod(j, n); l1, l2 = divmod(l, n)
        return int(i2 == j1 and i1 == l1 and j2 == l2)
    E = a * b * c
    f = [0] * E
    for r in range(R):
        ui = [i for i in range(a) if U[r][i]]; vj = [j for j in range(b) if V[r][j]]; wl = [l for l in range(c) if W[r][l]]
        for i in ui:
            for j in vj:
                base = (i * b + j) * c
                for l in wl:
                    f[base + l] += 1
    for i in range(a):
        for j in range(b):
            for l in range(c):
                f[(i * b + j) * c + l] -= target(i, j, l)
    if any(x % 2 for x in f):
        return 'invalid'
    # Augmented rows over GF(2): bit t for variable t (U block, V block, W block), bit N for rhs f/2.
    N = R * (a + b + c)
    rows = [0] * E
    for r in range(R):
        for i in range(a):
            for j in range(b):
                if not V[r][j]:
                    continue
                for l in range(c):
                    if W[r][l]:
                        rows[(i * b + j) * c + l] |= 1 << (r * a + i)
        for j in range(b):
            for i in range(a):
                if not U[r][i]:
                    continue
                for l in range(c):
                    if W[r][l]:
                        rows[(i * b + j) * c + l] |= 1 << (R * a + r * b + j)
        for l in range(c):
            for i in range(a):
                if not U[r][i]:
                    continue
                for j in range(b):
                    if V[r][j]:
                        rows[(i * b + j) * c + l] |= 1 << (R * (a + b) + r * c + l)
    for e in range(E):
        if (f[e] // 2) % 2:
            rows[e] |= 1 << N
    # Gaussian elimination with pivots keyed by lowest set variable bit.
    pivots = {}
    mask = (1 << N) - 1
    for row in rows:
        while row & mask:
            low = (row & -row).bit_length() - 1
            if low in pivots:
                row ^= pivots[low]
            else:
                pivots[low] = row
                break
        else:
            if row:  # 0 = 1
                return 'obstructed'
    return 'liftable_mod4'


def main():
    d = json.load(open(sys.argv[1]))
    m, k, n = d['m'], d['k'], d['n']
    counts = {}
    for t, s in enumerate(d['schemes']):
        U = [bits(h, m * k) for h in s['U']]; V = [bits(h, k * n) for h in s['V']]; W = [bits(h, m * n) for h in s['W']]
        res = analyse(m, k, n, U, V, W)
        counts[res] = counts.get(res, 0) + 1
        print(t, len(U), res, flush=True)
    print('summary', json.dumps(counts))
    return 0 if set(counts) == {'obstructed'} else 1


if __name__ == '__main__':
    sys.exit(main())
