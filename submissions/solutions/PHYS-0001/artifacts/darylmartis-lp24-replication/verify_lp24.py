#!/usr/bin/env python3
"""Independent verification of the (2,4) lifted-product claims in
PR #2931 (SwordTM, PHYS-0001 reduction), from the construction as stated
in the submission summary / LPFamily.lean header -- NOT from the Lean proof.

Construction (all arithmetic in a finite group G):
  qubits: block1 (i, j, x), i,j in {0..3}, x in G  (16|G|)
          block2 (r, s, x), r,s in {0,1},  x in G  (4|G|), n = 20|G|
  X check (r, j, g): block1 (i, j, A[r][i]*g) for i in 0..3;
                     block2 (r, s, g*(B[s][j])^-1) for s in 0..1
  Z check (i, s, h): block1 (i, j, h*B[s][j]) for j in 0..3;
                     block2 (r, s, (A[r][i])^-1*h) for r in 0..1
Claims checked per instance (group G, base matrices A, B):
  C1  H_X * H_Z^T = 0 over GF(2)  (every X/Z overlap is even; in fact 0 or 2)
  C2  every X-check row weight == 6 and every Z-check row weight == 6
  C3  n == 20|G|
  C4  k = n - rank(H_X) - rank(H_Z) >= 4|G| and k/n >= 1/5
Groups: cyclic Z_l, C2xC2, S3, D4, Q8, A4 (abelian and non-abelian).
Base matrices: several random draws per group + degenerate cases
(all-identity, A == B, constant).
"""
import itertools
import random
import sys


# ---------- groups (elements are ints 0..n-1; mul/inv tables) ----------
class Group:
    def __init__(self, name, mul):
        self.name = name
        self.n = len(mul)
        self.mul = mul
        self.inv = [None] * self.n
        for a in range(self.n):
            for b in range(self.n):
                if mul[a][b] == 0:
                    self.inv[a] = b
        assert all(v is not None for v in self.inv), "no inverses"
        # sanity: associativity on a sample
        rng = random.Random(12345)
        for _ in range(2000):
            a, b, c = (rng.randrange(self.n) for _ in range(3))
            assert mul[mul[a][b]][c] == mul[a][mul[b][c]]

    def __repr__(self):
        return f"{self.name}(|G|={self.n})"


def cyclic(l):
    return Group(f"Z{l}", [[(a + b) % l for b in range(l)] for a in range(l)])


def c2xc2():
    return Group("C2xC2", [[(a ^ b) for b in range(4)] for a in range(4)])


def _perm_mul(p, q):
    # permutations as tuples; (p*q)[i] = p[q[i]]
    return tuple(p[q[i]] for i in range(3))


def s3():
    perms = list(itertools.permutations(range(3)))
    idx = {p: i for i, p in enumerate(perms)}
    mul = [[idx[_perm_mul(perms[a], perms[b])] for b in range(6)] for a in range(6)]
    return Group("S3", mul)


def d4():
    # (k, f): k in Z4 rotation, f in {0,1} reflection
    def enc(k, f):
        return k + 4 * f

    def mul_e(a, b):
        k1, f1 = a % 4, a // 4
        k2, f2 = b % 4, b // 4
        k = (k1 + (k2 if f1 == 0 else -k2)) % 4
        return enc(k, f1 ^ f2)

    return Group("D4", [[mul_e(a, b) for b in range(8)] for a in range(8)])


def q8():
    # (sign, unit): unit 0=1, 1=i, 2=j, 3=k ; sign 0=+, 1=-
    # unit product table: (unit, sign_flip)
    U = [
        [(0, 0), (1, 0), (2, 0), (3, 0)],
        [(1, 0), (0, 1), (3, 0), (2, 1)],
        [(2, 0), (3, 1), (0, 1), (1, 0)],
        [(3, 0), (2, 0), (1, 1), (0, 1)],
    ]

    def enc(s, u):
        return s * 4 + u

    def mul_e(a, b):
        s1, u1 = a // 4, a % 4
        s2, u2 = b // 4, b % 4
        u, flip = U[u1][u2]
        return enc(s1 ^ s2 ^ flip, u)

    return Group("Q8", [[mul_e(a, b) for b in range(8)] for a in range(8)])


def a4():
    perms = [p for p in itertools.permutations(range(4))
             if sum(1 for i in range(4) for j in range(i + 1, 4) if p[i] > p[j]) % 2 == 0]
    idx = {p: i for i, p in enumerate(perms)}
    n = len(perms)
    mul = [[idx[tuple(perms[a][perms[b][i]] for i in range(4))] for b in range(n)]
           for a in range(n)]
    return Group("A4", mul)


# ---------- (2,4) lifted-product construction ----------
def build(G, A, B):
    """A, B: 2x4 lists of group elements. Returns (HX_rows, HZ_rows) as
    lists of Python-int bitsets over n = 20|G| qubits, plus n."""
    nG = G.n
    mul, inv = G.mul, G.inv

    def q1(i, j, x):
        return (i * 4 + j) * nG + x

    def q2(r, s, x):
        return 16 * nG + (r * 2 + s) * nG + x

    n = 20 * nG
    HX = []
    for r in range(2):
        for j in range(4):
            for g in range(nG):
                bits = 0
                for i in range(4):
                    bits |= 1 << q1(i, j, mul[A[r][i]][g])
                for s in range(2):
                    bits |= 1 << q2(r, s, mul[g][inv[B[s][j]]])
                HX.append(bits)
    HZ = []
    for i in range(4):
        for s in range(2):
            for h in range(nG):
                bits = 0
                for j in range(4):
                    bits |= 1 << q1(i, j, mul[h][B[s][j]])
                for r in range(2):
                    bits |= 1 << q2(r, s, mul[inv[A[r][i]]][h])
                HZ.append(bits)
    return HX, HZ, n


def gf2_rank(rows):
    """Rank of a list of int bitsets over GF(2)."""
    basis = {}
    rank = 0
    for v in rows:
        x = v
        while x:
            p = x.bit_length() - 1
            if p in basis:
                x ^= basis[p]
            else:
                basis[p] = x
                rank += 1
                break
    return rank


def popcnt(x):
    return bin(x).count("1")


def check_instance(G, A, B, tag):
    HX, HZ, n = build(G, A, B)
    nG = G.n
    assert n == 20 * nG, "C3"
    # C2: row weights
    wx = [popcnt(r) for r in HX]
    wz = [popcnt(r) for r in HZ]
    assert len(HX) == 8 * nG and len(HZ) == 8 * nG
    w_ok = all(w == 6 for w in wx) and all(w == 6 for w in wz)
    # C1: overlaps even (and 0 or 2)
    overlaps = set()
    c1_ok = True
    for xr in HX:
        for zr in HZ:
            ov = popcnt(xr & zr)
            overlaps.add(ov)
            if ov % 2 != 0:
                c1_ok = False
    # C4: ranks and rate
    rx, rz = gf2_rank(HX), gf2_rank(HZ)
    k = n - rx - rz
    rate_ok = k >= 4 * nG and 5 * k >= n
    ok = w_ok and c1_ok and rate_ok
    print(f"  [{tag}] {G}: rows X={len(HX)} Z={len(HZ)} n={n} "
          f"wtX={'6' if all(w == 6 for w in wx) else wx} "
          f"wtZ={'6' if all(w == 6 for w in wz) else wz} "
          f"overlaps={sorted(overlaps)} rankX={rx} rankZ={rz} "
          f"k={k} (bar {4 * nG}) rate={k}/{n}={k / n:.4f} "
          f"-> {'PASS' if ok else 'FAIL'}")
    return ok


def main():
    groups = [cyclic(2), cyclic(3), cyclic(4), cyclic(5), cyclic(7), cyclic(8),
              cyclic(11), c2xc2(), s3(), d4(), q8(), a4()]
    rng = random.Random(20261201)
    total = 0
    passed = 0
    for G in groups:
        nG = G.n
        # degenerate: all identity
        A0 = [[0] * 4 for _ in range(2)]
        B0 = [[0] * 4 for _ in range(2)]
        total += 1
        passed += check_instance(G, A0, B0, "all-identity")
        # degenerate: A == B random
        A1 = [[rng.randrange(nG) for _ in range(4)] for _ in range(2)]
        total += 1
        passed += check_instance(G, A1, [row[:] for row in A1], "A==B")
        # random draws
        for t in range(5):
            A = [[rng.randrange(nG) for _ in range(4)] for _ in range(2)]
            B = [[rng.randrange(nG) for _ in range(4)] for _ in range(2)]
            total += 1
            passed += check_instance(G, A, B, f"random{t}")
    print(f"\n{passed}/{total} instances pass all of C1-C4")
    if passed != total:
        sys.exit(1)


if __name__ == "__main__":
    main()
