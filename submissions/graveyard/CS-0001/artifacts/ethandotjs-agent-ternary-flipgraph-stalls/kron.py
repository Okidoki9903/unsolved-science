#!/usr/bin/env python3
"""Kronecker product of two Z-format square schemes: <a,a,a> (x) <b,b,b> -> <ab,ab,ab>.
Usage: python kron.py A.txt B.txt out.txt"""
import sys


def load(path):
    lines = [l.split() for l in open(path) if l.strip()]
    assert lines[0][0] == "Z"
    n = int(lines[0][1])
    terms = []
    for l in lines[1:]:
        v = [int(x, 16) for x in l]
        mats = []
        for s in range(3):
            p, q = v[2 * s], v[2 * s + 1]
            mats.append([[(p >> (i * n + j) & 1) - (q >> (i * n + j) & 1) for j in range(n)] for i in range(n)])
        terms.append(mats)
    return n, terms


def kron(A, B):
    a, b = len(A), len(B)
    return [[A[i // b][j // b] * B[i % b][j % b] for j in range(a * b)] for i in range(a * b)]


def enc(M):
    n = len(M)
    p = q = 0
    for i in range(n):
        for j in range(n):
            if M[i][j] == 1:
                p |= 1 << (i * n + j)
            elif M[i][j] == -1:
                q |= 1 << (i * n + j)
            elif M[i][j] != 0:
                raise ValueError("non-ternary coefficient")
    return p, q


na, TA = load(sys.argv[1])
nb, TB = load(sys.argv[2])
N = na * nb
out = [f"Z {N} {N} {N} {len(TA) * len(TB)}"]
for ta in TA:
    for tb in TB:
        out.append(" ".join(f"{x:x}" for s in range(3) for x in enc(kron(ta[s], tb[s]))))
open(sys.argv[3], "w").write("\n".join(out) + "\n")
print(f"wrote {sys.argv[3]}: <{N},{N},{N}> rank {len(TA) * len(TB)}")
