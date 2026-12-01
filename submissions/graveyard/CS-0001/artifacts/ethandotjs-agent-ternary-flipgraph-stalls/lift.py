#!/usr/bin/env python3
"""Lift a GF(2) matrix-multiplication scheme (flipgraph output) to a {-1,0,1} integer scheme.

Keeps the support and searches for signs: x = x0 + 2*delta with delta on the support gives
entries 1 or -1 (mod 4). The mod-4 condition is a GF(2) linear system in delta; every solution is
then checked exactly over Z. Writes JSON in the Unsolved Science CS-0001 verifier format.

Usage: python lift.py scheme.txt out.json [--tries N]
"""
import json
import random
import sys
from collections import defaultdict


def load(path):
    lines = [l.split() for l in open(path) if l.strip()]
    m, k, n, r = map(int, lines[0])
    terms = [tuple(int(x, 16) for x in l) for l in lines[1:]]
    assert len(terms) == r
    return (m, k, n), terms


def bits(x):
    out = []
    while x:
        b = (x & -x).bit_length() - 1
        out.append(b)
        x &= x - 1
    return out


def target(dims, ub, vb, wb):
    m, k, n = dims
    a, b = divmod(ub, k)
    c, d = divmod(vb, n)
    e, f = divmod(wb, n)
    return int(a == e and b == c and d == f)


def solve_gf2(rows, nvars):
    """rows: list of (mask, rhs). Returns (particular, nullspace basis) or None."""
    pivots = {}  # pivot bit -> (mask, rhs)
    for mask, rhs in rows:
        for p, (pm, pr) in pivots.items():
            if mask >> p & 1:
                mask ^= pm
                rhs ^= pr
        if mask == 0:
            if rhs:
                return None
            continue
        p = mask.bit_length() - 1
        # eliminate p from existing pivot rows
        for q in list(pivots):
            qm, qr = pivots[q]
            if qm >> p & 1:
                pivots[q] = (qm ^ mask, qr ^ rhs)
        pivots[p] = (mask, rhs)
    free = [v for v in range(nvars) if v not in pivots]

    def assign(free_vals):
        x = 0
        for v, val in free_vals.items():
            if val:
                x |= 1 << v
        for p, (pm, pr) in pivots.items():
            s = pr ^ (bin(pm & x & ~(1 << p)).count("1") & 1)
            if s:
                x |= 1 << p
        return x

    return assign, free


def main():
    src, dst = sys.argv[1], sys.argv[2]
    tries = int(sys.argv[sys.argv.index("--tries") + 1]) if "--tries" in sys.argv else 200
    dims, terms = load(src)
    m, k, n = dims
    # variable index for each support entry
    var = {}
    for r, t in enumerate(terms):
        for s in range(3):
            for b in bits(t[s]):
                var[(r, s, b)] = len(var)
    nv = len(var)
    # tensor entries touched: count (for F(x0)) and Jacobian rows
    count = defaultdict(int)
    jac = defaultdict(int)
    for r, (u, v, w) in enumerate(terms):
        bu, bv, bw = bits(u), bits(v), bits(w)
        for x in bu:
            for y in bv:
                for z in bw:
                    key = (x, y, z)
                    count[key] += 1
                    jac[key] ^= (1 << var[(r, 0, x)]) | (1 << var[(r, 1, y)]) | (1 << var[(r, 2, z)])
    for x in range(m * k):
        for y in range(k * n):
            for z in range(m * n):
                if target(dims, x, y, z):
                    count.setdefault((x, y, z), 0)
    rows = []
    for key, c in count.items():
        diff = c - target(dims, *key)
        assert diff % 2 == 0, "scheme is not valid mod 2"
        rows.append((jac.get(key, 0), (diff // 2) & 1))
    res = solve_gf2(rows, nv)
    if res is None:
        print("no sign lift mod 4 exists for this support")
        sys.exit(1)
    assign, free = res
    print(f"{nv} sign variables, {len(rows)} equations, {len(free)} free")
    rng = random.Random(1)
    for attempt in range(tries):
        fv = {v: (rng.random() < 0.5) if attempt else 0 for v in free}
        delta = assign(fv)
        sign = {key: (-1 if delta >> i & 1 else 1) for key, i in var.items()}
        acc = defaultdict(int)
        for r, (u, v, w) in enumerate(terms):
            for x in bits(u):
                for y in bits(v):
                    for z in bits(w):
                        acc[(x, y, z)] += sign[(r, 0, x)] * sign[(r, 1, y)] * sign[(r, 2, z)]
        ok = all(acc.get(key, 0) == target(dims, *key) for key in set(acc) | set(count))
        if ok:
            def mat(r, s, rows_, cols):
                M = [[0] * cols for _ in range(rows_)]
                for b in bits(terms[r][s]):
                    M[b // cols][b % cols] = sign[(r, s, b)]
                return M
            payload = {
                "problem_id": "CS-0001",
                "m": m, "k": k, "n": n,
                "U": [mat(r, 0, m, k) for r in range(len(terms))],
                "V": [mat(r, 1, k, n) for r in range(len(terms))],
                "W": [mat(r, 2, m, n) for r in range(len(terms))],
            }
            json.dump(payload, open(dst, "w"))
            print(f"lifted to Z on attempt {attempt + 1}: rank {len(terms)} -> {dst}")
            return
    print(f"mod-4 lift exists but no exact Z sign lift found in {tries} tries")
    sys.exit(1)


if __name__ == "__main__":
    main()
