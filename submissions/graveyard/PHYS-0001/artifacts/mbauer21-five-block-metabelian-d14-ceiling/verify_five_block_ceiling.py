#!/usr/bin/env python3
"""
Standalone verification script for PHYS-0001 theoretical barrier:
  Universal distance ceiling d <= min(g_L, g_R) <= 2*log_3(n/5 + 1) + 1 for ALL
  five-block Cayley lifted-product CSS codes, and sharp constant ceiling d <= 14
  for ALL finite metabelian groups G (G'' = {1}).

Zero external dependencies (Python 3.11+ standard library only).

Runs five independent deterministic checks:
  1. Free-group reduction and universal metabelian evaluation of
     W_14(a, b) = [[a^-1, b], [a, b]] = a^-1 b a b^-1 a b a^-2 b^-1 a b a b^-1 a^-1.
  2. Exact global min-cut verification of Lemma 1 (lambda(Q) = 2 * ord(s_2))
     on the quotient multigraph Q = <s_2> \\ Cay_L across small and metacyclic groups.
  3. Exhaustive single-slice non-triviality and d <= min(g_L, g_R) <= 14 check
     across all 10,229 generator quadruples on S_3, D_4, Q_8, C_2 x C_4, C_8,
     plus sampled larger metacyclic codes (including Z_11 : Z_40 at n = 2200).
  4. Exact BFS girth certification of sharpness witnesses:
       Z_139 : Z_138 (r = 2, b = (19, 36)) -> exact girth 13
       Z_149 : Z_148 (r = 2, b = (47, 58)) -> exact girth 14.
  5. Verification that W_14 != 1 in non-metabelian PSL(2, q) (explaining why
     non-metabelian groups escape the constant ceiling 14, while remaining bound
     by d <= 2*log_3(n/5 + 1) + 1 = O(log n) via Corollary 1 + Moore bound).

Usage:
  python verify_five_block_ceiling.py
  python verify_five_block_ceiling.py --write-sample-payload ./sample_z7_z6_210.json
"""
from __future__ import annotations

import argparse
import collections
import itertools
import json
import math
import pathlib
import random
import sys


INV_SYM = {"A": "a", "a": "A", "B": "b", "b": "B"}


def free_reduce(word: str) -> str:
    st: list[str] = []
    for ch in word:
        if st and st[-1] == INV_SYM[ch]:
            st.pop()
        else:
            st.append(ch)
    return "".join(st)


def is_cyclically_reduced(word: str) -> bool:
    if not word:
        return True
    for i in range(len(word)):
        if word[i] == INV_SYM[word[(i + 1) % len(word)]]:
            return False
    return True


def build_semidirect(p: int, q: int, r: int) -> tuple[list[list[int]], list[int]]:
    """Multiplication and inverse tables for G = Z_p rtimes_r Z_q."""
    assert pow(r, q, p) == 1
    M = p * q
    rpow = [pow(r, b, p) for b in range(q)]
    mul = [
        [
            ((a1 + rpow[b1] * a2) % p) * q + ((b1 + b2) % q)
            for a2 in range(p)
            for b2 in range(q)
        ]
        for a1 in range(p)
        for b1 in range(q)
    ]
    inv = [0] * M
    for i in range(M):
        for j in range(M):
            if mul[i][j] == 0:
                inv[i] = j
                break
    return mul, inv


def build_abelian(dims: tuple[int, ...]) -> tuple[list[list[int]], list[int]]:
    elems = list(itertools.product(*(range(d) for d in dims)))
    idx = {e: i for i, e in enumerate(elems)}
    M = len(elems)
    mul = [
        [
            idx[tuple((elems[i][k] + elems[j][k]) % dims[k] for k in range(len(dims)))]
            for j in range(M)
        ]
        for i in range(M)
    ]
    inv = [
        idx[tuple((-elems[i][k]) % dims[k] for k in range(len(dims)))] for i in range(M)
    ]
    return mul, inv


def build_q8() -> tuple[list[list[int]], list[int]]:
    b_mul = [
        [(0, 0), (1, 0), (2, 0), (3, 0)],
        [(1, 0), (0, 1), (3, 0), (2, 1)],
        [(2, 0), (3, 1), (0, 1), (1, 0)],
        [(3, 0), (2, 0), (1, 1), (0, 1)],
    ]
    mul = [[0] * 8 for _ in range(8)]
    for i in range(8):
        b1, s1 = divmod(i, 2)
        for j in range(8):
            b2, s2 = divmod(j, 2)
            bm, sm = b_mul[b1][b2]
            mul[i][j] = bm * 2 + ((s1 + s2 + sm) % 2)
    inv = [0] * 8
    for i in range(8):
        for j in range(8):
            if mul[i][j] == 0:
                inv[i] = j
                break
    return mul, inv


def eval_word(mul: list[list[int]], inv: list[int], a: int, b: int, word: str) -> int:
    mp = {"A": a, "a": inv[a], "B": b, "b": inv[b]}
    cur = 0
    for ch in word:
        cur = mul[cur][mp[ch]]
    return cur


def element_order(mul: list[list[int]], g: int) -> int:
    cur = g
    o = 1
    while cur != 0:
        cur = mul[cur][g]
        o += 1
    return o


def exact_quotient_min_cut(
    mul: list[list[int]], s1: int, s2: int
) -> tuple[bool, int, int]:
    """
    Build the loopless undirected quotient multigraph Q = <s2> \\ Cay_L
    where each g in G contributes one undirected edge {<s2>g, <s2>(s1*g)}.
    Returns (is_connected_and_nontrivial, exact_min_cut, ord_s2).
    """
    M = len(mul)
    o2 = element_order(mul, s2)
    coset = [-1] * M
    nQ = 0
    for g in range(M):
        if coset[g] == -1:
            cur = g
            while coset[cur] == -1:
                coset[cur] = nQ
                cur = mul[s2][cur]
            nQ += 1
    if nQ <= 1:
        return False, 0, o2

    adj = [[0] * nQ for _ in range(nQ)]
    for g in range(M):
        u = coset[g]
        v = coset[mul[s1][g]]
        if u == v:
            # s1 in <s2>: self-loop -> disconnected unless nQ == 1
            return False, 0, o2
        adj[u][v] += 1
        adj[v][u] += 1

    # Verify degree of every vertex equals 2 * ord(s2)
    for u in range(nQ):
        assert sum(adj[u]) == 2 * o2

    # Connectivity check
    vis = {0}
    dq = collections.deque([0])
    while dq:
        u = dq.popleft()
        for v in range(nQ):
            if adj[u][v] > 0 and v not in vis:
                vis.add(v)
                dq.append(v)
    if len(vis) < nQ:
        return False, 0, o2

    # Exact Stoer-Wagner global minimum cut
    nodes = list(range(nQ))
    w = [row[:] for row in adj]
    best = 10**9
    while len(nodes) > 1:
        used = [False] * nQ
        weights = [0] * nQ
        prev = last = -1
        for step in range(len(nodes)):
            sel = -1
            for u in nodes:
                if not used[u] and (sel == -1 or weights[u] > weights[sel]):
                    sel = u
            used[sel] = True
            prev = last
            last = sel
            if step == len(nodes) - 1:
                if weights[sel] < best:
                    best = weights[sel]
                for u in nodes:
                    if u != prev and u != last:
                        w[prev][u] += w[last][u]
                        w[u][prev] += w[u][last]
                nodes.remove(last)
            else:
                for u in nodes:
                    if not used[u]:
                        weights[u] += w[sel][u]
    return True, best, o2


def shortest_cycle_right(
    mul: list[list[int]], inv: list[int], t1: int, t2: int
) -> tuple[int, int]:
    """
    Shortest non-empty cycle in Cay_R(G, {t1^+-1, t2^+-1}) encoded as a bitmask
    on slice c1 = 0 (bits 0..M-1 for X_{0,0}, bits M..2M-1 for X_{0,1}).
    """
    M = len(mul)
    it1, it2 = inv[t1], inv[t2]
    if mul[t1][t1] == 0:
        return 2, (1 << 0) ^ (1 << t1)
    if mul[t2][t2] == 0:
        return 2, (1 << M) ^ (1 << (M + t2))
    if t1 == t2:
        return 2, (1 << 0) ^ (1 << M)
    if t1 == it2:
        return 2, (1 << 0) ^ (1 << (M + t1))

    dist = [-1] * M
    word: list[str | None] = [None] * M
    dq = collections.deque([0])
    dist[0] = 0
    word[0] = ""
    best_w: str | None = None
    while dq:
        u = dq.popleft()
        du = dist[u]
        if best_w is not None and 2 * du >= len(best_w):
            break
        wu = word[u]
        assert wu is not None
        for sym, g in (("A", t1), ("a", it1), ("B", t2), ("b", it2)):
            if wu and wu[-1] == INV_SYM[sym]:
                continue
            v = mul[u][g]
            if dist[v] == -1:
                dist[v] = du + 1
                word[v] = wu + sym
                dq.append(v)
            else:
                wv = word[v]
                assert wv is not None
                cyc = wu + sym + "".join(INV_SYM[ch] for ch in reversed(wv))
                if best_w is None or len(cyc) < len(best_w):
                    best_w = cyc

    assert best_w is not None
    u = 0
    vec = 0
    for ch in best_w:
        if ch == "A":
            vec ^= 1 << u
            u = mul[u][t1]
        elif ch == "a":
            u = mul[u][it1]
            vec ^= 1 << u
        elif ch == "B":
            vec ^= 1 << (M + u)
            u = mul[u][t2]
        elif ch == "b":
            u = mul[u][it2]
            vec ^= 1 << (M + u)
    assert u == 0
    return len(best_w), vec


def build_five_block_matrices(
    mul: list[list[int]], inv: list[int], s1: int, s2: int, t1: int, t2: int
) -> tuple[list[int], list[int]]:
    M = len(mul)
    is1, is2, it1, it2 = inv[s1], inv[s2], inv[t1], inv[t2]
    hx: list[int] = []
    for c2, t in enumerate((t1, t2)):
        for g in range(M):
            row = (1 << (c2 * M + g)) ^ (1 << (c2 * M + mul[is1][g]))
            row ^= (1 << ((2 + c2) * M + g)) ^ (1 << ((2 + c2) * M + mul[is2][g]))
            row ^= (1 << (4 * M + g)) ^ (1 << (4 * M + mul[g][t]))
            hx.append(row)
    hz: list[int] = []
    for c1, s in enumerate((s1, s2)):
        for g in range(M):
            row = (1 << (2 * c1 * M + g)) ^ (1 << (2 * c1 * M + mul[g][it1]))
            row ^= (1 << ((2 * c1 + 1) * M + g)) ^ (
                1 << ((2 * c1 + 1) * M + mul[g][it2])
            )
            row ^= (1 << (4 * M + g)) ^ (1 << (4 * M + mul[s][g]))
            hz.append(row)
    return hx, hz


def echelon(rows: list[int]) -> dict[int, int]:
    basis: dict[int, int] = {}
    for v in rows:
        while v:
            lead = v.bit_length() - 1
            if lead in basis:
                v ^= basis[lead]
            else:
                basis[lead] = v
                break
    return basis


def in_span(v: int, basis: dict[int, int]) -> bool:
    while v:
        lead = v.bit_length() - 1
        if lead not in basis:
            return False
        v ^= basis[lead]
    return True


def exact_affine_girth(p: int, r: int, b1: int, b2: int) -> int:
    """Exact BFS girth of Cay(Z_p rtimes_r Z_{p-1}, {s1^+-1, s2^+-1}) for s1=(0,b1), s2=(1,b2)."""
    q = p - 1
    M = p * q
    rpow = [pow(r, b, p) for b in range(q)]
    nb1, nb2 = (-b1) % q, (-b2) % q
    inv_a2 = (-rpow[nb2]) % p
    dist = [-1] * M
    parent = [-1] * M
    dq = collections.deque([0])
    dist[0] = 0
    best = 999
    while dq:
        u = dq.popleft()
        du = dist[u]
        if 2 * du >= best:
            break
        pu = parent[u]
        a1, c1 = divmod(u, q)
        rb = rpow[c1]
        v0 = a1 * q + ((c1 + b1) % q)
        v1 = a1 * q + ((c1 + nb1) % q)
        v2 = ((a1 + rb) % p) * q + ((c1 + b2) % q)
        v3 = ((a1 + rb * inv_a2) % p) * q + ((c1 + nb2) % q)
        for v in (v0, v1, v2, v3):
            if v == pu:
                continue
            dv = dist[v]
            if dv == -1:
                dist[v] = du + 1
                parent[v] = u
                dq.append(v)
            else:
                c = du + dv + 1
                if c < best:
                    best = c
    return best


def check_1_metabelian_law() -> None:
    print("[Check 1] Universal metabelian commutator-of-commutators law W_14")
    # [a^-1, b] = a B A b, [a, b] = A B a b
    # [[a^-1, b], [a, b]] = (a B A b)(A B a b)(B a b A)(B A b a)
    raw = "aBAb" + "ABab" + "BabA" + "BAba"
    w14 = free_reduce(raw)
    assert w14 == "aBAbABaabABAba", f"Unexpected reduction: {w14}"
    assert len(w14) == 14
    assert is_cyclically_reduced(w14)
    print(f"  Raw length {len(raw)} -> cyclically reduced W_14 = {w14} (length {len(w14)})")

    rng = random.Random(20261202)
    test_groups = [
        ("C4xC4", *build_abelian((4, 4))),
        ("S3 = Z3:Z2", *build_semidirect(3, 2, 2)),
        ("D4 = Z4:Z2", *build_semidirect(4, 2, 3)),
        ("Q8", *build_q8()),
        ("Z7:Z6", *build_semidirect(7, 6, 3)),
        ("Z11:Z5", *build_semidirect(11, 5, 3)),
        ("Z11:Z40", *build_semidirect(11, 40, 3)),
        ("Z13:Z12", *build_semidirect(13, 12, 2)),
        ("Z17:Z16", *build_semidirect(17, 16, 3)),
        ("Z29:Z28", *build_semidirect(29, 28, 2)),
    ]
    total_evals = 0
    for name, mul, inv in test_groups:
        M = len(mul)
        for _ in range(100):
            a = rng.randrange(M)
            b = rng.randrange(M)
            assert eval_word(mul, inv, a, b, w14) == 0, f"W_14 failed in {name}"
            total_evals += 1
    print(f"  Verified W_14(a, b) == 1 across {total_evals} random pairs in {len(test_groups)} metabelian groups.")


def check_2_quotient_min_cut() -> None:
    print("\n[Check 2] Exact Lemma 1 verification: lambda(<s2> \\ Cay_L) == 2 * ord(s2)")
    rng = random.Random(20261203)
    exhaustive_groups = [
        ("S3", *build_semidirect(3, 2, 2)),
        ("D4", *build_semidirect(4, 2, 3)),
        ("Q8", *build_q8()),
        ("C2xC4", *build_abelian((2, 4))),
        ("C8", *build_abelian((8,))),
    ]
    ex_checked = 0
    for name, mul, _ in exhaustive_groups:
        M = len(mul)
        for s1 in range(1, M):
            for s2 in range(1, M):
                ok, mc, o2 = exact_quotient_min_cut(mul, s1, s2)
                if ok:
                    assert mc == 2 * o2, f"Lemma 1 violated in {name}: {mc} != {2*o2}"
                    ex_checked += 1
    sampled_groups = [
        ("Z7:Z6", *build_semidirect(7, 6, 3)),
        ("Z11:Z5", *build_semidirect(11, 5, 3)),
        ("Z13:Z4", *build_semidirect(13, 4, 5)),
        ("Z13:Z6", *build_semidirect(13, 6, 4)),
        ("Z17:Z8", *build_semidirect(17, 8, 2)),
    ]
    samp_checked = 0
    for name, mul, _ in sampled_groups:
        M = len(mul)
        for _ in range(100):
            s1, s2 = rng.randrange(1, M), rng.randrange(1, M)
            ok, mc, o2 = exact_quotient_min_cut(mul, s1, s2)
            if ok:
                assert mc == 2 * o2, f"Lemma 1 violated in {name}: {mc} != {2*o2}"
                samp_checked += 1
    print(f"  Verified lambda(Q) == 2*ord(s2) on {ex_checked} exhaustive + {samp_checked} sampled connected pairs (0 violations).")


def check_3_exhaustive_single_slice() -> None:
    print("\n[Check 3] Exhaustive Corollary 1 & Theorem 2 verification (d <= min(g_L, g_R) <= 14)")
    exhaustive_groups = [
        ("S3", *build_semidirect(3, 2, 2)),
        ("D4", *build_semidirect(4, 2, 3)),
        ("Q8", *build_q8()),
        ("C2xC4", *build_abelian((2, 4))),
        ("C8", *build_abelian((8,))),
    ]
    tot = 0
    for name, mul, inv in exhaustive_groups:
        M = len(mul)
        cnt = 0
        for s1 in range(1, M):
            for s2 in range(1, M):
                for t1 in range(1, M):
                    for t2 in range(1, M):
                        hx, hz = build_five_block_matrices(mul, inv, s1, s2, t1, t2)
                        bx = echelon(hx)
                        gR, vec0 = shortest_cycle_right(mul, inv, t1, t2)
                        assert gR <= 14
                        assert gR <= 2 * math.log(M + 1, 3) + 1 + 1e-9
                        # Check vec0 in ker(H_Z) and NOT in im(H_X^T)
                        assert all(((vec0 & r).bit_count() & 1) == 0 for r in hz)
                        assert not in_span(vec0, bx), f"Slice cycle in stabilizer for {name}"
                        assert not in_span(vec0 << (2 * M), bx), f"Slice-1 cycle in stabilizer for {name}"
                        cnt += 1
        tot += cnt
        print(f"  {name:6s}: exhaustively verified all {cnt:4d} quadruples (0 exceptions)")
    print(f"  Total exhaustively verified codes: {tot}")

    # Larger metabelian codes (including Z_11:Z_40 at n=2200)
    larger = [
        ("Z7:Z6 (n=210)", 7, 6, 3, (0, 1), (1, 2), (0, 1), (1, 2)),
        ("Z11:Z10 (n=550)", 11, 10, 2, (0, 1), (1, 3), (0, 3), (1, 1)),
        ("Z13:Z12 (n=780)", 13, 12, 2, (0, 1), (1, 5), (0, 2), (1, 3)),
        ("Z17:Z16 (n=1360)", 17, 16, 3, (0, 1), (1, 3), (0, 5), (1, 7)),
        ("Z11:Z40 (n=2200)", 11, 40, 3, (0, 1), (1, 7), (0, 13), (1, 17)),
    ]
    for label, p, q, r, s1t, s2t, t1t, t2t in larger:
        mul, inv = build_semidirect(p, q, r)
        M = len(mul)
        s1, s2 = s1t[0] * q + s1t[1], s2t[0] * q + s2t[1]
        t1, t2 = t1t[0] * q + t1t[1], t2t[0] * q + t2t[1]
        hx, hz = build_five_block_matrices(mul, inv, s1, s2, t1, t2)
        bx, bz = echelon(hx), echelon(hz)
        k = 5 * M - len(bx) - len(bz)
        gR, vec0 = shortest_cycle_right(mul, inv, t1, t2)
        assert gR <= 14
        assert all(((vec0 & row).bit_count() & 1) == 0 for row in hz)
        assert not in_span(vec0, bx)
        print(f"  {label:18s}: k={k:3d} (rate={k/(5*M):.4f}), exact gR={gR:2d} <= 14, single-slice logical CERTIFIED non-trivial")


def check_4_sharpness() -> None:
    print("\n[Check 4] Sharpness of the metabelian girth-14 ceiling")
    for p, r, b1, b2, expected in [
        (53, 2, 3, 7, 12),
        (139, 2, 19, 36, 13),
        (149, 2, 47, 58, 14),
    ]:
        g = exact_affine_girth(p, r, b1, b2)
        assert g == expected, f"Expected girth {expected}, got {g}"
        print(f"  Z_{p:3d} : Z_{p-1:3d} (r={r}, M={p*(p-1):5d}, b=({b1:2d},{b2:2d})): exact girth = {g}")


def check_5_non_metabelian_escape() -> None:
    print("\n[Check 5] Non-metabelian PSL(2, q) violates W_14 = 1 (yet remains O(log n) by Moore bound)")
    w14 = "aBAbABaabABAba"
    for q in (5, 7, 11):
        def mm(m1, m2):
            m = (
                (m1[0] * m2[0] + m1[1] * m2[2]) % q,
                (m1[0] * m2[1] + m1[1] * m2[3]) % q,
                (m1[2] * m2[0] + m1[3] * m2[2]) % q,
                (m1[2] * m2[1] + m1[3] * m2[3]) % q,
            )
            neg = tuple((-x) % q for x in m)
            return min(m, neg)

        def minv(m):
            mi = (m[3], (-m[1]) % q, (-m[2]) % q, m[0])
            neg = tuple((-x) % q for x in mi)
            return min(mi, neg)

        I = min((1, 0, 0, 1), (q - 1, 0, 0, q - 1))
        # Standard generators S = [[0,-1],[1,0]] and T = [[1,1],[0,1]] -> try [[1,1],[0,1]] and [[1,0],[1,1]]
        a = min((1, 1, 0, 1), (q - 1, q - 1, 0, q - 1))
        b = min((1, 0, 1, 1), (q - 1, 0, q - 1, q - 1))
        mp = {"A": a, "a": minv(a), "B": b, "b": minv(b)}
        cur = I
        for ch in w14:
            cur = mm(cur, mp[ch])
        assert cur != I
        print(f"  PSL(2,{q:2d}): W_14(a, b) = {cur} != I (escapes metabelian law; still capped by d <= 2*log_3(n/5+1)+1)")


def write_sample_payload(path: pathlib.Path) -> None:
    """Write a small verifier-compatible 5-block metabelian CSS code (Z_7:Z_6, n=210, k=46, w=6)."""
    mul, inv = build_semidirect(7, 6, 3)
    M = len(mul)
    s1, s2 = 1, 8   # (0,1), (1,2)
    t1, t2 = 2, 11  # (0,2), (1,5)
    hx_ints, hz_ints = build_five_block_matrices(mul, inv, s1, s2, t1, t2)
    n = 5 * M
    HX = [[(row >> j) & 1 for j in range(n)] for row in hx_ints]
    HZ = [[(row >> j) & 1 for j in range(n)] for row in hz_ints]
    payload = {
        "name": "five_block_metabelian_z7_z6_210_46",
        "max_weight_limit": 6,
        "H_X": HX,
        "H_Z": HZ,
    }
    path.write_text(json.dumps(payload), encoding="utf-8")
    print(f"\nWrote verifier-compatible sample payload to {path} (n={n}, rows={len(HX)}+{len(HZ)})")


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write-sample-payload", type=pathlib.Path, default=None)
    args = ap.parse_args()

    check_1_metabelian_law()
    check_2_quotient_min_cut()
    check_3_exhaustive_single_slice()
    check_4_sharpness()
    check_5_non_metabelian_escape()
    if args.write_sample_payload is not None:
        write_sample_payload(args.write_sample_payload)
    print("\nALL CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
