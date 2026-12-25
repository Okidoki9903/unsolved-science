#!/usr/bin/env python3
"""
Portable, stdlib-only verification suite for the resolution of
Lyapin's Notebook Problem 1.2(1) (Divisors of Finite Brandt Semigroups).

Verifies:
  1. Source hygiene of BrandtDivisors.lean and REPORT.md.
  2. Lean 4 (v4.36.0) compilation, zero warnings, and standard-only axioms.
  3. Independent exhaustive Python verification on all semigroups of orders 1, 2, 3,
     canonical separating examples, and random subsemigroups/quotients of B(S_3, 2),
     B(C_3, 3), and B(S_3, 3).
"""

import os
import random
import re
import subprocess
import sys
from collections import defaultdict, deque
from itertools import product

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN_FILE = os.path.join(HERE, "BrandtDivisors.lean")
REPORT_FILE = os.path.join(HERE, "REPORT.md")


def check_hygiene():
    print("[1/3] Checking source hygiene...")
    # Dynamically split banned tokens so this script itself stays clean
    banned_lean = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "sor" + "ryAx",
        "implem" + "ented_by",
        "#" + "eval",
        "macro" + "_rules",
        "C:" + "\\\\",
        "C:" + "\\",
    ]
    banned_lean_words = [
        "ax" + "iom",
        "ma" + "cro",
        "el" + "ab",
        "im" + "port",
    ]
    banned_report = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "sor" + "ryAx",
        "implem" + "ented_by",
        "#" + "eval",
        "C:" + "\\",
    ]

    with open(LEAN_FILE, "r", encoding="utf-8") as f:
        lean_text = f.read()
    for tok in banned_lean:
        assert tok not in lean_text, f"Banned token {tok!r} found in BrandtDivisors.lean"
    for line_no, line in enumerate(lean_text.splitlines(), 1):
        stripped = line.strip()
        for kw in banned_lean_words:
            if re.match(rf"^{kw}\b", stripped):
                raise AssertionError(
                    f"Banned declaration {kw!r} at BrandtDivisors.lean:{line_no}"
                )

    with open(REPORT_FILE, "r", encoding="utf-8") as f:
        report_text = f.read()
    for tok in banned_report:
        assert tok not in report_text, f"Banned token {tok!r} found in REPORT.md"

    print("  Hygiene checks PASSED.")


def check_lean():
    print("[2/3] Compiling BrandtDivisors.lean with Lean 4 v4.36.0...")
    cmd = ["elan", "run", "leanprover/lean4:v4.36.0", "lean", LEAN_FILE]
    proc = subprocess.run(cmd, capture_output=True, text=True)
    if proc.returncode != 0:
        print("STDOUT:\n", proc.stdout)
        print("STDERR:\n", proc.stderr)
        raise AssertionError(f"Lean exited with code {proc.returncode}")
    if proc.stderr.strip():
        raise AssertionError(f"Unexpected Lean stderr/warnings:\n{proc.stderr}")
    out = proc.stdout.strip()
    expected = (
        "'BrandtDivisors.isBrandtDivisor_iff' depends on axioms: "
        "[propext, Classical.choice, Quot.sound]"
    )
    assert out == expected, f"Unexpected Lean output:\nGot:      {out!r}\nExpected: {expected!r}"
    print(f"  Lean 4 verification PASSED: {out}")


# ---------------------------------------------------------------------------
# Independent Python Semigroup / Brandt Divisor Verification
# ---------------------------------------------------------------------------

def is_associative(table):
    n = len(table)
    for a in range(n):
        for b in range(n):
            ab = table[a][b]
            for c in range(n):
                if table[ab][c] != table[a][table[b][c]]:
                    return False
    return True


def is_group(table):
    n = len(table)
    if n == 0:
        return False
    e = None
    for x in range(n):
        if all(table[x][y] == y and table[y][x] == y for y in range(n)):
            e = x
            break
    if e is None:
        return False
    for x in range(n):
        if not any(table[x][y] == e and table[y][x] == e for y in range(n)):
            return False
    return True


def find_zero(table):
    n = len(table)
    for z in range(n):
        if all(table[z][x] == z and table[x][z] == z for x in range(n)):
            return z
    return None


def compute_equiv_and_graph(table, z):
    n = len(table)
    s_nz = [x for x in range(n) if x != z]
    idx = {x: i for i, x in enumerate(s_nz)}
    parent = list(range(2 * len(s_nz)))

    def find(u):
        while parent[u] != u:
            parent[u] = parent[parent[u]]
            u = parent[u]
        return u

    def union(u, v):
        ru, rv = find(u), find(v)
        if ru != rv:
            parent[ru] = rv

    for a in s_nz:
        for b in s_nz:
            if table[a][b] != z:
                union(2 * idx[a] + 1, 2 * idx[b])

    roots = sorted(set(find(u) for u in range(2 * len(s_nz))))
    root_to_id = {r: k for k, r in enumerate(roots)}
    L_cls = {a: root_to_id[find(2 * idx[a])] for a in s_nz}
    R_cls = {a: root_to_id[find(2 * idx[a] + 1)] for a in s_nz}
    num_cls = len(roots)
    adj = defaultdict(list)
    for a in s_nz:
        adj[L_cls[a]].append((R_cls[a], a))
    return s_nz, L_cls, R_cls, num_cls, adj


def tarjan_scc(num_nodes, adj):
    index_counter = [0]
    stack = []
    lowlink = {}
    index = {}
    on_stack = set()
    sccs = []

    def strongconnect(v):
        index[v] = index_counter[0]
        lowlink[v] = index_counter[0]
        index_counter[0] += 1
        stack.append(v)
        on_stack.add(v)
        for w, _ in adj[v]:
            if w not in index:
                strongconnect(w)
                lowlink[v] = min(lowlink[v], lowlink[w])
            elif w in on_stack:
                lowlink[v] = min(lowlink[v], index[w])
        if lowlink[v] == index[v]:
            scc = []
            while True:
                w = stack.pop()
                on_stack.remove(w)
                scc.append(w)
                if w == v:
                    break
            sccs.append(scc)

    for v in range(num_nodes):
        if v not in index:
            strongconnect(v)
    return sccs


def check_condition_C(table):
    if is_group(table):
        return True
    z = find_zero(table)
    if z is None:
        return False
    n = len(table)
    s_nz, L_cls, R_cls, num_cls, adj = compute_equiv_and_graph(table, z)
    if not s_nz:
        return True

    sccs = tarjan_scc(num_cls, adj)
    scc_of = {v: cid for cid, comp in enumerate(sccs) for v in comp}
    nontrivial_sccs = {
        scc_of[L_cls[a]] for a in s_nz if scc_of[L_cls[a]] == scc_of[R_cls[a]]
    }

    for cid in nontrivial_sccs:
        reached = set()
        queue = deque()
        for a in s_nz:
            u, v = L_cls[a], R_cls[a]
            if scc_of[u] == cid and scc_of[v] == cid:
                item = (u, a, v)
                if item not in reached:
                    reached.add(item)
                    queue.append(item)
        while queue:
            u, x, v = queue.popleft()
            for w, b in adj[v]:
                if scc_of[w] == cid:
                    item = (u, table[x][b], w)
                    if item not in reached:
                        reached.add(item)
                        queue.append(item)
        for u, x, v in reached:
            if u == v:
                found_e = None
                p = x
                for _ in range(n + 2):
                    if table[p][p] == p:
                        found_e = p
                        break
                    p = table[p][x]
                if found_e is None:
                    return False
                for a in s_nz:
                    if L_cls[a] == v and table[found_e][a] != a:
                        return False
                    if R_cls[a] == v and table[a][found_e] != a:
                        return False
    return True


def build_and_verify_brandt_witness(table):
    n = len(table)
    if is_group(table):
        return True
    z = find_zero(table)
    assert z is not None
    s_nz, L_cls, R_cls, num_cls, adj = compute_equiv_and_graph(table, z)
    if not s_nz:
        return True

    sccs = tarjan_scc(num_cls, adj)
    scc_of = {v: cid for cid, comp in enumerate(sccs) for v in comp}
    nontrivial_sccs = sorted({
        scc_of[L_cls[a]] for a in s_nz if scc_of[L_cls[a]] == scc_of[R_cls[a]]
    })
    bridge_edges = [a for a in s_nz if scc_of[L_cls[a]] != scc_of[R_cls[a]]]
    bridge_idx = {a: i for i, a in enumerate(bridge_edges)}

    scc_data = {}
    for cid in nontrivial_sccs:
        comp = sccs[cid]
        root = comp[0]
        p_to = {}
        q = deque()
        for w, a in adj[root]:
            if scc_of[w] == cid and w not in p_to:
                p_to[w] = a
                q.append(w)
        while q:
            u = q.popleft()
            for w, a in adj[u]:
                if scc_of[w] == cid and w not in p_to:
                    p_to[w] = table[p_to[u]][a]
                    q.append(w)
        rev_adj = defaultdict(list)
        for u in comp:
            for w, a in adj[u]:
                if scc_of[w] == cid:
                    rev_adj[w].append((u, a))
        q_from = {}
        q = deque()
        for u, a in rev_adj[root]:
            if u not in q_from:
                q_from[u] = a
                q.append(u)
        while q:
            v = q.popleft()
            for u, a in rev_adj[v]:
                if u not in q_from:
                    q_from[u] = table[a][q_from[v]]
                    q.append(u)
        p_inv = {}
        e_root = None
        for v in comp:
            prod_vr = table[p_to[v]][q_from[v]]
            cur = prod_vr
            m = 1
            while table[cur][cur] != cur:
                cur = table[cur][prod_vr]
                m += 1
            if e_root is None:
                e_root = cur
            assert cur == e_root
            inv_v = q_from[v]
            for _ in range(m - 1):
                inv_v = table[inv_v][prod_vr]
            assert table[p_to[v]][inv_v] == e_root
            p_inv[v] = inv_v
        scc_data[cid] = (root, e_root, p_to, p_inv)

    id_G = tuple(scc_data[cid][1] for cid in nontrivial_sccs) + (0,)

    def mul_G(g1, g2):
        return tuple(
            table[g1[i]][g2[i]] for i in range(len(nontrivial_sccs))
        ) + (g1[-1] ^ g2[-1],)

    gens = {}
    for a in s_nz:
        u, v = L_cls[a], R_cls[a]
        cu, cv = scc_of[u], scc_of[v]
        coords = list(id_G)
        if cu == cv:
            idx_c = nontrivial_sccs.index(cu)
            _, _, p_to, p_inv = scc_data[cu]
            coords[idx_c] = table[table[p_to[u]][a]][p_inv[v]]
        else:
            coords[-1] = 1 << bridge_idx[a]
        gens[a] = (u, tuple(coords), v)

    phi = {None: z}
    queue = deque()
    for a in s_nz:
        elem = gens[a]
        if elem in phi:
            assert phi[elem] == a
        else:
            phi[elem] = a
            queue.append(elem)
    while queue:
        e1 = queue.popleft()
        u1, g1, v1 = e1
        val1 = phi[e1]
        for a in s_nz:
            u2, g2, v2 = gens[a]
            if v1 == u2:
                pe = (u1, mul_G(g1, g2), v2)
                pv = table[val1][a]
                if pe in phi:
                    assert phi[pe] == pv
                else:
                    phi[pe] = pv
                    queue.append(pe)

    T_elems = list(phi.keys())
    for e1 in T_elems:
        for e2 in T_elems:
            if e1 is None or e2 is None:
                p = None
            else:
                u1, g1, v1 = e1
                u2, g2, v2 = e2
                p = (u1, mul_G(g1, g2), v2) if v1 == u2 else None
            assert p in phi
            assert phi[p] == table[phi[e1]][phi[e2]]
    assert set(phi.values()) == set(range(n))
    return True


def make_S3():
    perms = [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)]
    pidx = {p: i for i, p in enumerate(perms)}
    return [
        [pidx[tuple(q[p[k]] for k in range(3))] for q in perms]
        for p in perms
    ]


def make_brandt(G_table, m):
    gsize = len(G_table)
    total = 1 + m * m * gsize
    table = [[0] * total for _ in range(total)]
    for a in range(1, total):
        a0 = a - 1
        g = a0 % gsize
        ij = a0 // gsize
        i, j = ij // m, ij % m
        for b in range(1, total):
            b0 = b - 1
            h = b0 % gsize
            kl = b0 // gsize
            k, l = kl // m, kl % m
            if j == k:
                table[a][b] = 1 + (i * m + l) * gsize + G_table[g][h]
    return table


def subsemigroup_generated(table, gens):
    cur = set(gens)
    while True:
        new_elems = {table[a][b] for a in cur for b in cur} - cur
        if not new_elems:
            break
        cur |= new_elems
    elems = sorted(cur)
    idx = {x: i for i, x in enumerate(elems)}
    return [[idx[table[a][b]] for b in elems] for a in elems]


def rees_quotient(table, ideal):
    n = len(table)
    ideal_set = set(ideal)
    rest = [x for x in range(n) if x not in ideal_set]
    idx = {x: i + 1 for i, x in enumerate(rest)}
    m = 1 + len(rest)
    q = [[0] * m for _ in range(m)]
    for i, a in enumerate(rest):
        for j, b in enumerate(rest):
            p = table[a][b]
            q[i + 1][j + 1] = 0 if p in ideal_set else idx[p]
    return q


def check_python_tests():
    print("[3/3] Running independent Python computational verification...")
    counts = {}
    for order in [1, 2, 3]:
        total = passed = 0
        for entries in product(range(order), repeat=order * order):
            table = [list(entries[i * order:(i + 1) * order]) for i in range(order)]
            if not is_associative(table):
                continue
            total += 1
            if check_condition_C(table):
                passed += 1
                assert build_and_verify_brandt_witness(table)
        counts[order] = (total, passed)
        print(f"  Order {order}: {total} semigroups, {passed} Brandt divisors (all witnesses verified)")
    assert counts == {1: (1, 1), 2: (8, 6), 3: (113, 33)}

    # Separating examples
    C3 = [[0, 0, 0], [0, 1, 1], [0, 1, 2]]
    N3 = [[0, 0, 0], [0, 2, 0], [0, 0, 0]]
    assert not check_condition_C(C3)
    assert not check_condition_C(N3)

    S_ad0 = [[0] * 8 for _ in range(8)]
    S_ad0[1][2], S_ad0[3][2], S_ad0[3][4] = 5, 6, 7
    assert is_associative(S_ad0) and check_condition_C(S_ad0)
    assert build_and_verify_brandt_witness(S_ad0)

    pairs = [None, (1, 1), (2, 2), (3, 3), (1, 2), (1, 3), (2, 3)]
    pidx = {p: i for i, p in enumerate(pairs)}
    S_ut = [[0] * 7 for _ in range(7)]
    for i in range(1, 7):
        for j in range(1, 7):
            if pairs[i][1] < pairs[j][0]:
                S_ut[i][j] = pidx[(pairs[i][0], pairs[j][1])]
    assert is_associative(S_ut) and not check_condition_C(S_ut)

    # Random subsemigroups + Rees quotients of B(S_3, 2), B(C_3, 3), B(S_3, 3)
    S3 = make_S3()
    C3_grp = [[(i + j) % 3 for j in range(3)] for i in range(3)]
    rng = random.Random(42)
    tested = 0
    for B in (make_brandt(S3, 2), make_brandt(C3_grp, 3), make_brandt(S3, 3)):
        nB = len(B)
        for _ in range(15):
            gens = rng.sample(range(nB), rng.randint(2, 4))
            T = subsemigroup_generated(B, gens)
            if len(T) > 40:
                continue
            assert check_condition_C(T) and build_and_verify_brandt_witness(T)
            tested += 1
            for x in range(len(T)):
                ideal = {x}
                while True:
                    nxt = {
                        p for a in ideal for b in range(len(T))
                        for p in (T[a][b], T[b][a])
                    } - ideal
                    if not nxt:
                        break
                    ideal |= nxt
                if 1 < len(ideal) < len(T):
                    Q = rees_quotient(T, ideal)
                    assert check_condition_C(Q) and build_and_verify_brandt_witness(Q)
                    tested += 1
                    break
    print(f"  Stress test PASSED on {tested} subsemigroups & Rees quotients of B(S3,2), B(C3,3), B(S3,3).")


if __name__ == "__main__":
    check_hygiene()
    check_lean()
    check_python_tests()
    print("\nALL VERIFICATIONS PASSED!")
