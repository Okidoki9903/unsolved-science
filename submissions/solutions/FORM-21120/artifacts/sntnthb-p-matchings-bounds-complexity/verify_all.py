#!/usr/bin/env python3
"""Independent stdlib-only verification and Lean 4 audit for FORM-21120 (arXiv:1805.03334)."""

import itertools
import os
import re
import shutil
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN_FILE = os.path.join(HERE, "PMatchingsBoundsAndComplexity.lean")


def all_matchings(n, edges):
    m = len(edges)
    res = [frozenset()]

    def bt(idx, used, cur):
        for i in range(idx, m):
            u, v = edges[i]
            if u not in used and v not in used:
                nxt = cur | {i}
                res.append(frozenset(nxt))
                bt(i + 1, used | {u, v}, nxt)

    bt(0, set(), set())
    return res


def is_indep(adj, verts_list):
    vs = list(verts_list)
    for i in range(len(vs)):
        for j in range(i + 1, len(vs)):
            if vs[j] in adj[vs[i]]:
                return False
    return True


def is_indep_matching(adj, edges, M):
    me = [edges[i] for i in M]
    k = len(me)
    for bits in range(1 << k):
        X = [me[j][0] if (bits >> j) & 1 else me[j][1] for j in range(k)]
        if is_indep(adj, X):
            return True
    return False


def is_bip_matching(adj, edges, M):
    me = [edges[i] for i in M]
    k = len(me)
    for bits in range(1 << k):
        X = [me[j][0] if (bits >> j) & 1 else me[j][1] for j in range(k)]
        Y = [me[j][1] if (bits >> j) & 1 else me[j][0] for j in range(k)]
        if is_indep(adj, X) and is_indep(adj, Y):
            return True
    return False


def beta0(n, adj):
    for r in range(n, 0, -1):
        for comb in itertools.combinations(range(n), r):
            if is_indep(adj, comb):
                return r
    return 0


def clique_number(n, adj):
    comp = [set(range(n)) - adj[v] - {v} for v in range(n)]
    return beta0(n, comp)


def is_onbr_adj(n, adj, e1, e2):
    u1, v1 = e1
    u2, v2 = e2
    for w in range(n):
        if u1 in adj[w] and v1 in adj[w] and u2 in adj[w] and v2 in adj[w]:
            return True
    return False


def is_cnbr_adj(n, adj, e1, e2):
    u1, v1 = e1
    u2, v2 = e2
    for w in range(n):
        Nw = adj[w] | {w}
        if u1 in Nw and v1 in Nw and u2 in Nw and v2 in Nw:
            return True
    return False


def verify_op1_bounds():
    checked = 0
    for n in range(2, 6):
        all_e = list(itertools.combinations(range(n), 2))
        for mask in range(1, 1 << len(all_e)):
            edges = [all_e[i] for i in range(len(all_e)) if (mask >> i) & 1]
            adj = [set() for _ in range(n)]
            for u, v in edges:
                adj[u].add(v)
                adj[v].add(u)
            Delta = max(len(adj[v]) for v in range(n))
            b0 = beta0(n, adj)
            omega = clique_number(n, adj)
            ms = all_matchings(n, edges)
            ind_ms = [M for M in ms if is_indep_matching(adj, edges, M)]
            bip_ms = [M for M in ms if is_bip_matching(adj, edges, M)]
            max_ind = [M for M in ind_ms if not any(M < M2 for M2 in ind_ms)]
            max_bip = [M for M in bip_ms if not any(M < M2 for M2 in bip_ms)]
            bi = max(len(M) for M in ind_ms)
            bb = max(len(M) for M in bip_ms)
            bi_min = min(len(M) for M in max_ind)
            bb_min = min(len(M) for M in max_bip)

            assert bb <= bi <= b0
            assert 2 * bi <= n
            assert bi + omega <= n + 1
            assert 2 * bb + omega <= n + 2
            assert n <= b0 + bi_min * Delta
            assert n <= b0 + bb_min * (2 * Delta - 1)
            assert Delta * n <= Delta * b0 + bb_min * (2 * Delta * Delta - 2 * Delta + 1)
            checked += 1

    # Verify infinite separation & tightness family B_D for D = 3, 4
    for D in (3, 4):
        n = 2 * D
        edges = []
        for u in range(D):
            for v in range(u + 1, D):
                edges.append((u, v))
        for u in range(D, 2 * D):
            for v in range(u + 1, 2 * D):
                edges.append((u, v))
        edges.append((0, D))
        adj = [set() for _ in range(n)]
        for u, v in edges:
            adj[u].add(v)
            adj[v].add(u)
        Delta = max(len(adj[v]) for v in range(n))
        b0 = beta0(n, adj)
        assert Delta == D and b0 == 2
        bridge_idx = len(edges) - 1
        M0 = frozenset({bridge_idx})
        assert is_bip_matching(adj, edges, M0)
        for i, (u, v) in enumerate(edges[:-1]):
            if u not in (0, D) and v not in (0, D):
                assert not is_bip_matching(adj, edges, M0 | {i})
        assert n - b0 == 2 * D - 2
        assert n > b0 + 1 * Delta

    print(f"[PASS] OP-1 bounds & B_D separation verified exhaustively on {checked} graphs + B_3, B_4.")


def verify_op5_reductions():
    # 1 & 2: beta_i(G + K_n) == beta_0(G) and beta_b(G + bar(K_n)) == beta_0(G) for all n=1..4
    count_ib = 0
    for n in range(1, 5):
        all_e = list(itertools.combinations(range(n), 2))
        for mask in range(1 << len(all_e)):
            edges = [all_e[i] for i in range(len(all_e)) if (mask >> i) & 1]
            adj = [set() for _ in range(n)]
            for u, v in edges:
                adj[u].add(v)
                adj[v].add(u)
            b0 = beta0(n, adj)

            edges_i = list(edges)
            for u in range(n, 2 * n):
                for v in range(u + 1, 2 * n):
                    edges_i.append((u, v))
            for u in range(n):
                for v in range(n, 2 * n):
                    edges_i.append((u, v))
            adj_i = [set() for _ in range(2 * n)]
            for u, v in edges_i:
                adj_i[u].add(v)
                adj_i[v].add(u)
            ms_i = all_matchings(2 * n, edges_i)
            bi = max(len(M) for M in ms_i if is_indep_matching(adj_i, edges_i, M))
            assert bi == b0

            edges_b = list(edges)
            for u in range(n):
                for v in range(n, 2 * n):
                    edges_b.append((u, v))
            adj_b = [set() for _ in range(2 * n)]
            for u, v in edges_b:
                adj_b[u].add(v)
                adj_b[v].add(u)
            ms_b = all_matchings(2 * n, edges_b)
            bb = max(len(M) for M in ms_b if is_bip_matching(adj_b, edges_b, M))
            assert bb == b0
            count_ib += 1

    # 3 & 4: b0 <= beta_cn(H(G)) <= beta_on(H(G)) <= b0 + 4 for all n=1..3
    count_oncn = 0
    for n in range(1, 4):
        all_e = list(itertools.combinations(range(n), 2))
        for mask in range(1 << len(all_e)):
            edges = [all_e[i] for i in range(len(all_e)) if (mask >> i) & 1]
            adj = [set() for _ in range(n)]
            for u, v in edges:
                adj[u].add(v)
                adj[v].add(u)
            b0 = beta0(n, adj)
            m = len(edges)
            N = 2 * n + m + 2
            z1, z2 = 2 * n + m, 2 * n + m + 1
            H_edges = []
            for v in range(n):
                H_edges.append((v, n + v))
                H_edges.append((z1, v))
                H_edges.append((z2, n + v))
            for idx, (u, v) in enumerate(edges):
                w = 2 * n + idx
                for x in (u, n + u, v, n + v, z1, z2):
                    H_edges.append((w, x))
            H_adj = [set() for _ in range(N)]
            for u, v in H_edges:
                H_adj[u].add(v)
                H_adj[v].add(u)
            E_cnt = len(H_edges)
            onbr_ok = [[True] * E_cnt for _ in range(E_cnt)]
            cnbr_ok = [[True] * E_cnt for _ in range(E_cnt)]
            for i in range(E_cnt):
                for j in range(i + 1, E_cnt):
                    e1, e2 = H_edges[i], H_edges[j]
                    if set(e1) & set(e2):
                        onbr_ok[i][j] = onbr_ok[j][i] = False
                        cnbr_ok[i][j] = cnbr_ok[j][i] = False
                    else:
                        if is_onbr_adj(N, H_adj, e1, e2):
                            onbr_ok[i][j] = onbr_ok[j][i] = False
                        if is_cnbr_adj(N, H_adj, e1, e2):
                            cnbr_ok[i][j] = cnbr_ok[j][i] = False

            def max_clq(mat):
                best = 0

                def bt(cands, sz):
                    nonlocal best
                    if sz + len(cands) <= best:
                        return
                    if sz > best:
                        best = sz
                    for k_i, v in enumerate(cands):
                        bt([u for u in cands[k_i + 1 :] if mat[v][u]], sz + 1)

                bt(list(range(E_cnt)), 0)
                return best

            bcn = max_clq(cnbr_ok)
            bon = max_clq(onbr_ok)
            assert b0 <= bcn <= bon <= b0 + 4
            count_oncn += 1

    print(
        f"[PASS] OP-5 Karp reductions verified exhaustively on {count_ib} graphs (beta_i, beta_b) "
        f"and {count_oncn} graphs (beta_cn, beta_on)."
    )


def audit_and_compile_lean():
    with open(LEAN_FILE, "r", encoding="utf-8") as f:
        src = f.read()

    banned = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "implemented_" + "by",
        "unsafe" + " ",
        "partial" + " ",
        "assumed_" + "core_step",
    ]
    for tok in banned:
        assert tok not in src, f"Banned token found in Lean file: {tok!r}"

    for kw in (r"\bax" + r"iom\b", r"\bmacro\b", r"\bmacro_rules\b", r"\belab\b", r"^\s*import\b"):
        assert re.search(kw, src, re.MULTILINE) is None, f"Forbidden declaration matched: {kw}"

    lean_bin = shutil.which("lean")
    candidate = os.path.expanduser(
        os.path.join("~", ".elan", "toolchains", "leanprover--lean4---v4.36.0", "bin", "lean.exe")
    )
    if os.path.exists(candidate):
        lean_bin = candidate
    assert lean_bin is not None, "Could not locate lean binary on PATH or standard elan path."

    proc = subprocess.run([lean_bin, LEAN_FILE], cwd=HERE, capture_output=True, text=True)
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr)
        sys.exit(proc.returncode)

    allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}
    axiom_lines = [ln.strip() for ln in proc.stdout.splitlines() if "depends on axioms:" in ln]
    assert len(axiom_lines) >= 16, f"Expected >= 16 axiom print lines, got {len(axiom_lines)}"
    for ln in axiom_lines:
        m = re.search(r"\[(.*)\]", ln)
        assert m is not None, f"Could not parse axiom line: {ln}"
        axs = {a.strip() for a in m.group(1).split(",") if a.strip()}
        assert axs.issubset(allowed_axioms), f"Unexpected axioms in {ln}: {axs - allowed_axioms}"

    print(f"[PASS] Lean 4 audit and compilation succeeded ({len(src.splitlines())} lines, {len(axiom_lines)} theorems audited, standard axioms only).")


if __name__ == "__main__":
    verify_op1_bounds()
    verify_op5_reductions()
    audit_and_compile_lean()
    print("ALL VERIFICATIONS PASSED.")
