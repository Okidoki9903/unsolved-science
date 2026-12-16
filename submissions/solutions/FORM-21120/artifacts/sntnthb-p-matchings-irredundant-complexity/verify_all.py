#!/usr/bin/env python3
"""
Independent verification suite for FORM-21120 (Part 2):
  Computational Complexity of Vertex-Irredundant (beta^v_IR) and
  Edge-Irredundant (beta^e_IR) Matchings (arXiv:1805.03334, OP-5).

Stdlib-only, portable across platforms.
"""

import itertools
import os
import pathlib
import shutil
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
LEAN_FILE = HERE / "IrredundantMatchingsComplexity.lean"


def build_adj(n, edges):
    adj = {i: set() for i in range(n)}
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    return adj


def beta0(n, edges):
    adj = build_adj(n, edges)
    for r in range(n, -1, -1):
        for comb in itertools.combinations(range(n), r):
            ok = True
            for i in range(len(comb)):
                for j in range(i + 1, len(comb)):
                    if comb[j] in adj[comb[i]]:
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                return r
    return 0


def is_vertex_irred_matching(n, adj, M):
    VM = set()
    for u, v in M:
        VM.add(u)
        VM.add(v)
    ext = [w for w in range(n) if w not in VM]
    for u, v in M:
        found = False
        for w in ext:
            nbrs = adj[w] & VM
            if nbrs == {u} or nbrs == {v}:
                found = True
                break
        if not found:
            return False
    return True


def is_edge_irred_literal(n, edges, M):
    M_set = {frozenset((u, v)) for u, v in M}
    for u, v in M:
        found = False
        for x, y in edges:
            e2 = frozenset((x, y))
            if e2 in M_set:
                continue
            if not ({x, y} & {u, v}):
                continue
            hits_other = False
            for a, b in M:
                if (a, b) == (u, v):
                    continue
                if {x, y} & {a, b}:
                    hits_other = True
                    break
            if not hits_other:
                found = True
                break
        if not found:
            return False
    return True


def is_edge_irred_fast(n, adj, M):
    VM = set()
    for u, v in M:
        VM.add(u)
        VM.add(v)
    for u, v in M:
        if not ((adj[u] - VM) or (adj[v] - VM)):
            return False
    return True


def max_vertex_irred(n, edges):
    adj = build_adj(n, edges)
    best = 0

    def bt(idx, used, cur):
        nonlocal best
        if len(cur) + (n - len(used)) // 2 <= best:
            return
        if len(cur) > best and is_vertex_irred_matching(n, adj, cur):
            best = len(cur)
        for i in range(idx, len(edges)):
            u, v = edges[i]
            if u not in used and v not in used:
                used.add(u)
                used.add(v)
                cur.append((u, v))
                bt(i + 1, used, cur)
                cur.pop()
                used.remove(u)
                used.remove(v)

    bt(0, set(), [])
    return best


def max_edge_irred(n, edges):
    adj = build_adj(n, edges)
    best = 0

    def bt(idx, used, cur):
        nonlocal best
        if len(cur) + (n - len(used)) // 2 <= best:
            return
        if len(cur) > best and is_edge_irred_fast(n, adj, cur):
            best = len(cur)
        for i in range(idx, len(edges)):
            u, v = edges[i]
            if u not in used and v not in used:
                used.add(u)
                used.add(v)
                cur.append((u, v))
                bt(i + 1, used, cur)
                cur.pop()
                used.remove(u)
                used.remove(v)

    bt(0, set(), [])
    return best


def max_induced_matching(n, edges):
    adj = build_adj(n, edges)
    best = 0

    def bt(idx, used, cur):
        nonlocal best
        if len(cur) > best:
            best = len(cur)
        for i in range(idx, len(edges)):
            u, v = edges[i]
            if u not in used and v not in used:
                if not (adj[u] & used) and not (adj[v] & used):
                    used.add(u)
                    used.add(v)
                    cur.append((u, v))
                    bt(i + 1, used, cur)
                    cur.pop()
                    used.remove(u)
                    used.remove(v)

    bt(0, set(), [])
    return best


def build_S_B(nx, np, b_edges):
    N = 2 * nx + np
    edges = []
    for i in range(2 * nx):
        for j in range(i + 1, 2 * nx):
            edges.append((i, j))
    for x, p in b_edges:
        edges.append((x, 2 * nx + p))
    return N, edges


def build_B_R(n, g_edges, R):
    adj_g = build_adj(n, g_edges)
    N = 2 * n * R
    edges = []
    for u in range(n):
        for r in range(R):
            edges.append((u * R + r, n * R + u * R + r))
            for v in adj_g[u]:
                for s in range(R):
                    edges.append((u * R + r, n * R + v * R + s))
    return N, edges


def build_H_G2(n, g_edges):
    np = n + 2
    ep = list(g_edges) + [(n, n + 1)]
    n2 = 2 * np
    e2 = list(ep) + [(u + np, v + np) for u, v in ep]
    N = n2 + 2 * len(e2)
    edges = []
    for i in range(n2):
        for j in range(i + 1, n2):
            edges.append((i, j))
    for idx, (u, v) in enumerate(e2):
        a = n2 + 2 * idx
        b = n2 + 2 * idx + 1
        edges.append((a, b))
        edges.append((a, u))
        edges.append((a, v))
    return N, edges


def check_structural():
    print("[1/5] Checking structural characterizations, hierarchy, and K_n separation...")
    checked = 0
    for n in (2, 3, 4):
        all_e = list(itertools.combinations(range(n), 2))
        for r in range(len(all_e) + 1):
            for comb in itertools.combinations(all_e, r):
                edges = list(comb)
                adj = build_adj(n, edges)
                # Enumerate all matchings and check literal vs fast Def 4.2 + hierarchy
                def enum_m(idx, used, cur):
                    lit = is_edge_irred_literal(n, edges, cur)
                    fst = is_edge_irred_fast(n, adj, cur)
                    assert lit == fst, f"Def 4.2 mismatch on n={n}, edges={edges}, M={cur}"
                    if is_vertex_irred_matching(n, adj, cur):
                        assert lit, f"Hierarchy mismatch on n={n}, edges={edges}, M={cur}"
                    for i in range(idx, len(edges)):
                        u, v = edges[i]
                        if u not in used and v not in used:
                            used.add(u)
                            used.add(v)
                            cur.append((u, v))
                            enum_m(i + 1, used, cur)
                            cur.pop()
                            used.remove(u)
                            used.remove(v)

                enum_m(0, set(), [])
                checked += 1

    # Complete graph separation K_3 .. K_7
    for n in range(3, 8):
        edges = list(itertools.combinations(range(n), 2))
        bv = max_vertex_irred(n, edges)
        be = max_edge_irred(n, edges)
        assert bv == 0, f"K_{n}: expected beta^v_IR = 0, got {bv}"
        assert be == (n - 1) // 2, f"K_{n}: expected beta^e_IR = {(n - 1) // 2}, got {be}"
    print(f"      PASSED on all {checked} graphs (n in 2..4) and K_3..K_7.")


def check_beta_v_ir_reduction():
    print("[2/5] Checking OP-5 Part A (beta^v_IR Karp reduction via split graphs)...")
    # Theorem 6: beta_*(B) == beta^v_IR(S(B)) on all 170 small bipartite graphs
    cnt_b = 0
    for nx in range(1, 4):
        for np in range(1, 4):
            if nx + np > 5:
                continue
            all_bp = [(x, p) for x in range(nx) for p in range(np)]
            for r in range(len(all_bp) + 1):
                for comb in itertools.combinations(all_bp, r):
                    b_edges = [(x, nx + p) for x, p in comb]
                    bs = max_induced_matching(nx + np, b_edges)
                    N, s_edges = build_S_B(nx, np, comb)
                    bv = max_vertex_irred(N, s_edges)
                    assert bs == bv, f"Theorem 6 failed: nx={nx}, np={np}, comb={comb}"
                    cnt_b += 1

    # Theorem 7: beta_*(B_{n+1}(G)) == (n+1) * beta0(G) on all 12 graphs of order n in 0..3
    cnt_a = 0
    for n in range(0, 4):
        all_e = list(itertools.combinations(range(n), 2))
        for r in range(len(all_e) + 1):
            for comb in itertools.combinations(all_e, r):
                b0 = beta0(n, comb)
                N, b_edges = build_B_R(n, comb, n + 1)
                bs = max_induced_matching(N, b_edges)
                assert bs == (n + 1) * b0, f"Theorem 7 failed: n={n}, comb={comb}"
                cnt_a += 1

    # Composed Theorem 8 on all graphs of order n in 0..2
    cnt_c = 0
    for n in range(0, 3):
        all_e = list(itertools.combinations(range(n), 2))
        for r in range(len(all_e) + 1):
            for comb in itertools.combinations(all_e, r):
                b0 = beta0(n, comb)
                R = n + 1
                adj_g = build_adj(n, comb)
                bp = []
                for u in range(n):
                    for r1 in range(R):
                        bp.append((u * R + r1, u * R + r1))
                        for v in adj_g[u]:
                            for s1 in range(R):
                                bp.append((u * R + r1, v * R + s1))
                N, s_edges = build_S_B(n * R, n * R, bp)
                bv = max_vertex_irred(N, s_edges)
                assert bv == R * b0, f"Theorem 8 failed: n={n}, comb={comb}"
                cnt_c += 1
    print(f"      PASSED: Theorem 6 ({cnt_b} bipartite graphs), Theorem 7 ({cnt_a} graphs), Theorem 8 ({cnt_c} graphs).")


def check_beta_e_ir_reduction():
    print("[3/5] Checking OP-5 Part B (beta^e_IR linear-size Karp reduction)...")
    cnt = 0
    for n in range(0, 4):
        all_e = list(itertools.combinations(range(n), 2))
        for r in range(len(all_e) + 1):
            for comb in itertools.combinations(all_e, r):
                m = len(comb)
                N, h_edges = build_H_G2(n, comb)
                if N <= 16:
                    b0 = beta0(n, comb)
                    be = max_edge_irred(N, h_edges)
                    expected = b0 + 2 * m + 3
                    assert be == expected, f"Theorem 9 failed: n={n}, comb={comb}: got {be}, expected {expected}"
                    cnt += 1
    print(f"      PASSED on all {cnt} graphs with |V(H(2G_+))| <= 16.")


def check_hygiene():
    print("[4/5] Running source hygiene scan...")
    banned = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "implemented_" + "by",
        "sor" + "ryAx",
        "#ev" + "al",
        "assumed_core_" + "step",
        "C" + ":\\",
    ]
    lean_banned = [
        "macro" + "_rules",
        "\nmacro ",
        "\nelab ",
        "\naxiom ",
    ]
    files = [
        HERE / "IrredundantMatchingsComplexity.lean",
        HERE / "verify_all.py",
        HERE / "README.md",
        HERE / "REPORT.md",
        HERE / "lean-toolchain",
    ]
    for f in files:
        if not f.exists():
            raise RuntimeError(f"Missing deliverable file: {f.name}")
        text = f.read_text(encoding="utf-8")
        lower = text.lower()
        for tok in banned:
            if tok.lower() in lower:
                raise RuntimeError(f"Banned token detected in {f.name}")
        if f.suffix == ".lean":
            for tok in lean_banned:
                if tok in text:
                    raise RuntimeError(f"Banned Lean meta/axiom token detected in {f.name}")
    print("      PASSED hygiene scan on all 5 deliverable files.")


def find_lean():
    lean = shutil.which("lean")
    if lean:
        return lean
    home = pathlib.Path.home()
    cand = home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    if cand.exists():
        return str(cand)
    raise RuntimeError("lean executable not found in PATH or ~/.elan/toolchains/leanprover--lean4---v4.36.0/bin")


def check_lean():
    print("[5/5] Compiling IrredundantMatchingsComplexity.lean and auditing axioms...")
    lean_bin = find_lean()
    proc = subprocess.run(
        [lean_bin, LEAN_FILE.name],
        cwd=str(HERE),
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr)
        raise RuntimeError(f"Lean compilation failed with exit code {proc.returncode}")
    if "warning:" in proc.stdout or "warning:" in proc.stderr:
        print(proc.stdout)
        print(proc.stderr)
        raise RuntimeError("Lean compilation produced warnings")

    expected_theorems = [
        "IrredundantMatchings.ext_private_nbr_iff",
        "IrredundantMatchings.edge_irred_iff_ext_neighbor",
        "IrredundantMatchings.vertex_irred_implies_edge_irred",
        "IrredundantMatchings.completeGraph_irred_separation",
        "IrredundantMatchings.splitFromBip_is_split",
        "IrredundantMatchings.bip_induced_matching_iff_split_vertex_irred",
        "IrredundantMatchings.karp_mis_to_bip_induced_matching",
        "IrredundantMatchings.karp_reduction_beta_v_IR",
        "IrredundantMatchings.karp_reduction_beta_e_IR",
    ]
    allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}
    out = proc.stdout
    for thm in expected_theorems:
        marker = f"'{thm}'"
        if marker not in out:
            raise RuntimeError(f"Missing axiom audit line for {thm}")
    # Verify no unexpected axiom names appear in #print axioms output
    for line in out.splitlines():
        if "depends on axioms:" in line:
            rhs = line.split("depends on axioms:", 1)[1].strip()
            # Handle single-line or start of multi-line bracket list
            inner = rhs.strip("[]")
            for tok in inner.split(","):
                tok = tok.strip()
                if tok and tok not in allowed_axioms:
                    raise RuntimeError(f"Disallowed axiom found: {tok}")
    print("      PASSED Lean 4 compilation (0 errors, 0 warnings) and axiom audit (all 9 theorems).")


def main():
    check_structural()
    check_beta_v_ir_reduction()
    check_beta_e_ir_reduction()
    check_hygiene()
    check_lean()
    print("\nALL CHECKS PASSED SUCCESSFULLY.")


if __name__ == "__main__":
    main()
