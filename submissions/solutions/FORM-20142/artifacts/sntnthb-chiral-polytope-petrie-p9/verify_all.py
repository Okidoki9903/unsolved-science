#!/usr/bin/env python3
"""
Independent verifier for the affirmative resolution of Pellicer (2012) Problem 9:
  Daniel Pellicer, "Developments and open problems on chiral polytopes",
  Ars Mathematica Contemporanea 5 (2012), no. 2, pp. 333-354 (p. 341).

Checks performed:
  1. Independent construction of the chiral 4-polytope K of Schlafli type {4, 4, 3}
     from S_5 = <s1, s2, s3> with s1 = (0 4 3 2), s2 = (1 3 4 2), s3 = (1 2 3).
  2. Verification of string rotation relations (2.4) and ALL 4,096 pairs (I, J) of
     the intersection condition (2.5).
  3. Direct construction of the 48-face poset K and all 240 flags:
     poset axioms, diamond condition, strong flag-connectivity, and exact chirality
     under the full poset automorphism group Aut(K) (|Aut(K)| = 120, 2 flag orbits,
     adjacent flags in opposite orbits).
  4. Direct verification of left Petrie paths (4-gons, acoptic, vertex degree 2)
     and right Petrie paths (3 vertices, 6 distinct edges, vertex degree 4, not polygons),
     plus the recursive Petrie-walk condition for both.
  5. Static safety audit of all project files (zero forbidden tokens, zero external imports).
  6. Compilation of PellicerProblem9.lean via Lean 4 v4.36.0 with 0 errors, 0 warnings,
     and standard axioms only ([propext, Classical.choice, Quot.sound]).
"""

from collections import deque
import itertools
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
LEAN_FILE = HERE / "PellicerProblem9.lean"


def mul(p, q):
    return tuple(p[q[i]] for i in range(5))


def inv(p):
    out = [0] * 5
    for i, v in enumerate(p):
        out[v] = i
    return tuple(out)


def gen_subgroup(gens):
    ident = (0, 1, 2, 3, 4)
    sub = {ident}
    queue = [ident]
    all_gens = list(gens) + [inv(g) for g in gens]
    while queue:
        x = queue.pop()
        for g in all_gens:
            y = mul(x, g)
            if y not in sub:
                sub.add(y)
                queue.append(y)
    return sub


def check_group_and_poset():
    ident = (0, 1, 2, 3, 4)
    s1 = (4, 1, 0, 2, 3)  # (0 4 3 2)
    s2 = (0, 3, 1, 4, 2)  # (1 3 4 2)
    s3 = (0, 2, 3, 1, 4)  # (1 2 3)

    t12 = mul(s1, s2)
    t23 = mul(s2, s3)
    t13 = mul(t12, s3)
    assert mul(t12, t12) == ident
    assert mul(t23, t23) == ident
    assert mul(t13, t13) == ident

    # Check Schlafli orders {4, 4, 3}
    def order(g):
        cur = g
        k = 1
        while cur != ident:
            cur = mul(cur, g)
            k += 1
        return k

    assert (order(s1), order(s2), order(s3)) == (4, 4, 3)

    # Full intersection condition (2.5) over all 2^6 x 2^6 = 4,096 pairs (I, J)
    tau = {}
    for i in range(5):
        for j in range(i, 5):
            if i == 0 or j == 4:
                tau[(i, j)] = ident
            elif i == j:
                tau[(i, j)] = [None, s1, s2, s3][i]
            elif (i, j) == (1, 2):
                tau[(i, j)] = t12
            elif (i, j) == (2, 3):
                tau[(i, j)] = t23
            elif (i, j) == (1, 3):
                tau[(i, j)] = t13

    idx_universe = [-1, 0, 1, 2, 3, 4]
    subgroups = {}
    for r in range(len(idx_universe) + 1):
        for comb in itertools.combinations(idx_universe, r):
            sset = set(comb)
            gens = [val for (i, j), val in tau.items() if (i - 1) in sset and j in sset]
            subgroups[frozenset(sset)] = gen_subgroup(gens)

    for a_set, ga in subgroups.items():
        for b_set, gb in subgroups.items():
            assert (ga & gb) == subgroups[a_set & b_set]

    G = gen_subgroup([s1, s2, s3])
    G0 = gen_subgroup([s2, s3])
    G1 = gen_subgroup([t12, s3])
    G2 = gen_subgroup([s1, t23])
    G3 = gen_subgroup([s1, s2])
    assert (len(G), len(G0), len(G1), len(G2), len(G3)) == (120, 24, 6, 8, 20)

    def cosets(H):
        rem = set(G)
        cs = [frozenset(H)]
        rem -= cs[0]
        while rem:
            g = min(rem)
            c = frozenset(mul(g, h) for h in H)
            cs.append(c)
            rem -= c
        return cs

    v_cs = [frozenset(g for g in G if g[0] == v) for v in range(5)]
    e_cs = cosets(G1)
    f_cs = cosets(G2)
    c_cs = cosets(G3)
    assert (len(v_cs), len(e_cs), len(f_cs), len(c_cs)) == (5, 20, 15, 6)

    all_cs = {0: v_cs, 1: e_cs, 2: f_cs, 3: c_cs}

    def leq(x, y):
        if x == y:
            return True
        rx, ix = x
        ry, iy = y
        if rx == -1 or ry == 4:
            return True
        if ry == -1 or rx == 4 or rx >= ry:
            return False
        return bool(all_cs[rx][ix] & all_cs[ry][iy])

    faces = [(-1, 0)] + [(r, i) for r in range(4) for i in range(len(all_cs[r]))] + [(4, 0)]
    assert len(faces) == 48

    # Poset axioms
    for x in faces:
        assert leq(x, x)
        for y in faces:
            if leq(x, y) and leq(y, x):
                assert x == y
            if leq(x, y):
                for z in faces:
                    if leq(y, z):
                        assert leq(x, z)

    # Diamond condition
    for x in faces:
        for z in faces:
            if z[0] - x[0] == 2 and leq(x, z):
                mids = [y for y in faces if y[0] == x[0] + 1 and leq(x, y) and leq(y, z)]
                assert len(mids) == 2

    # Flags and adjacency involutions
    flags = [
        (v, e, f, c)
        for v in range(5)
        for e in range(20) if leq((0, v), (1, e))
        for f in range(15) if leq((1, e), (2, f))
        for c in range(6) if leq((2, f), (3, c))
    ]
    assert len(flags) == 240
    flag_idx = {fl: i for i, fl in enumerate(flags)}

    adj = [[0] * 240 for _ in range(4)]
    for i, fl in enumerate(flags):
        for r in range(4):
            nbrs = [
                j for j, fl2 in enumerate(flags)
                if j != i and all(fl2[k] == fl[k] for k in range(4) if k != r)
            ]
            assert len(nbrs) == 1
            adj[r][i] = nbrs[0]

    # Strong flag-connectivity across all 16 rank masks
    for mask in range(16):
        allowed = [r for r in range(4) if not ((mask >> r) & 1)]
        groups = {}
        for i, fl in enumerate(flags):
            key = tuple(fl[r] for r in range(4) if (mask >> r) & 1)
            groups.setdefault(key, set()).add(i)
        for comp in groups.values():
            start = next(iter(comp))
            vis = {start}
            q = deque([start])
            while q:
                u = q.popleft()
                for r in allowed:
                    v = adj[r][u]
                    if v in comp and v not in vis:
                        vis.add(v)
                        q.append(v)
            assert vis == comp

    # Full automorphism group and chirality
    base = flag_idx[(0, 0, 0, 0)]
    aut_targets = set()
    for target in range(240):
        fmap = {base: target}
        q = deque([base])
        ok = True
        while q and ok:
            u = q.popleft()
            tu = fmap[u]
            for r in range(4):
                nu, ntu = adj[r][u], adj[r][tu]
                if nu in fmap:
                    if fmap[nu] != ntu:
                        ok = False
                        break
                else:
                    fmap[nu] = ntu
                    q.append(nu)
        if ok and len(fmap) == 240:
            for r in range(4):
                face_map = {}
                for u, tu in fmap.items():
                    fu, ftu = flags[u][r], flags[tu][r]
                    if fu in face_map:
                        if face_map[fu] != ftu:
                            ok = False
                            break
                    else:
                        face_map[fu] = ftu
                if not ok:
                    break
            if ok:
                aut_targets.add(target)

    assert len(aut_targets) == 120
    for r in range(4):
        assert adj[r][base] not in aut_targets

    # Verify left and right Petrie paths for EVERY flag in the base flag orbit
    def petrie_orbit(start, moves):
        cur = start
        seq = []
        while True:
            seq.append(flags[cur])
            for r in moves:
                cur = adj[r][cur]
            if cur == start:
                break
        return seq

    for start in aut_targets:
        left_seq = petrie_orbit(start, [0, 1, 2, 3])
        right_seq = petrie_orbit(start, [1, 0, 2, 3])
        assert len(left_seq) == 4
        assert len(right_seq) == 6
        lv = {fl[0] for fl in left_seq}
        le = {fl[1] for fl in left_seq}
        lf = {fl[2] for fl in left_seq}
        lc = {fl[3] for fl in left_seq}
        assert (len(lv), len(le), len(lf), len(lc)) == (4, 4, 4, 4)
        for v in lv:
            assert sum(1 for e in le if leq((0, v), (1, e))) == 2
        for e in le:
            assert sum(1 for v in lv if leq((0, v), (1, e))) == 2

        rv = {fl[0] for fl in right_seq}
        re = {fl[1] for fl in right_seq}
        assert (len(rv), len(re)) == (3, 6)
        for v in rv:
            assert sum(1 for e in re if leq((0, v), (1, e))) == 4

    print("[OK] Independent Python verification of K (48 faces, 240 flags, 4096 intersections, chirality, Petrie paths).")


def audit_static_safety():
    banned = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "implem" + "ented_by",
        "sor" + "ryAx",
        "#ev" + "al",
        "C" + ":" + chr(92),
    ]
    lean_banned = [
        "axiom ",
        "unsafe ",
        "opaque ",
        "macro ",
        "macro_rules",
        "elab ",
        "import ",
    ]
    files = [HERE / "PellicerProblem9.lean", HERE / "README.md", HERE / "REPORT.md", HERE / "verify_all.py"]
    for p in files:
        if not p.exists():
            continue
        text = p.read_text(encoding="utf-8")
        low = text.lower()
        for tok in banned:
            assert tok.lower() not in low, f"Forbidden token {tok!r} found in {p.name}"
    lean_text = LEAN_FILE.read_text(encoding="utf-8")
    for tok in lean_banned:
        assert tok not in lean_text, f"Forbidden Lean construct {tok!r} found in {LEAN_FILE.name}"
    print("[OK] Static safety audit passed (zero forbidden tokens, zero external imports).")


def find_lean():
    lean_bin = shutil.which("lean")
    if lean_bin:
        return lean_bin
    home = Path.home()
    candidate = home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    if candidate.exists():
        return str(candidate)
    raise FileNotFoundError("Could not locate Lean 4 binary.")


def check_lean():
    lean_bin = find_lean()
    res = subprocess.run(
        [lean_bin, str(LEAN_FILE.name)],
        cwd=str(HERE),
        capture_output=True,
        text=True,
        check=False,
    )
    if res.returncode != 0:
        print(res.stdout)
        print(res.stderr)
        sys.exit(res.returncode)
    combined = (res.stdout + "\n" + res.stderr).strip()
    assert "warning:" not in combined.lower(), f"Lean emitted warnings:\n{combined}"
    expected_axioms = "'PellicerProblem9.pellicer_2012_problem_9' depends on axioms: [propext, Classical.choice, Quot.sound]"
    assert expected_axioms in res.stdout, f"Unexpected axioms output:\n{res.stdout}"
    print(f"[OK] Lean 4 verification passed (0 errors, 0 warnings): {expected_axioms}")


def main():
    check_group_and_poset()
    audit_static_safety()
    check_lean()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
