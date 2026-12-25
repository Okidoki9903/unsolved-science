#!/usr/bin/env python3
"""
Independent stdlib-only verification suite for the complete classification of
four-dimensional simple evolution algebras over arbitrary fields
(Question 25 / q:simple of Kaygorodov-Martin Gonzalez-Viruel, arXiv:2610.22248).
"""

import itertools
import math
import os
import pathlib
import shutil
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
LEAN_FILE = HERE / "SimpleEvolution4D.lean"
README_FILE = HERE / "README.md"
REPORT_FILE = HERE / "REPORT.md"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def find_lean_executable() -> str:
    env_lean = os.environ.get("LEAN_BIN")
    if env_lean and pathlib.Path(env_lean).exists():
        return env_lean
    which_lean = shutil.which("lean")
    if which_lean:
        return which_lean
    home = pathlib.Path.home()
    tc = home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean.exe"
    if tc.exists():
        return str(tc)
    tc_unix = home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean"
    if tc_unix.exists():
        return str(tc_unix)
    raise RuntimeError("Could not locate lean executable (v4.36.0)")


def check_banned_tokens() -> None:
    print("[1/4] Static integrity audit (zero banned tokens)...")
    banned = [
        "sor" + "ry",
        "adm" + "it",
        "native_" + "decide",
        "implemented_" + "by",
        "sor" + "ry" + "Ax",
        "#ev" + "al",
        "un" + "safe",
        "opa" + "que",
        "macro_" + "rules",
        "C:" + "\\",
    ]
    lean_only_banned = [
        "\n" + "ax" + "iom ",
        "\n" + "ma" + "cro ",
        "\n" + "el" + "ab ",
    ]
    files_to_check = [LEAN_FILE, pathlib.Path(__file__).resolve()]
    for extra in (README_FILE, REPORT_FILE):
        if extra.exists():
            files_to_check.append(extra)
    for fpath in files_to_check:
        text = fpath.read_text(encoding="utf-8")
        low = text.lower()
        for tok in banned:
            if tok.lower() in low:
                raise AssertionError(f"Banned token found in {fpath.name}: {tok!r}")
        if fpath == LEAN_FILE:
            for tok in lean_only_banned:
                if tok in text:
                    raise AssertionError(f"Banned Lean keyword found in {fpath.name}: {tok.strip()!r}")
    print("  PASS: zero banned tokens across all project files.")


def check_lean_proof() -> None:
    print("[2/4] Compiling SimpleEvolution4D.lean and auditing axioms...")
    lean_bin = find_lean_executable()
    proc = subprocess.run(
        [lean_bin, str(LEAN_FILE.name)],
        cwd=str(HERE),
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr)
        raise AssertionError(f"Lean compilation failed with exit code {proc.returncode}")
    if proc.stderr.strip():
        print(proc.stderr)
        raise AssertionError("Lean produced unexpected stderr/warnings")

    lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
    expected_theorems = [
        "SimpleEvolution4D.simple_iff_perfect_and_stronglyConnected",
        "SimpleEvolution4D.perfect_iso_iff_monomial",
        "SimpleEvolution4D.realizable_iff_cycleCover_ge3",
        "SimpleEvolution4D.realizable_F2_iff_oddCycleCovers",
        "SimpleEvolution4D.period_divides_n",
        "SimpleEvolution4D.snf_diagonal_orbit_theorem",
        "SimpleEvolution4D.diag_aut_cyclic_of_stronglyConnected",
        "SimpleEvolution4D.iso_matC4_iff",
        "SimpleEvolution4D.bipartite_4_exhaustive_classification",
        "SimpleEvolution4D.classification_period2_all_six",
        "SimpleEvolution4D.period1_loopless_obstruction_and_free_moduli",
    ]
    seen = set()
    for ln in lines:
        if "depends on axioms:" in ln:
            name_part, ax_part = ln.split("depends on axioms:", 1)
            thm_name = name_part.strip().strip("'")
            seen.add(thm_name)
            ax_str = ax_part.strip().lstrip("[").rstrip("]")
            axs = {a.strip() for a in ax_str.split(",") if a.strip()}
            extra = axs - ALLOWED_AXIOMS
            if extra:
                raise AssertionError(f"Disallowed axioms for {thm_name}: {extra}")
        elif "does not depend on any axioms" in ln:
            thm_name = ln.split("does not depend on any axioms", 1)[0].strip().strip("'")
            seen.add(thm_name)
        else:
            raise AssertionError(f"Unexpected Lean output line: {ln}")

    missing = set(expected_theorems) - seen
    if missing:
        raise AssertionError(f"Missing expected axiom-checked theorems: {missing}")
    print(f"  PASS: Lean 4 compiled cleanly (0 errors, 0 warnings), all {len(expected_theorems)} theorems use standard axioms only.")


def snf_4cols(rows):
    M = [list(r) for r in rows]
    m = len(M)
    n = 4
    diag = []
    for k in range(min(m, n)):
        while True:
            best = None
            for i in range(k, m):
                for j in range(k, n):
                    val = abs(M[i][j])
                    if val != 0 and (best is None or val < best[0]):
                        best = (val, i, j)
            if best is None:
                return tuple(diag)
            _, bi, bj = best
            M[k], M[bi] = M[bi], M[k]
            for i in range(m):
                M[i][k], M[i][bj] = M[i][bj], M[i][k]
            if M[k][k] < 0:
                M[k] = [-x for x in M[k]]
            changed = False
            for i in range(k + 1, m):
                if M[i][k] != 0:
                    q = M[i][k] // M[k][k]
                    for j in range(k, n):
                        M[i][j] -= q * M[k][j]
                    if M[i][k] != 0:
                        changed = True
            for j in range(k + 1, n):
                if M[k][j] != 0:
                    q = M[k][j] // M[k][k]
                    for i in range(k, m):
                        M[i][j] -= q * M[i][k]
                    if M[k][j] != 0:
                        changed = True
            if changed:
                continue
            div_fail = None
            for i in range(k + 1, m):
                for j in range(k + 1, n):
                    if M[i][j] % M[k][k] != 0:
                        div_fail = i
                        break
                if div_fail is not None:
                    break
            if div_fail is not None:
                for j in range(k, n):
                    M[k][j] += M[div_fail][j]
                continue
            diag.append(M[k][k])
            break
    return tuple(diag)


def det4_int(M):
    d2 = lambda r1, r2, c1, c2: M[r1][c1] * M[r2][c2] - M[r1][c2] * M[r2][c1]
    return (
        d2(0, 1, 0, 1) * d2(2, 3, 2, 3)
        - d2(0, 1, 0, 2) * d2(2, 3, 1, 3)
        + d2(0, 1, 0, 3) * d2(2, 3, 1, 2)
        + d2(0, 1, 1, 2) * d2(2, 3, 0, 3)
        - d2(0, 1, 1, 3) * d2(2, 3, 0, 2)
        + d2(0, 1, 2, 3) * d2(2, 3, 0, 1)
    )


def check_exhaustive_4vertex_classification() -> None:
    print("[3/4] Exhaustive 4-vertex digraph enumeration & SNF verification (all 65536 graphs)...")
    perms = list(itertools.permutations(range(4)))

    def is_sc(adj):
        for start in range(4):
            vis = 1 << start
            stack = [start]
            while stack:
                u = stack.pop()
                for v in range(4):
                    if (adj[u] >> v) & 1 and not ((vis >> v) & 1):
                        vis |= 1 << v
                        stack.append(v)
            if vis != 15:
                return False
        return True

    def cycle_cover_count(adj):
        cnt = 0
        for p in perms:
            if all((adj[i] >> p[i]) & 1 for i in range(4)):
                cnt += 1
        return cnt

    def canon(adj):
        best = None
        for p in perms:
            nadj = [0, 0, 0, 0]
            for i in range(4):
                row = 0
                for j in range(4):
                    if (adj[i] >> j) & 1:
                        row |= 1 << p[j]
                nadj[p[i]] = row
            t = tuple(nadj)
            if best is None or t < best:
                best = t
        return best

    def period(adj):
        dist = [-1, -1, -1, -1]
        dist[0] = 0
        q = [0]
        while q:
            u = q.pop(0)
            for v in range(4):
                if (adj[u] >> v) & 1 and dist[v] == -1:
                    dist[v] = dist[u] + 1
                    q.append(v)
        g = 0
        for u in range(4):
            for v in range(4):
                if (adj[u] >> v) & 1:
                    g = math.gcd(g, abs(dist[u] + 1 - dist[v]))
        return g

    sc_all = set()
    sc_cc = {}
    for mask in range(65536):
        adj = [(mask >> (4 * i)) & 15 for i in range(4)]
        if is_sc(adj):
            c = canon(adj)
            sc_all.add(c)
            if c not in sc_cc:
                cc = cycle_cover_count(c)
                if cc > 0:
                    sc_cc[c] = (period(c), cc)

    assert len(sc_all) == 1168, f"Expected 1168 SC graphs, got {len(sc_all)}"
    assert len(sc_cc) == 1100, f"Expected 1100 SC graphs with cycle cover, got {len(sc_cc)}"

    by_per = {1: 0, 2: 0, 4: 0}
    f2_cnt = 0
    unique_cc = 0
    no_unimod_p1 = 0
    for g, (per, cc) in sc_cc.items():
        assert per in (1, 2, 4), f"Unexpected period {per}"
        by_per[per] += 1
        if cc % 2 == 1:
            f2_cnt += 1
        if cc == 1:
            unique_cc += 1
        rows = []
        for u in range(4):
            for v in range(4):
                if (g[u] >> v) & 1:
                    row = [0, 0, 0, 0]
                    row[u] += 2
                    row[v] -= 1
                    rows.append(row)
        snf = snf_4cols(rows)
        assert snf == (1, 1, 1, (1 << per) - 1), f"SNF mismatch for {g}: {snf}"
        if per == 1:
            has_uni = any(abs(det4_int(comb)) == 1 for comb in itertools.combinations(rows, 4))
            if not has_uni:
                no_unimod_p1 += 1

    assert by_per == {1: 1093, 2: 6, 4: 1}, f"Period counts mismatch: {by_per}"
    assert f2_cnt == 516, f"Expected 516 F2-realizable graphs, got {f2_cnt}"
    assert unique_cc == 239, f"Expected 239 combinatorially nonsingular graphs, got {unique_cc}"
    assert no_unimod_p1 == 61, f"Expected 61 period-1 graphs without unimodular minor, got {no_unimod_p1}"
    print("  PASS: 1168 SC, 1100 realizable (1 period-4, 6 period-2, 1093 period-1), 516 over F_2, 239 unique-CC, 61 loopless non-unimodular-minor; SNF=(1,1,1,2^d-1) verified for ALL 1100.")


def check_period2_aut_actions() -> None:
    print("[4/4] Independent rational check of Period-2 normal forms and Aut(Gamma) actions...")
    from fractions import Fraction

    # Test over Q with generic rational parameters
    c = Fraction(3, 2)
    t1 = Fraction(5, 7)
    t2 = Fraction(11, 13)
    t3 = Fraction(2, 5)
    t4 = Fraction(7, 3)

    # Gamma_{2,3} involution: t1' = t2^3 / t1^2, t2' = t2^2 / t1
    t1p = (t2 ** 3) / (t1 ** 2)
    t2p = (t2 ** 2) / t1
    assert (t2p ** 3) / (t1p ** 2) == t1
    assert (t2p ** 2) / t1p == t2

    # Gamma_{2,4} involution: t1' = t2^3 / t1^4, t2' = t2^4 / t1^5
    u1p = (t2 ** 3) / (t1 ** 4)
    u2p = (t2 ** 4) / (t1 ** 5)
    assert (u2p ** 3) / (u1p ** 4) == t1
    assert (u2p ** 4) / (u1p ** 5) == t2
    assert (u1p - u2p) == ((t2 ** 3) / (t1 ** 5)) * (t1 - t2)

    # Gamma_{2,6} D_4 generators preserve nonvanishing of (t1 - t2) and (1 - t3 * t4)
    # s3 swaps the two blocks: (t1', t2', t3', t4') = (t1^2*t4^3, t1^2*t3*t4^4, t2*t4^2, 1/(t1*t4^2))
    v1 = (t1 ** 2) * (t4 ** 3)
    v2 = (t1 ** 2) * t3 * (t4 ** 4)
    v3 = t2 * (t4 ** 2)
    v4 = Fraction(1, 1) / (t1 * (t4 ** 2))
    assert (v1 - v2) == (t1 ** 2) * (t4 ** 3) * (1 - t3 * t4)
    assert (1 - v3 * v4) == (t1 - t2) / t1
    print("  PASS: Period-2 normal form determinants and Aut(Gamma) actions verified.")


def main() -> int:
    check_banned_tokens()
    check_lean_proof()
    check_exhaustive_4vertex_classification()
    check_period2_aut_actions()
    print("\nALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
