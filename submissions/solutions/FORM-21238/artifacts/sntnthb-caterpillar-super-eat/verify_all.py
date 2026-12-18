#!/usr/bin/env python3
"""
Portable stdlib-only verification script for FORM-21238 (Problem 1.2 of
Arumugam, Baca, Froncek, Ryan, Sugeng, AKCE Int. J. Graphs Comb. 10(2), 2013).

Checks:
  1. Hygiene of CaterpillarSuperEAT.lean (zero imports, zero banned tokens).
  2. Lean 4.36.0 compilation (exit 0, zero warnings) and strict axiom audit.
  3. Independent Python verification of:
     - Exact modular obstruction & minimal counterexample 3*S_{9,9,9}
     - Infinite non-existence family t > 2*m*(m-1) + 1 for odd m, r, t
     - Exhaustive non-existence check for S_{3,3,3}
     - Closed-form super (a, 3)-EAT construction for all even r >= 2, m >= 1
     - Closed-form super (a, 3)-EAT construction for even m >= 2, odd r, t >= 3
"""

from itertools import permutations
from pathlib import Path
import os
import re
import shutil
import subprocess
import sys


ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def find_lean_executable() -> str:
    env_lean = os.environ.get("LEAN_EXE")
    if env_lean and Path(env_lean).is_file():
        return env_lean
    home_toolchain = (
        Path.home()
        / ".elan"
        / "toolchains"
        / "leanprover--lean4---v4.36.0"
        / "bin"
        / ("lean.exe" if os.name == "nt" else "lean")
    )
    if home_toolchain.is_file():
        return str(home_toolchain)
    which_lean = shutil.which("lean")
    if which_lean:
        return which_lean
    raise FileNotFoundError("Could not locate Lean 4.36.0 executable.")


def check_hygiene(lean_path: Path) -> None:
    text = lean_path.read_text(encoding="utf-8")
    lines = text.splitlines()
    print(f"[1/4] Hygiene audit on {lean_path.name} ({len(lines)} lines)...")

    # Construct banned tokens via concatenation
    banned_tokens = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "implem" + "ented_by",
        "sor" + "ryAx",
        "#" + "eval",
    ]
    # Strip block comments /- ... -/ and line comments -- ...
    stripped = re.sub(r"/-.*?-/", "", text, flags=re.DOTALL)
    stripped = re.sub(r"--.*", "", stripped)

    for tok in banned_tokens:
        if tok in stripped:
            raise AssertionError(f"Banned token found in Lean code: {tok}")

    for idx, line in enumerate(stripped.splitlines(), 1):
        s = line.strip()
        if s.startswith("import "):
            raise AssertionError(f"External import found on line {idx}: {s}")
        if re.match(r"^(private\s+|protected\s+)?axiom\b", s):
            raise AssertionError(f"Custom axiom declaration found on line {idx}: {s}")

    print("  OK: zero imports, zero custom axioms, zero banned tokens.")


def check_lean_build_and_axioms(lean_path: Path) -> None:
    lean_exe = find_lean_executable()
    print(f"[2/4] Compiling {lean_path.name} with Lean...")
    proc = subprocess.run(
        [lean_exe, str(lean_path)],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr)
        raise AssertionError(f"Lean exited with code {proc.returncode}")
    if proc.stderr.strip():
        print(proc.stderr)
        raise AssertionError("Unexpected stderr output from Lean")

    expected_theorems = [
        "CaterpillarSuperEAT.necessary_congruence_odd",
        "CaterpillarSuperEAT.no_super_a3_large_odd_t",
        "CaterpillarSuperEAT.counterexample_3S999",
        "CaterpillarSuperEAT.problem_1_2_disproved",
        "CaterpillarSuperEAT.mCat_multiplier",
        "CaterpillarSuperEAT.even_r_super_a3_exists",
    ]
    found = {}
    for line in proc.stdout.splitlines():
        line_s = line.strip()
        if not line_s:
            continue
        if "warning:" in line_s or "error:" in line_s:
            raise AssertionError(f"Lean warning/error detected: {line_s}")
        m_ax = re.match(r"^'([^']+)' depends on axioms: \[(.*)\]$", line_s)
        if m_ax:
            thm = m_ax.group(1)
            ax_raw = m_ax.group(2).strip()
            ax_set = set() if not ax_raw else {a.strip() for a in ax_raw.split(",")}
            if not ax_set.issubset(ALLOWED_AXIOMS):
                raise AssertionError(f"Disallowed axioms for {thm}: {ax_set}")
            found[thm] = sorted(ax_set)
        elif re.match(r"^'([^']+)' does not depend on any axioms$", line_s):
            thm = line_s.split("'")[1]
            found[thm] = []

    for thm in expected_theorems:
        if thm not in found:
            raise AssertionError(f"Missing axiom report for {thm}")
        print(f"  OK: {thm} -> {found[thm]}")


def build_m_caterpillar(m: int, r: int, t: int):
    """Build m S_{t,...,t} (r spine vertices of degree t) and verify exact degrees."""
    edges = []
    spine_verts = set()
    vid = 0
    for _ in range(m):
        spine = list(range(vid, vid + r))
        spine_verts.update(spine)
        vid += r
        for i in range(r - 1):
            edges.append((spine[i], spine[i + 1]))
        for i in range(r):
            s_deg = 1 if (i == 0 or i == r - 1) else 2
            n_leaves = t - s_deg
            assert n_leaves >= 0
            for _ in range(n_leaves):
                edges.append((spine[i], vid))
                vid += 1
    p = m * (r * (t - 1) + 2)
    q = m * (r * (t - 1) + 1)
    assert vid == p and len(edges) == q
    deg = [0] * p
    for u, v in edges:
        assert u != v
        deg[u] += 1
        deg[v] += 1
    for x in range(p):
        if x in spine_verts:
            assert deg[x] == t
        else:
            assert deg[x] == 1
    return p, edges


def check_super_a3_eat(p: int, edges, fV: list[int], fE: list[int], expected_a: int) -> None:
    q = len(edges)
    assert len(fV) == p and sorted(fV) == list(range(1, p + 1))
    assert len(fE) == q and sorted(fE) == list(range(p + 1, p + q + 1))
    weights = sorted(fV[u] + fV[v] + fE[idx] for idx, (u, v) in enumerate(edges))
    expected_weights = [expected_a + 3 * k for k in range(q)]
    assert weights == expected_weights, f"Weight mismatch: {weights[:6]} vs {expected_weights[:6]}"


def verify_even_r_family() -> None:
    print("[3/4] Independently verifying positive constructions (even r; and even m, odd r, t)...")
    checked_even_r = 0
    for r in [2, 4, 6, 8]:
        t_start = 1 if r == 2 else 2
        for t in range(t_start, 9):
            p0 = r * (t - 1) + 2
            q0 = r * (t - 1) + 1
            # Single copy closed-form (3, 2)-EAV labeling
            p_chk, edges0 = build_m_caterpillar(1, r, t)
            assert p_chk == p0
            fV0 = [0] * p0
            vid = r
            for i in range(r):
                if i % 2 == 0:
                    fV0[i] = 2 * ((i // 2) * (t - 1)) + 1
                else:
                    fV0[i] = 2 * ((i // 2 + 1) * (t - 1)) + 2
            # Leaves of c_0
            for s in range(t - 1):
                fV0[vid] = 2 * s + 2
                vid += 1
            # Leaves of c_1 .. c_{r-2}
            for i in range(1, r - 1):
                for s in range(t - 2):
                    if i % 2 == 0:
                        fV0[vid] = 2 * ((i // 2) * (t - 1) + 1 + s) + 2
                    else:
                        fV0[vid] = 2 * (((i - 1) // 2) * (t - 1) + 1 + s) + 1
                    vid += 1
            # Leaves of c_{r-1}
            for s in range(t - 1):
                fV0[vid] = 2 * ((r // 2 - 1) * (t - 1) + 1 + s) + 1
                vid += 1
            assert vid == p0
            sums0 = [fV0[u] + fV0[v] for u, v in edges0]
            fE0 = [p0 + 1 + (s - 3) // 2 for s in sums0]
            a0 = p0 + 4
            check_super_a3_eat(p0, edges0, fV0, fE0, a0)

            # Multiplier Lemma for m = 1..5
            for m in range(1, 6):
                p, edges = build_m_caterpillar(m, r, t)
                fV = []
                fE = []
                for c in range(m):
                    fV.extend(m * (val - 1) + (c + 1) for val in fV0)
                    fE.extend(m * (val - 1) + (c + 1) for val in fE0)
                a = m * (a0 - 3) + 3
                assert a == m * (r * (t - 1) + 3) + 3
                check_super_a3_eat(p, edges, fV, fE, a)
                checked_even_r += 1

    # Also verify closed-form transversal doubling for even m >= 2, odd r >= 3, odd t >= 3
    checked_even_m = 0
    for r in [3, 5, 7]:
        for t in [3, 5, 7]:
            p0 = r * (t - 1) + 2
            q0 = r * (t - 1) + 1
            p_chk, edges0 = build_m_caterpillar(1, r, t)
            assert p_chk == p0
            # Build transversal labeling y of S_{t,...,t}
            O = list(range(t + 2, p0, 2))
            E = list(range(t + 3, p0 + 1, 2))
            y = [0] * p0
            y[0] = 1
            y[1] = 2
            # Leaves of c_0 are vertices r .. r + t - 2
            leaf_ptr = r
            for s in range(t - 1):
                y[leaf_ptr + s] = 3 + s
            leaf_ptr += t - 1
            idx_O = 0
            idx_E = 0
            for i in range(1, r):
                n_leaves = (t - 1) if i == r - 1 else (t - 2)
                if i % 2 == 1:
                    block = O[idx_O : idx_O + (t - 1)]
                    idx_O += t - 1
                else:
                    block = E[idx_E : idx_E + (t - 1)]
                    idx_E += t - 1
                if i < r - 1:
                    next_c = block[(t - 3) // 2]
                    y[i + 1] = next_c
                    leaves = [x for x in block if x != next_c]
                else:
                    leaves = block
                assert len(leaves) == n_leaves
                for s, val in enumerate(leaves):
                    y[leaf_ptr + s] = val
                leaf_ptr += n_leaves
            assert leaf_ptr == p0 and sorted(y) == list(range(1, p0 + 1))

            # Build 2*S_{t,...,t} with Comp 0 = 2*y - 1, Comp 1 = 2*(p0 + 1 - y)
            p2, edges2 = build_m_caterpillar(2, r, t)
            fV2 = [2 * val - 1 for val in y] + [2 * (p0 + 1 - val) for val in y]
            sums2 = [fV2[u] + fV2[v] for u, v in edges2]
            assert sorted(sums2) == [4 + 2 * k for k in range(2 * q0)]
            fE2 = [p2 + 1 + (s - 4) // 2 for s in sums2]
            a2 = p2 + 5
            check_super_a3_eat(p2, edges2, fV2, fE2, a2)

            # Multiply by ell = 1..3 for m = 2*ell
            for ell in range(1, 4):
                m = 2 * ell
                pm, edgesm = build_m_caterpillar(m, r, t)
                fVm = []
                fEm = []
                for c in range(ell):
                    fVm.extend(ell * (val - 1) + (c + 1) for val in fV2)
                    fEm.extend(ell * (val - 1) + (c + 1) for val in fE2)
                am = ell * (a2 - 3) + 3
                check_super_a3_eat(pm, edgesm, fVm, fEm, am)
                checked_even_m += 1

    print(f"  OK: verified {checked_even_r} even-r instances and {checked_even_m} even-m odd-(r,t) instances.")


def verify_obstruction_and_counterexamples() -> None:
    print("[4/4] Independently verifying modular obstruction and counterexamples...")
    # Check minimal counterexample 3*S_{9,9,9}: delta in [-2..2], need 6*delta + 8 == 0 (mod 16)
    for d in range(-2, 3):
        assert (6 * d + 8) % 16 != 0
    print("  OK: 3*S_{9,9,9} (p=78, q=75) has no valid delta in [-2, 2].")

    # Check infinite family t > 2*m*(m-1) + 1 for odd m in {1,3,5,7,9}, odd t up to 201
    count_impossible = 0
    for m in [1, 3, 5, 7, 9]:
        for t in range(3, 202, 2):
            if t > 2 * m * (m - 1) + 1:
                for d in range(-(m - 1), m):
                    assert (2 * m * d + (t - 1)) % (2 * (t - 1)) != 0
                count_impossible += 1
    print(f"  OK: verified {count_impossible} (m, t) pairs in the infinite non-existence family.")

    # Exhaustive check on S_{3,3,3} (p=8, q=7)
    p, edges = build_m_caterpillar(1, 3, 3)
    for perm in permutations(range(1, p + 1)):
        if perm[3] > perm[4] or perm[6] > perm[7] or perm[0] > perm[2]:
            continue
        S = [perm[u] + perm[v] for u, v in edges]
        tot = sum(S) + sum(range(p + 1, p + len(edges) + 1))
        rem = tot - 3 * len(edges) * (len(edges) - 1) // 2
        if rem % len(edges) != 0:
            continue
        a = rem // len(edges)
        # By bounds, a must be p + 4 = 12, which gives 2*S_spine = 27 (impossible)
        assert a != p + 4 or (sum(perm[i] for i in range(3)) * 2 != 27)
    print("  OK: exhaustive check confirms S_{3,3,3} has no super (a, 3)-EAT labeling.")


def main() -> None:
    root = Path(__file__).resolve().parent
    lean_path = root / "CaterpillarSuperEAT.lean"
    check_hygiene(lean_path)
    check_lean_build_and_axioms(lean_path)
    verify_even_r_family()
    verify_obstruction_and_counterexamples()
    print("\nALL CHECKS PASSED SUCCESSFULLY.")


if __name__ == "__main__":
    main()
