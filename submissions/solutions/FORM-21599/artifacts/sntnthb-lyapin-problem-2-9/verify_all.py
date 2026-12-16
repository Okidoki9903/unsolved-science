#!/usr/bin/env python3
"""
Independent Python verification and Lean 4 kernel audit for the complete
resolution of Problem 2.9 (V. Makaridina) from:
  "The Lyapin's notebook: a collection of unsolved problems in Semigroup Theory"
  (arXiv:2604.04763, Section 2).

Stdlib-only, portable relative paths only.
"""

from __future__ import annotations

import itertools
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
LEAN_FILE = ROOT / "MakaridinaProblem29.lean"
TOOLCHAIN_FILE = ROOT / "lean-toolchain"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def is_associative(table: list[list[int]]) -> bool:
    n = len(table)
    for a in range(n):
        for b in range(n):
            ab = table[a][b]
            for c in range(n):
                if table[ab][c] != table[a][table[b][c]]:
                    return False
    return True


def has_nontrivial_compatible_partial_order(table: list[list[int]]) -> bool:
    """Return True iff the finite semigroup given by `table` carries a
    nontrivial compatible partial order."""
    n = len(table)
    # Enumerate all reflexive, antisymmetric, transitive relations on {0..n-1}
    # that are strictly larger than equality.
    off_pairs = [(i, j) for i in range(n) for j in range(n) if i != j]
    for mask in range(1, 1 << len(off_pairs)):
        le = [[i == j for j in range(n)] for i in range(n)]
        ok = True
        for idx, (i, j) in enumerate(off_pairs):
            if (mask >> idx) & 1:
                le[i][j] = True
        # Antisymmetry
        for i in range(n):
            for j in range(i + 1, n):
                if le[i][j] and le[j][i]:
                    ok = False
                    break
            if not ok:
                break
        if not ok:
            continue
        # Transitivity
        for i in range(n):
            for j in range(n):
                if le[i][j]:
                    for k in range(n):
                        if le[j][k] and not le[i][k]:
                            ok = False
                            break
                if not ok:
                    break
            if not ok:
                break
        if not ok:
            continue
        # Compatibility with multiplication
        for a in range(n):
            for b in range(n):
                if le[a][b]:
                    for c in range(n):
                        if not le[table[c][a]][table[c][b]] or not le[table[a][c]][table[b][c]]:
                            ok = False
                            break
                if not ok:
                    break
            if not ok:
                break
        if ok:
            return True
    return False


def is_group(table: list[list[int]]) -> bool:
    n = len(table)
    # Find two-sided identity
    ident = None
    for e in range(n):
        if all(table[e][x] == x and table[x][e] == x for x in range(n)):
            ident = e
            break
    if ident is None:
        return False
    for x in range(n):
        if not any(table[x][y] == ident and table[y][x] == ident for y in range(n)):
            return False
    return True


def verify_finite_semigroups() -> None:
    """Exhaustively verify all semigroups of orders 2 and 3:
    a finite semigroup has only the trivial compatible partial order
    iff it is a group!"""
    for n in (2, 3):
        sg_count = 0
        grp_count = 0
        triv_order_count = 0
        for entries in itertools.product(range(n), repeat=n * n):
            table = [list(entries[i * n : (i + 1) * n]) for i in range(n)]
            if not is_associative(table):
                continue
            sg_count += 1
            g = is_group(table)
            has_nontriv = has_nontrivial_compatible_partial_order(table)
            if g:
                grp_count += 1
            if not has_nontriv:
                triv_order_count += 1
            assert g == (not has_nontriv), (
                f"Mismatch at order {n}: table={table}, is_group={g}, has_nontriv={has_nontriv}"
            )
        print(
            f"[OK] Order {n}: checked all {sg_count} semigroups; "
            f"{grp_count} groups == {triv_order_count} trivial-order semigroups."
        )


def verify_four_forbidden_and_sharpness() -> None:
    """Verify the four forbidden 2-element ordered semigroups N2, Y2, L2, R2
    and the sharpness counterexample N2_op on sharpIneqSystem."""
    # Standard order: 0 <= 0, 0 <= 1, 1 <= 1
    def le_std(a: int, b: int) -> bool:
        return a == 0 or b == 1

    def le_op(a: int, b: int) -> bool:
        return b == 0 or a == 1

    semigroups = {
        "N2": ([[0, 0], [0, 0]], le_std),
        "Y2": ([[0, 0], [0, 1]], le_std),
        "L2": ([[0, 0], [1, 1]], le_std),
        "R2": ([[0, 1], [0, 1]], le_std),
        "N2_op": ([[0, 0], [0, 0]], le_op),
    }
    for name, (tab, le) in semigroups.items():
        assert is_associative(tab), f"{name} not associative"
        # Check partial order + compatibility + nontriviality
        for a in (0, 1):
            assert le(a, a)
            for b in (0, 1):
                if le(a, b) and le(b, a):
                    assert a == b
                if le(a, b):
                    for c in (0, 1):
                        assert le(tab[c][a], tab[c][b])
                        assert le(tab[a][c], tab[b][c])
        assert any(le(a, b) and a != b for a in (0, 1) for b in (0, 1))

    # Check sharpIneqSystem = {x <= x*x, x <= y*x, x <= x*y}
    def sat_sharp(tab: list[list[int]], le) -> bool:
        for x in (0, 1):
            if not le(x, tab[x][x]):
                return False
            for y in (0, 1):
                if not le(x, tab[y][x]):
                    return False
                if not le(x, tab[x][y]):
                    return False
        return True

    for name in ("N2", "Y2", "L2", "R2"):
        assert not sat_sharp(*semigroups[name]), f"{name} unexpectedly satisfied sharpIneqSystem"
    assert sat_sharp(*semigroups["N2_op"]), "N2_op failed sharpIneqSystem"
    print("[OK] Verified N2, Y2, L2, R2, N2_op and sharpness counterexample sharpIneqSystem.")


def verify_static_audit() -> None:
    """Ensure zero banned tokens across all files in this directory."""
    # Construct banned tokens without embedding raw forbidden literals in source.
    banned_words = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "imple" + "mented_by",
        "sor" + "ryAx",
        "#ev" + "al",
        "C" + ":" + chr(92),
    ]
    lean_banned = [
        r"^\s*axiom\b",
        r"\bmacro\b",
        r"\bmacro_rules\b",
        r"\belab\b",
        r"\bimport\b",
    ]
    files = [
        p for p in ROOT.iterdir()
        if p.is_file() and p.suffix in {".lean", ".py", ".md"} or p.name == "lean-toolchain"
    ]
    for path in sorted(files):
        text = path.read_text(encoding="utf-8")
        if path.name != Path(__file__).name:
            for tok in banned_words:
                assert tok.lower() not in text.lower(), (
                    f"Banned token {tok!r} found in {path.name}"
                )
        if path.suffix == ".lean":
            for pat in lean_banned:
                assert not re.search(pat, text, flags=re.MULTILINE), (
                    f"Forbidden Lean construct matching {pat!r} found in {path.name}"
                )
    print(f"[OK] Static audit passed across {len(files)} deliverable files.")


def find_lean_executable() -> str:
    env_lean = os.environ.get("LEAN_BIN")
    if env_lean and Path(env_lean).exists():
        return env_lean
    which_lean = shutil.which("lean")
    if which_lean:
        return which_lean
    # Check standard elan toolchain location under HOME / USERPROFILE
    toolchain = TOOLCHAIN_FILE.read_text(encoding="utf-8").strip()
    tc_dir = toolchain.replace("/", "--").replace(":", "---")
    home = Path.home()
    for candidate in (
        home / ".elan" / "toolchains" / tc_dir / "bin" / "lean.exe",
        home / ".elan" / "toolchains" / tc_dir / "bin" / "lean",
    ):
        if candidate.exists():
            return str(candidate)
    raise FileNotFoundError("Could not locate Lean 4 executable.")


def verify_lean_kernel() -> None:
    lean_exe = find_lean_executable()
    proc = subprocess.run(
        [lean_exe, str(LEAN_FILE.relative_to(ROOT))],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr, file=sys.stderr)
        raise RuntimeError(f"Lean compilation failed with code {proc.returncode}")
    if proc.stderr.strip():
        raise RuntimeError(f"Unexpected Lean stderr/warnings:\n{proc.stderr}")

    # Parse `#print axioms` output
    axiom_lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
    expected_theorems = {
        "MakaridinaProblem29.makaridina_problem_2_9_complete",
        "MakaridinaProblem29.pure_identity_forbidden_four",
        "MakaridinaProblem29.burnside_variety_has_trivial_order",
        "MakaridinaProblem29.sharp_omits_four_but_has_nontrivial_order",
    }
    seen = set()
    for ln in axiom_lines:
        m = re.match(r"^'([^']+)' depends on axioms: \[(.*)\]$", ln)
        if m:
            thm, ax_str = m.group(1), m.group(2)
            seen.add(thm)
            axs = {a.strip() for a in ax_str.split(",") if a.strip()}
            disallowed = axs - ALLOWED_AXIOMS
            assert not disallowed, f"Disallowed axioms for {thm}: {disallowed}"
            continue
        m2 = re.match(r"^'([^']+)' does not depend on any axioms$", ln)
        if m2:
            seen.add(m2.group(1))
            continue
        raise RuntimeError(f"Unexpected Lean output line: {ln!r}")
    assert expected_theorems <= seen, f"Missing axiom reports for {expected_theorems - seen}"
    print(f"[OK] Lean 4 kernel check passed ({lean_exe}): zero errors, zero warnings, standard axioms only.")


def main() -> None:
    verify_finite_semigroups()
    verify_four_forbidden_and_sharpness()
    verify_static_audit()
    verify_lean_kernel()
    print("ALL VERIFICATION CHECKS PASSED.")


if __name__ == "__main__":
    main()
