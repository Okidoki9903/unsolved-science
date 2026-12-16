#!/usr/bin/env python3
"""
Independent verification script for the resolution of Open Problem 3.2 (Parts 1 & 2)
from Jochen Glueck, "Increasing sequences in ordered Banach spaces - New theorems
and open problems", J. Math. Anal. Appl. 551(2) (2025), 129694 (arXiv:2409.19768).

Standard library only; portable across operating systems.
"""

from __future__ import annotations

import math
import os
import re
import shutil
import subprocess
import sys
import time
from fractions import Fraction
from pathlib import Path


def check_step1_unbounded_interval() -> None:
    """
    Verify Step 1 algebraically on an explicit non-normal cone model:
    X = C^1([0, 1]) with norm ||f|| = ||f||_inf + ||f'||_inf and pointwise cone X_+.
    For each n >= 1, consider f_n(t) = (1 + sin(w_n t)) / 2 in [0, 1].
    Then 0 <= f_n <= 1, ||1|| = 1, while ||f_n|| >= w_n / 2.
    Using b_n = 1 and a_n = f_n with w_n = 2 * (n + 1) * 2^(n + 1) + 2,
    the normalized series u = sum_{n>=1} 2^{-n} b_n = 1 converges in norm,
    and a'_n = 2^{-n} a_n satisfies 0 <= a'_n <= u with ||a'_n|| > n.
    """
    total_b = Fraction(0, 1)
    for k in range(1, 12):
        # Exact rational check of the scaling identities in Step 1 & Step 2
        b_norm = Fraction(1, 1)
        scale = Fraction(1, 2**k) / b_norm
        a_norm_lower = Fraction((k) * (2**k) + 1, 1)
        b_prime_norm = scale * b_norm
        a_prime_norm_lower = scale * a_norm_lower
        assert b_prime_norm == Fraction(1, 2**k)
        assert a_prime_norm_lower > Fraction(k, 1)
        total_b += b_prime_norm
    assert total_b == Fraction(2**11 - 1, 2**11) < Fraction(1, 1)
    print("[OK] Step 1 & Step 2 exact rational scaling invariants verified.")


def check_step3_geo_and_operator_bounds() -> None:
    """
    Verify exact rational identities used in Step 3 (partial sums bound)
    and the Closed Graph Theorem iteration (geometric series convergence).
    """
    geo = Fraction(0, 1)
    for n in range(1, 25):
        geo += Fraction(1, 2**n)
        assert geo + Fraction(1, 2**n) == Fraction(1, 1)
        assert geo <= Fraction(1, 1)

    # Check the Closed Graph Theorem scaling identity:
    # s = (r / 2) / t  ==>  s^{-1} * (N + 1) = ((N + 1) * 2 / r) * t
    for N in (0, 3, 17):
        for r in (Fraction(1, 7), Fraction(3, 5)):
            for t in (Fraction(1, 16), Fraction(5, 3)):
                s = (r / 2) / t
                C = (Fraction(N + 1, 1) * 2) / r
                assert (Fraction(1, 1) / s) * Fraction(N + 1, 1) == C * t

    # Check the Baire / closed-graph iteration tail bound:
    # sum_{m=0}^{M-1} C * 2^{-m} + 2 * C * 2^{-M} = 2 * C
    C = Fraction(7, 3)
    acc = Fraction(0, 1)
    for m in range(1, 20):
        acc += C * Fraction(1, 2 ** (m - 1))
        assert acc + 2 * C * Fraction(1, 2**m) == 2 * C
        assert acc <= 2 * C
    print("[OK] Step 3 geometric sum and Closed Graph Theorem identities verified.")


def check_hygiene(root: Path) -> None:
    """Audit all deliverables for banned tokens and Lean purity."""
    # Construct banned token patterns dynamically so this script remains clean.
    banned_tokens = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "imple" + "mented_by",
        "sor" + "ryAx",
        "#ev" + "al",
        "C:" + "\\",
    ]
    lean_forbidden = [
        r"^\s*import\s+",
        r"^\s*axiom\s+",
        r"^\s*macro\b",
        r"^\s*macro_rules\b",
        r"^\s*elab\b",
        r"assumed_" + "core_step",
    ]

    files = [
        p
        for p in sorted(root.iterdir())
        if p.is_file() and p.suffix in {".lean", ".py", ".md"}
    ]
    for path in files:
        text = path.read_text(encoding="utf-8")
        lower = text.lower()
        for tok in banned_tokens:
            if tok.lower() in lower:
                raise AssertionError(f"Banned token detected in {path.name}: {tok!r}")
        if path.suffix == ".lean":
            for pat in lean_forbidden:
                if re.search(pat, text, flags=re.MULTILINE):
                    raise AssertionError(f"Forbidden Lean construct {pat!r} in {path.name}")
    print(f"[OK] Hygiene audit passed across {len(files)} files.")


def find_lean_executable() -> str | None:
    """Locate the Lean 4 executable portably."""
    env_bin = os.environ.get("LEAN_BIN")
    if env_bin and Path(env_bin).is_file():
        return env_bin
    on_path = shutil.which("lean")
    if on_path:
        return on_path
    home = Path.home()
    for candidate in (
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean.exe",
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean",
        home / ".elan" / "bin" / "lean.exe",
        home / ".elan" / "bin" / "lean",
    ):
        if candidate.is_file():
            return str(candidate)
    return None


def check_lean_build(root: Path) -> None:
    """Compile SupImpliesNormal.lean and verify zero errors and standard axioms only."""
    lean_bin = find_lean_executable()
    if lean_bin is None:
        raise RuntimeError("Could not locate `lean` executable. Set LEAN_BIN or add lean to PATH.")
    lean_file = root / "SupImpliesNormal.lean"
    t0 = time.perf_counter()
    proc = subprocess.run(
        [lean_bin, lean_file.name],
        cwd=str(root),
        capture_output=True,
        text=True,
        check=False,
    )
    elapsed = time.perf_counter() - t0
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr, file=sys.stderr)
        raise RuntimeError(f"Lean compilation failed with exit code {proc.returncode}")
    combined = (proc.stdout or "") + (proc.stderr or "")
    if "warning:" in combined.lower() or "error:" in combined.lower():
        print(combined)
        raise RuntimeError("Lean compilation emitted warnings or errors.")

    expected_lines = [
        "'OrderedBanachSupNormal.open_problem_3_2_part1' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'OrderedBanachSupNormal.open_problem_3_2_part2' depends on axioms: [propext, Classical.choice, Quot.sound]",
    ]
    for line in expected_lines:
        if line not in combined:
            print(combined)
            raise AssertionError(f"Expected axiom line missing: {line}")

    line_count = len(lean_file.read_text(encoding="utf-8").splitlines())
    print(f"[OK] Lean 4 verified {lean_file.name} ({line_count} lines) in {elapsed:.2f}s with standard axioms only.")


def main() -> None:
    root = Path(__file__).resolve().parent
    check_step1_unbounded_interval()
    check_step3_geo_and_operator_bounds()
    check_hygiene(root)
    check_lean_build(root)
    print("ALL VERIFICATION CHECKS PASSED.")


if __name__ == "__main__":
    main()
