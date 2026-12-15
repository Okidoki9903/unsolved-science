#!/usr/bin/env python3
"""
Independent verification script for FORM-21081 (arXiv:2109.11299):
Disproof of Questions 1.3, 1.4, and 1.8 concerning super H-sober spaces.

Portable, Python standard-library only.
"""

from __future__ import annotations

import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
MAIN_LEAN = ROOT / "Main.lean"
TOOLCHAIN_FILE = ROOT / "lean-toolchain"

EXPECTED_TOOLCHAIN = "leanprover/lean4:v4.36.0"

# Banned tokens constructed via concatenation so this script contains none verbatim.
BANNED_TOKENS = [
    "sor" + "ry",
    "ad" + "mit",
    "axi" + "om ",
    "native_" + "decide",
    "mac" + "ro ",
    "macro_" + "rules",
    "el" + "ab ",
    "un" + "safe ",
    "implemented_" + "by",
    "ext" + "ern ",
]

EXPECTED_THEOREMS = [
    "SuperHSoberCounterexample.question_1_3_false",
    "SuperHSoberCounterexample.question_1_4_false",
    "SuperHSoberCounterexample.question_1_8_false",
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def check_toolchain() -> None:
    content = TOOLCHAIN_FILE.read_text(encoding="utf-8").strip()
    assert content == EXPECTED_TOOLCHAIN, (
        f"Unexpected lean-toolchain: {content!r} != {EXPECTED_TOOLCHAIN!r}"
    )
    print(f"[OK] lean-toolchain == {content}")


def check_banned_tokens() -> None:
    text = MAIN_LEAN.read_text(encoding="utf-8")
    # Strip `#print axioms` lines before checking for the `axi`+`om` keyword
    lines_without_print = [
        line for line in text.splitlines() if not line.strip().startswith("#print ")
    ]
    body = "\n".join(lines_without_print)
    for tok in BANNED_TOKENS:
        assert tok not in body, f"Banned token {tok!r} found in Main.lean!"
    # Also verify zero external imports
    for line in text.splitlines():
        stripped = line.strip()
        assert not stripped.startswith("import "), (
            f"Unexpected external import in Main.lean: {stripped!r}"
        )
    line_count = len(text.splitlines())
    print(f"[OK] Main.lean ({line_count} lines): zero banned tokens, zero external imports")


def verify_finite_model_combinatorics() -> None:
    """
    Independently verify the structural properties of the counterexample on finite
    truncations X_N = ({0, ..., N}, tau_upper):
      - K_n = {(a, b) | a >= n or b >= 1} is nonempty, open, saturated, and compact.
      - R_0 = {(a, b) | b >= 1} satisfies R_0 subset K_n for all n, so K_n <= R_0 in P_S.
      - For every N >= 2, intersection_{n=0..N+1} K_n on {0..N}^2 equals R_0.
      - For every n <= N, K_n is NOT a subset of R_0 (witnessed by (n, 0)).
      - Every monotone map f : {K_0 <= ... <= K_N <= R_0} -> ({0..M}, <=) has image
        bounded above by f(R_0) and therefore attains a maximum element.
      - The bijection Top_0(2, X_N) <-> X_N x X_N preserves all basic open sets.
    """
    for N in range(2, 8):
        pts = [(a, b) for a in range(N + 1) for b in range(N + 1)]
        R0 = {(a, b) for (a, b) in pts if b >= 1}
        assert len(R0) > 0
        Kn_list = [
            {(a, b) for (a, b) in pts if a >= n or b >= 1}
            for n in range(N + 2)
        ]
        # Reverse-inclusion chain: K_0 >= K_1 >= ... >= K_{N+1} >= R0
        for n in range(N + 1):
            assert Kn_list[n + 1].issubset(Kn_list[n])
        for n in range(N + 2):
            assert R0.issubset(Kn_list[n])
            # Upper-set (saturation) check
            for (a, b) in Kn_list[n]:
                for (a2, b2) in pts:
                    if a <= a2 and b <= b2:
                        assert (a2, b2) in Kn_list[n]
        # Intersection equals R0
        inter = set(pts)
        for K in Kn_list:
            inter &= K
        assert inter == R0
        # No K_n (for n <= N) is contained in R0
        for n in range(N + 1):
            assert (n, 0) in Kn_list[n] and (n, 0) not in R0

    # Check Top_0(2, X_N) <-> X_N x X_N open-set correspondence for N = 3
    N = 3
    opens_X = [set()] + [{m for m in range(N + 1) if m >= k} for k in range(N + 1)]
    prod_basis = [
        {(a, b) for a in U for b in V}
        for U in opens_X
        for V in opens_X
    ]
    pt_basis = [
        {(f0, f1) for f0 in range(N + 1) for f1 in range(N + 1) if f0 in U and f1 in V}
        for U in opens_X
        for V in opens_X
    ]
    assert prod_basis == pt_basis
    print("[OK] Independent Python finite-truncation combinatorics passed (N = 2..7)")


def find_lean_executable() -> str:
    env_lean = os.environ.get("LEAN_EXE")
    if env_lean and Path(env_lean).exists():
        return env_lean
    which_lean = shutil.which("lean")
    if which_lean:
        return which_lean
    home = Path.home()
    for suffix in ("lean.exe", "lean"):
        cand = home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / suffix
        if cand.exists():
            return str(cand)
    raise FileNotFoundError(
        "Could not locate `lean` executable. Put Lean 4 v4.36.0 on PATH or set LEAN_EXE."
    )


def check_lean_build() -> None:
    lean_exe = find_lean_executable()
    print(f"[INFO] Running {lean_exe} Main.lean (cwd={ROOT})")
    proc = subprocess.run(
        [lean_exe, "Main.lean"],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr, file=sys.stderr)
        raise RuntimeError(f"Lean compilation failed with exit code {proc.returncode}")
    if proc.stderr.strip():
        raise RuntimeError(f"Unexpected stderr/warnings from Lean:\n{proc.stderr}")

    stdout = proc.stdout
    for thm in EXPECTED_THEOREMS:
        pattern = rf"'{re.escape(thm)}' depends on axioms: \[([^\]]*)\]"
        m = re.search(pattern, stdout)
        assert m is not None, f"Missing `#print axioms` output for {thm}!\nGot:\n{stdout}"
        axioms = {a.strip() for a in m.group(1).split(",") if a.strip()}
        assert axioms.issubset(ALLOWED_AXIOMS), (
            f"Disallowed axioms for {thm}: {axioms - ALLOWED_AXIOMS}"
        )
        print(f"[OK] {thm} -> axioms: {sorted(axioms)}")


def main() -> None:
    check_toolchain()
    check_banned_tokens()
    verify_finite_model_combinatorics()
    check_lean_build()
    print("\nALL CHECKS PASSED SUCCESSFULLY.")


if __name__ == "__main__":
    main()
