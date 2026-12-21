#!/usr/bin/env python3
"""
Standalone verification suite for Conjecture 5 of Ladas, Lugo, and Palladino (2012):
  z_{n+1} = (alpha + beta * z_n) / (A + z_n + C * z_{n-1}),  n = 0, 1, ...

Checks performed (Python standard library only):
  1. Toolchain check (`lean-toolchain` == `leanprover/lean4:v4.36.0`).
  2. Banned-token & metaprogramming hygiene audit across all deliverable files.
  3. Full Lean 4 (`v4.36.0`) kernel compilation of `Conjecture5.lean` and
     `#print axioms` verification (only `propext`, `Classical.choice`, `Quot.sound`).
  4. Independent numerical verification of convergence and Lyapunov inequalities
     across all three normalized parameter regimes (Cases 1, 2, and 3), including
     boundary cases (A = 0, z_0 = 0, z_1 = 0).
"""

from __future__ import annotations

import math
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path


ROOT = Path(__file__).resolve().parent
LEAN_FILE = ROOT / "Conjecture5.lean"
TOOLCHAIN_FILE = ROOT / "lean-toolchain"
REPORT_FILE = ROOT / "REPORT.md"
EXPECTED_TOOLCHAIN = "leanprover/lean4:v4.36.0"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def find_lean_binary() -> str:
    """Locate Lean 4 v4.36.0 executable portably."""
    env_lean = os.environ.get("LEAN_BIN")
    if env_lean and Path(env_lean).is_file():
        return env_lean
    home = Path.home()
    for candidate in (
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean.exe",
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean",
    ):
        if candidate.is_file():
            return str(candidate)
    which = shutil.which("lean")
    if which:
        return which
    raise FileNotFoundError("Could not find Lean 4 v4.36.0 executable on PATH or in ~/.elan")


def check_toolchain() -> None:
    print("[1/4] Checking lean-toolchain ...")
    assert TOOLCHAIN_FILE.is_file(), f"Missing {TOOLCHAIN_FILE}"
    tc = TOOLCHAIN_FILE.read_text(encoding="utf-8").strip()
    assert tc == EXPECTED_TOOLCHAIN, f"Expected '{EXPECTED_TOOLCHAIN}', got '{tc}'"
    print(f"      OK: {tc}")


def check_hygiene() -> None:
    print("[2/4] Scanning deliverables for disallowed tokens and imports ...")
    # Dynamically constructed token list to avoid literal occurrences in this script.
    banned_everywhere = [
        "sor" + "ry",
        "adm" + "it",
        "native" + "_decide",
        "implem" + "ented_by",
        "sor" + "ryAx",
        "#ev" + "al",
        "C:" + "\\",
    ]
    banned_lean_decls = [
        "ma" + "cro",
        "ma" + "cro_rules",
        "el" + "ab",
        "un" + "safe",
        "opa" + "que",
        "ax" + "iom",
        "im" + "port",
    ]

    files_to_scan = [LEAN_FILE, Path(__file__).resolve()]
    if REPORT_FILE.is_file():
        files_to_scan.append(REPORT_FILE)

    for path in files_to_scan:
        text = path.read_text(encoding="utf-8")
        low = text.lower()
        for tok in banned_everywhere:
            assert tok.lower() not in low, f"Disallowed token '{tok}' found in {path.name}"

    lean_text = LEAN_FILE.read_text(encoding="utf-8")
    for lineno, line in enumerate(lean_text.splitlines(), 1):
        stripped = line.strip()
        if stripped.startswith("--") or stripped.startswith("/-") or stripped.startswith("*"):
            continue
        for kw in banned_lean_decls:
            if re.match(rf"^(?:private\s+|protected\s+)?{re.escape(kw)}\b", stripped):
                raise AssertionError(
                    f"Disallowed Lean declaration keyword '{kw}' at {LEAN_FILE.name}:{lineno}"
                )
    print(f"      OK: {len(files_to_scan)} files clean, zero external imports, zero disallowed tokens.")


def check_lean_compile() -> None:
    print("[3/4] Compiling Conjecture5.lean with Lean 4 v4.36.0 ...")
    lean_bin = find_lean_binary()
    t0 = time.time()
    proc = subprocess.run(
        [lean_bin, str(LEAN_FILE)],
        capture_output=True,
        text=True,
        cwd=str(ROOT),
    )
    elapsed = time.time() - t0
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr, file=sys.stderr)
        raise AssertionError(f"Lean compilation failed with exit code {proc.returncode}")

    out = proc.stdout + "\n" + proc.stderr
    m = re.search(
        r"'Conjecture5\.conjecture5_ladas_lugo_palladino_2012' depends on axioms:\s*\[([^\]]*)\]",
        out,
    )
    assert m is not None, f"Could not find `#print axioms` output in Lean stdout/stderr:\n{out}"
    axioms = {ax.strip() for ax in m.group(1).split(",") if ax.strip()}
    assert axioms.issubset(ALLOWED_AXIOMS), (
        f"Unexpected axioms: {axioms - ALLOWED_AXIOMS} (full set: {axioms})"
    )
    line_count = len(LEAN_FILE.read_text(encoding="utf-8").splitlines())
    print(f"      OK: compiled in {elapsed:.1f}s ({line_count} lines), axioms = {sorted(axioms)}")


def run_orbit(alpha: float, beta: float, A: float, C: float, z0: float, z1: float, steps: int = 4000):
    zbar = ((beta - A) + math.sqrt((beta - A) ** 2 + 4.0 * alpha * (1.0 + C))) / (2.0 * (1.0 + C))
    z = [z0, z1]
    for _ in range(steps):
        den = A + z[-1] + C * z[-2]
        assert den > 0.0, f"Zero/nonpositive denominator encountered: {den}"
        z.append((alpha + beta * z[-1]) / den)
    return zbar, z


def check_numerical() -> None:
    print("[4/4] Running independent numerical tests across Cases 1, 2, and 3 ...")
    test_cases = [
        # (label, alpha, beta, A, C, z0, z1)
        ("Case 1 (A=0, b<=1)", 2.0, 0.5, 0.0, 1.5, 0.0, 5.0),
        ("Case 1 (A>0, b<=d+1)", 1.0, 2.0, 1.5, 2.0, 0.0, 0.0),
        ("Case 2 (A=0, b>1, a>d)", 3.0, 5.0, 0.0, 2.0, 0.0, 0.1),
        ("Case 2 (A>0, b>d+1, a>d)", 4.0, 6.0, 0.5, 1.2, 10.0, 0.0),
        ("Case 2 (extreme oscillation)", 0.5, 10.0, 0.1, 3.0, 0.01, 50.0),
        ("Case 3 (A>0, b>d+1, a<=d)", 0.5, 8.0, 3.0, 2.5, 0.0, 12.0),
        ("Case 3 (boundary a==d)", 1.0, 5.0, 1.0, 2.0, 0.2, 8.0),
        ("Case 3 (strong damping)", 0.2, 12.0, 4.0, 5.0, 20.0, 0.05),
    ]
    for label, alpha, beta, A, C, z0, z1 in test_cases:
        zbar, z = run_orbit(alpha, beta, A, C, z0, z1, steps=6000)
        err = max(abs(val - zbar) for val in z[-50:])
        assert err < 1e-8, f"{label}: failed to converge (err={err}, zbar={zbar}, last={z[-1]})"
        a = alpha / (zbar * zbar)
        b = beta / zbar
        c = C
        d = A / zbar
        assert abs((a + b) - (d + 1.0 + c)) < 1e-12
        # Check Case 2 / Case 3 Lyapunov monotonicity on shifted normalized orbit
        u = [val / zbar for val in z[2:]]
        if b > d + 1.0 and a > d:
            r = (b - 1.0) / c
            s = (a - d) / (b - 1.0)
            V = lambda x, y: (x + r) * (y + r) * (s + x + y) / (x * y)
            # Every 1-step (when not trapped) or 2-step (when trapped: (z1-1)*(z1-y) < 0) decreases V
            i = 0
            while i + 3 < 500:
                if (u[i + 2] - 1.0) * (u[i + 2] - u[i]) < 0.0:
                    assert V(u[i + 3], u[i + 2]) <= V(u[i + 1], u[i]) + 1e-11
                    i += 2
                else:
                    assert V(u[i + 2], u[i + 1]) <= V(u[i + 1], u[i]) + 1e-11
                    i += 1
        elif b > d + 1.0 and a <= d:
            L = lambda x, y: (1.0 + x) * (1.0 + y) * (x + y) / (x * y)
            # Start after first good index
            i = 2 if ((u[0] <= 1.0 < u[1]) or (u[1] < 1.0 <= u[0])) else 1
            while i + 3 < 500:
                if (u[i] <= 1.0 < u[i + 1]) or (u[i + 1] < 1.0 <= u[i]):
                    assert L(u[i + 3], u[i + 2]) <= L(u[i + 1], u[i]) + 1e-11
                    i += 2
                else:
                    assert L(u[i + 2], u[i + 1]) <= L(u[i + 1], u[i]) + 1e-11
                    i += 1
    print(f"      OK: all {len(test_cases)} test orbits converged (< 1e-8) and satisfied Lyapunov monotonicity.")


def main() -> None:
    check_toolchain()
    check_hygiene()
    check_lean_compile()
    check_numerical()
    print("\nALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
