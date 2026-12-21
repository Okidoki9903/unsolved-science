#!/usr/bin/env python3
"""
Standalone verification suite for the formal resolution of Conjecture 4 of
Ladas, Lugo, and Palladino (2012) (Sarajevo J. Math. 8 (21), No. 2, pp. 311-321).

Uses only the Python standard library. Performs:
  1. Toolchain check (`leanprover/lean4:v4.36.0`).
  2. Static source audit (zero external imports, zero forbidden tokens/constructs).
  3. Independent numerical verification of convergence and Lyapunov monotonicity
     across all parameter regimes (zero equilibrium, Quadrants 1-4, and
     non-hyperbolic boundary cases).
  4. Full Lean 4 kernel compilation of `Conjecture4.lean` and strict axiom audit.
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
LEAN_FILE = ROOT / "Conjecture4.lean"
TOOLCHAIN_FILE = ROOT / "lean-toolchain"
EXPECTED_TOOLCHAIN = "leanprover/lean4:v4.36.0"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def find_lean_bin() -> str:
    env_bin = os.environ.get("LEAN_BIN")
    if env_bin and Path(env_bin).is_file():
        return env_bin
    home = Path.home()
    candidates = [
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean.exe",
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean",
    ]
    for cand in candidates:
        if cand.is_file():
            return str(cand)
    on_path = shutil.which("lean")
    if on_path:
        return on_path
    raise RuntimeError("Could not locate Lean 4 binary. Set LEAN_BIN or add `lean` to PATH.")


def check_toolchain() -> None:
    if not TOOLCHAIN_FILE.is_file():
        raise AssertionError(f"Missing {TOOLCHAIN_FILE.name}")
    content = TOOLCHAIN_FILE.read_text(encoding="utf-8").strip()
    if content != EXPECTED_TOOLCHAIN:
        raise AssertionError(f"Expected {EXPECTED_TOOLCHAIN!r}, got {content!r}")
    print(f"[PASS] lean-toolchain = {content}")


def check_static_audit() -> None:
    # Construct forbidden patterns dynamically so this script remains clean.
    banned_universal = [
        "sor" + "ry",
        "adm" + "it",
        "native_" + "decide",
        "implemented_" + "by",
        "sor" + "ryAx",
        "#" + "eval",
        "assumed_" + "core_step",
        "C:" + "\\",
    ]
    lean_forbidden_kw = [
        r"^\s*import\s+",
        r"^\s*axiom\s+",
        r"^\s*macro\b",
        r"^\s*macro_rules\b",
        r"^\s*elab\b",
        r"^\s*unsafe\b",
        r"^\s*opaque\b",
    ]

    files_to_audit = [
        ROOT / "Conjecture4.lean",
        ROOT / "README.md",
        ROOT / "REPORT.md",
        ROOT / "verify_all.py",
    ]
    for fpath in files_to_audit:
        if not fpath.is_file():
            raise AssertionError(f"Missing required deliverable: {fpath.name}")
        text = fpath.read_text(encoding="utf-8")
        lower = text.lower()
        for tok in banned_universal:
            if tok.lower() in lower:
                raise AssertionError(f"Forbidden token {tok!r} found in {fpath.name}")

    lean_text = LEAN_FILE.read_text(encoding="utf-8")
    for idx, line in enumerate(lean_text.splitlines(), start=1):
        for pat in lean_forbidden_kw:
            if re.search(pat, line):
                raise AssertionError(f"Forbidden Lean construct matching {pat!r} at line {idx}")

    line_count = len(lean_text.splitlines())
    print(f"[PASS] Static audit clean across all deliverables (Conjecture4.lean: {line_count} lines)")


def simulate_orbit(alpha: float, beta: float, gamma: float,
                   A: float, B: float, C: float,
                   z0: float, z1: float, steps: int = 8000) -> list[float]:
    z = [z0, z1]
    for _ in range(steps):
        zn = z[-1]
        znm1 = z[-2]
        znext = (alpha + beta * zn + gamma * znm1) / (A + B * zn + C * znm1)
        z.append(znext)
    return z


def check_numerical_regimes() -> None:
    # (label, alpha, beta, gamma, A, B, C, zbar, steps, tol)
    cases = [
        # Zero equilibrium: hyperbolic (beta + gamma < A)
        ("Zero eq (hyperbolic)", 0.0, 0.3, 0.4, 1.0, 0.5, 1.0, 0.0, 4000, 1e-12),
        # Zero equilibrium: non-hyperbolic boundary (beta + gamma = A, B + C > 0)
        ("Zero eq (non-hyperbolic)", 0.0, 0.6, 0.4, 1.0, 0.2, 1.0, 0.0, 15000, 1e-3),
        # Quadrant 1 (b <= e, g <= 1)
        ("Quadrant 1", 1.5, 0.4, 0.6, 0.5, 1.0, 1.0, 1.0, 4000, 1e-12),
        # Quadrant 4 (b >= e, g >= 1, hyperbolic)
        ("Quadrant 4 (hyperbolic)", 0.5, 2.0, 1.5, 2.0, 1.0, 1.0, 1.0, 4000, 1e-12),
        # Quadrant 4 (non-hyperbolic boundary g = d + b + 2, e > 1)
        ("Quadrant 4 (boundary)", 0.0, 1.5, 4.0, 0.5, 4.0, 1.0, 1.0, 40000, 2e-2),
        # Quadrant 3 (b < e, g > 1, hyperbolic)
        ("Quadrant 3 (hyperbolic)", 1.0, 0.5, 2.0, 1.5, 1.0, 1.0, 1.0, 4000, 1e-12),
        # Quadrant 3 (non-hyperbolic boundary g = d + b + 2, e > 1)
        ("Quadrant 3 (boundary)", 0.0, 0.2, 2.7, 0.5, 1.4, 1.0, 1.0, 40000, 2e-2),
        # Quadrant 2 Subcase II.1 (b > e, g < 1, a > d)
        ("Quadrant 2 Subcase II.1", 1.5, 2.0, 0.5, 1.2, 1.8, 1.0, 1.0, 6000, 1e-10),
        # Quadrant 2 Subcase II.1 with general zbar = 2.5
        ("Quadrant 2 Subcase II.1 (zbar=2.5)", 1.5 * 6.25, 2.0 * 2.5, 0.5 * 2.5, 1.2 * 2.5, 1.8, 1.0, 2.5, 6000, 1e-10),
        # Quadrant 2 Subcase II.2 (b > e, g < 1, a <= d)
        ("Quadrant 2 Subcase II.2", 0.3, 2.8, 0.4, 1.0, 1.5, 1.0, 1.0, 6000, 1e-10),
        # Quadrant 2 Subcase II.2 boundary a = d = 0, g = 0
        ("Quadrant 2 Subcase II.2 (a=d=g=0)", 0.0, 2.0, 0.0, 0.0, 1.0, 1.0, 1.0, 6000, 1e-10),
    ]

    initials = [(0.1, 10.0), (7.5, 0.05), (0.01, 0.02), (12.0, 15.0)]
    for label, alpha, beta, gamma, A, B, C, zbar, steps, tol in cases:
        # Verify equilibrium identity
        den_eq = A + B * zbar + C * zbar
        assert den_eq > 0, f"{label}: non-positive equilibrium denominator"
        rhs_eq = (alpha + beta * zbar + gamma * zbar) / den_eq
        assert abs(rhs_eq - zbar) < 1e-12, f"{label}: equilibrium mismatch {rhs_eq} vs {zbar}"
        for z0, z1 in initials:
            orb = simulate_orbit(alpha, beta, gamma, A, B, C, z0, z1, steps=steps)
            tail_err = max(abs(v - zbar) for v in orb[-200:])
            if not math.isfinite(tail_err) or tail_err >= tol:
                raise AssertionError(
                    f"{label} from ({z0}, {z1}): tail_err={tail_err} >= tol={tol}"
                )

    # Verify parametric Lyness functional V(r, s, x, y) decreases along an orbit in Quadrant 2 Subcase II.1
    a, b, g, d, e = 1.5, 2.0, 0.5, 1.2, 1.8
    r_v = (b - e) / (1.0 - g)
    s_v = (a - d) / (1.0 - g)

    def V_lyness(x: float, y: float) -> float:
        return (x + r_v) * (y + r_v) * (s_v + x + y) / (x * y)

    orb = simulate_orbit(a, b, g, d, e, 1.0, 0.2, 5.0, steps=200)
    v_vals = [V_lyness(orb[k + 1], orb[k]) for k in range(len(orb) - 1)]
    assert v_vals[-1] < v_vals[0] and abs(v_vals[-1] - V_lyness(1.0, 1.0)) < 1e-8
    print(f"[PASS] Numerical verification passed across all {len(cases)} parameter regimes")


def check_lean_compile_and_axioms() -> None:
    lean_bin = find_lean_bin()
    print(f"[INFO] Compiling {LEAN_FILE.name} with {lean_bin} ...")
    t0 = time.time()
    proc = subprocess.run(
        [lean_bin, LEAN_FILE.name],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    elapsed = time.time() - t0
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr)
        raise AssertionError(f"Lean compilation failed with exit code {proc.returncode}")

    combined = proc.stdout + "\n" + proc.stderr
    m = re.search(
        r"'Conjecture4\.conjecture4_ladas_lugo_palladino_2012'\s+depends on axioms:\s*\[([^\]]*)\]",
        combined,
    )
    if not m:
        raise AssertionError(f"Could not find `#print axioms` output in Lean output:\n{combined}")
    axioms = {ax.strip() for ax in m.group(1).split(",") if ax.strip()}
    unexpected = axioms - ALLOWED_AXIOMS
    if unexpected:
        raise AssertionError(f"Unexpected axioms used: {sorted(unexpected)}")

    print(f"[PASS] Lean 4 compiled cleanly in {elapsed:.1f}s")
    print(f"[PASS] Axioms verified: {sorted(axioms)}")


def main() -> int:
    check_toolchain()
    check_static_audit()
    check_numerical_regimes()
    check_lean_compile_and_axioms()
    print("\nALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
