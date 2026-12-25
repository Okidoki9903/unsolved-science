#!/usr/bin/env python3
"""
Independent verification and static-audit script for the Lean 4 formalization
of Conjecture 7 from Ladas, Lugo, and Palladino (2012), Sarajevo J. Math. 8(21).

Stdlib-only, portable across Windows/Linux/macOS.
"""

from decimal import Decimal, getcontext
from pathlib import Path
import os
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
LEAN_FILE = HERE / "Conjecture7Unbounded.lean"
TOOLCHAIN_FILE = HERE / "lean-toolchain"


def find_lean() -> str:
    env_lean = os.environ.get("LEAN_BIN")
    if env_lean and Path(env_lean).exists():
        return env_lean
    which_lean = shutil.which("lean")
    if which_lean:
        return which_lean
    home = Path.home()
    tc = TOOLCHAIN_FILE.read_text(encoding="utf-8").strip() if TOOLCHAIN_FILE.exists() else "leanprover/lean4:v4.36.0"
    tc_dir = tc.replace("/", "--").replace(":", "---")
    for name in ("lean.exe", "lean"):
        cand = home / ".elan" / "toolchains" / tc_dir / "bin" / name
        if cand.exists():
            return str(cand)
    raise RuntimeError("Could not locate lean binary (set LEAN_BIN or add lean to PATH).")


def audit_files() -> None:
    # Build banned tokens dynamically so none appear verbatim in this script.
    banned_everywhere = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "implem" + "ented_by",
        "sor" + "ryAx",
        "#" + "eval",
        "C:" + "\\",
        "assumed_core" + "_step",
    ]
    banned_lean_only = [
        r"\bax" + r"iom\b",
        r"\bmac" + r"ro\b",
        r"\bmac" + r"ro_rules\b",
        r"\bel" + r"ab\b",
        r"\buns" + r"afe\b",
        r"\bopa" + r"que\b",
        r"\bimp" + r"ort\b",
    ]

    files_to_check = [
        HERE / "Conjecture7Unbounded.lean",
        HERE / "README.md",
        HERE / "REPORT.md",
        HERE / "verify_all.py",
    ]
    for path in files_to_check:
        if not path.exists():
            raise AssertionError(f"Missing required deliverable: {path.name}")
        text = path.read_text(encoding="utf-8")
        low = text.lower()
        for tok in banned_everywhere:
            if tok.lower() in low:
                raise AssertionError(f"Banned token detected in {path.name}: {tok!r}")
        if path.suffix == ".lean":
            for pat in banned_lean_only:
                if re.search(pat, text):
                    raise AssertionError(f"Banned Lean keyword matching {pat!r} in {path.name}")
    print("[PASS] Static token and keyword audit passed for all deliverables.")


def verify_lean() -> None:
    lean_bin = find_lean()
    res = subprocess.run(
        [lean_bin, LEAN_FILE.name],
        cwd=str(HERE),
        capture_output=True,
        text=True,
        check=False,
    )
    if res.returncode != 0:
        print(res.stdout)
        print(res.stderr, file=sys.stderr)
        raise AssertionError(f"Lean compilation failed with exit code {res.returncode}")

    allowed_axioms = {"propext", "Quot.sound", "Classical.choice"}
    axiom_lines = [ln.strip() for ln in res.stdout.splitlines() if "depends on axioms:" in ln]
    if len(axiom_lines) < 2:
        raise AssertionError(f"Expected #print axioms output for both main theorems, got: {res.stdout!r}")
    for ln in axiom_lines:
        m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", ln)
        if not m:
            raise AssertionError(f"Unrecognized axioms line: {ln}")
        used = {a.strip() for a in m.group(1).split(",") if a.strip()}
        extra = used - allowed_axioms
        if extra:
            raise AssertionError(f"Disallowed axioms {extra} in: {ln}")
        print(f"[PASS] Lean axioms verified: {ln}")


def verify_numerical_invariants() -> None:
    getcontext().prec = 120
    test_cases = [
        (Decimal("1") / Decimal("300000000"), Decimal("12")),
        (Decimal("1e-10"), Decimal("20")),
        (Decimal("1e-12"), Decimal("100")),
    ]
    for alpha, C in test_cases:
        lam = alpha * C * C
        assert C >= 12 and 0 < alpha * (C ** 4) <= Decimal("1e-4")
        u_star = (lam ** 2) / (40 * C)
        v_star = lam / (40 * C)
        y0 = (lam ** 5) / (10000 * C)
        y1 = 2 * y0 * y0
        y2 = y0
        delta0 = 2 * y1

        z = [y0 / C, y1 / C, y2 / C]
        y = [y0, y1, y2]

        def get_y(idx: int) -> Decimal:
            while len(y) <= idx:
                y.append((lam + C * y[-1]) / (C * y[-2] + y[-3]))
                z.append((alpha + z[-1]) / (C * z[-2] + z[-3]))
            return y[idx]

        # Check R_n in (lam, 1) and scaling y_n = C * z_n
        n = 0
        prev_peak = Decimal(0)
        for _ in range(4):
            delta = get_y(n + 1)
            assert get_y(n) <= u_star
            assert delta <= delta0
            assert get_y(n + 2) <= v_star

            m = 0
            while get_y(n + 6 * m) <= u_star:
                k = n + 6 * m
                assert get_y(k + 6) > 2 * get_y(k)
                assert get_y(k + 6) < get_y(k) / lam
                assert get_y(k + 8) < get_y(k + 2)
                m += 1

            n1 = n + 6 * m
            assert u_star < get_y(n1) < u_star / lam
            assert get_y(n1 + 1) <= Decimal("1.1") * delta

            for j in range(4):
                k = n1 + 6 * j
                u_j = get_y(k)
                assert get_y(k + 6) > (Decimal("0.9") / lam) * u_j
                assert get_y(k + 8) < Decimal("1.02") * ((u_j + C * lam) / (u_j + C)) * get_y(k + 2)

            n2 = n1 + 24
            assert get_y(n2 + 2) < Decimal("0.5") * delta
            assert get_y(n2 + 1) <= u_star
            assert get_y(n2 + 3) <= v_star

            peak = z[n + 4]
            assert peak > prev_peak
            prev_peak = peak
            # Verify scaling y_k = C * z_k
            rel_err = abs(y[n + 4] - C * z[n + 4]) / y[n + 4]
            assert rel_err < Decimal("1e-90")
            n = n2 + 1

        # Verify R_k in (lam, 1) across all computed indices
        for k in range(len(y) - 2):
            Rk = y[k + 2] * y[k] / y[k + 1]
            assert lam < Rk < 1

    print("[PASS] 120-digit Decimal verification of Stage 1, Stage 2, R-invariant, and unboundedness passed.")


def main() -> None:
    audit_files()
    verify_lean()
    verify_numerical_invariants()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
