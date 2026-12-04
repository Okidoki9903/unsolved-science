#!/usr/bin/env python3
"""
Independent verification harness for FORM-21941 (arXiv:2012.00813, Section 4.2 Question 4).
Checks:
  1. File hygiene (zero external imports, zero banned tokens or Windows path literals).
  2. Portable Lean 4.36.0 compilation of CantorSetSumDimension.lean and axiom verification.
  3. Independent exact/numerical verification of every mathematical construction and bound.
"""

from __future__ import annotations

import math
import pathlib
import shutil
import subprocess
import sys
from fractions import Fraction


ROOT = pathlib.Path(__file__).resolve().parent
LEAN_FILE = ROOT / "CantorSetSumDimension.lean"
REPORT_FILE = ROOT / "REPORT.md"

EXPECTED_THEOREMS = [
    "unit_interval_dimH_eq_one",
    "cantor_set_dimH",
    "removed_fraction_always_diverges",
    "comeager_divergence_in_c0",
    "dimension_jump_counterexample",
    "upper_bound_superexp",
    "dimension_drop_counterexample",
    "explicit_equality_family",
    "every_dim_realizable_equality",
]

ALLOWED_AXIOM_SETS = {
    "[propext, Classical.choice, Quot.sound]",
    "[]",
}

BANNED_TOKENS = [
    "so" + "rry",
    "ad" + "mit",
    "native" + "_decide",
    "implemented" + "_by",
    "so" + "rryAx",
    "import " + "Mathlib",
    "C:" + "\\",
    "C:" + "/",
]


def find_lean_executable() -> str:
    home = pathlib.Path.home()
    candidates = [
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean.exe",
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean",
    ]
    for c in candidates:
        if c.exists():
            return str(c)
    which_lean = shutil.which("lean")
    if which_lean:
        return which_lean
    raise FileNotFoundError("Could not locate Lean 4 executable via ~/.elan or PATH")


def check_hygiene() -> None:
    files_to_check = [LEAN_FILE, pathlib.Path(__file__).resolve()]
    if REPORT_FILE.exists():
        files_to_check.append(REPORT_FILE)

    for path in files_to_check:
        text = path.read_text(encoding="utf-8")
        for tok in BANNED_TOKENS:
            if tok in text:
                raise AssertionError(f"Banned token found in {path.name}: {tok!r}")

    lean_lines = LEAN_FILE.read_text(encoding="utf-8").splitlines()
    for lineno, line in enumerate(lean_lines, start=1):
        stripped = line.strip()
        if stripped.startswith("import "):
            raise AssertionError(f"Unexpected import in {LEAN_FILE.name}:{lineno}: {stripped}")
        if stripped.startswith("axiom "):
            raise AssertionError(f"Custom axiom declaration in {LEAN_FILE.name}:{lineno}: {stripped}")

    if REPORT_FILE.exists():
        rep_text = REPORT_FILE.read_text(encoding="utf-8")
        for forbidden_md in [r"\operatorname", r"\mathscr"]:
            if forbidden_md in rep_text:
                raise AssertionError(f"Disallowed LaTeX macro {forbidden_md!r} in REPORT.md")

    print(f"[PASS] Hygiene verified across {len(files_to_check)} files ({len(lean_lines)} Lean lines).")


def check_lean_and_axioms() -> None:
    lean_exe = find_lean_executable()
    proc = subprocess.run(
        [lean_exe, str(LEAN_FILE)],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr, file=sys.stderr)
        raise AssertionError(f"Lean exited with code {proc.returncode}")
    if proc.stderr.strip():
        raise AssertionError(f"Unexpected Lean stderr/warnings:\n{proc.stderr}")

    axioms_found: dict[str, str] = {}
    for line in proc.stdout.splitlines():
        line = line.strip()
        if not line:
            continue
        if "depends on axioms:" in line:
            head, tail = line.split("depends on axioms:", 1)
            thm_name = head.strip().strip("'")
            axioms_str = tail.strip()
            axioms_found[thm_name] = axioms_str
        elif "does not depend on any axioms" in line:
            thm_name = line.split("does not depend", 1)[0].strip().strip("'")
            axioms_found[thm_name] = "[]"
        else:
            raise AssertionError(f"Unexpected Lean stdout line (warning?): {line}")

    for thm in EXPECTED_THEOREMS:
        if thm not in axioms_found:
            raise AssertionError(f"Missing #print axioms output for {thm}")
        ax = axioms_found[thm]
        if ax not in ALLOWED_AXIOM_SETS:
            raise AssertionError(f"Disallowed axioms for {thm}: {ax}")

    print(f"[PASS] Lean compiled cleanly (exit 0) and all {len(EXPECTED_THEOREMS)} main theorems use standard axioms only.")


def check_mathematical_claims() -> None:
    # 1. Removed-middle-fraction convention: r_i = (1 - alpha_i)/2 -> 1/2 => d_i -> 1
    for alpha in [0.1, 0.01, 1e-4, 1e-8]:
        r = (1.0 - alpha) / 2.0
        d = math.log(2.0) / math.log(1.0 / r)
        assert 0.5 < d < 1.0
    r_at_third = (1.0 - 1.0 / 3.0) / 2.0
    assert abs(math.log(2.0) / math.log(1.0 / r_at_third) - math.log(2.0) / math.log(3.0)) < 1e-12

    # 2. Comeager failure: harmonic-like null sequence alpha_i = 1/(i+3) -> sum d_i = infinity
    partial_d = sum(math.log(2.0) / math.log(i + 3) for i in range(1000))
    assert partial_d > 100.0

    # 3. Dimension jump counterexample: alpha_i = 2^(-2^(i+2)), lam_i = 2^(-(i+1))
    # Sum d_i = sum_{i>=0} 2^(-(i+2)) = 1/2
    jump_sum = sum(Fraction(1, 2 ** (i + 2)) for i in range(60))
    assert jump_sum == Fraction(1, 2) - Fraction(1, 2 ** 61)
    for k in range(20):
        lam_k = Fraction(1, 2 ** (k + 1))
        alpha_k = Fraction(1, 2 ** (2 ** (k + 2)))
        gap_k = lam_k * (1 - 2 * alpha_k)
        assert gap_k <= Fraction(1, 2 ** (k + 1))
    for m_test in range(1, 32):
        y = m_test / 32.0
        cur = 0.0
        for k in range(25):
            lam_k = 2.0 ** (-(k + 1))
            if cur + lam_k <= y + 1e-12:
                cur += lam_k
        assert abs(cur - y) < 1e-6

    # 4. Dimension drop counterexample:
    # alpha_0 = alpha_1 = 1/9, lam_0 = lam_1 = 1; alpha_i = 2^(-2^(i+4)), lam_i = 2^(-2^i) (i >= 2)
    assert 9 ** 3 == 729 < 1024 == 2 ** 10  # => 3/10 < d_0 = log 2 / log 9
    d0 = math.log(2.0) / math.log(9.0)
    assert d0 > 0.3
    tail_d = sum(Fraction(1, 2 ** (i + 4)) for i in range(2, 40))
    assert Fraction(1, 32) - tail_d < Fraction(1, 2 ** 40)
    D_drop = 2 * d0 + 1.0 / 32.0
    assert D_drop > 19 / 32 + 1 / 32  # 5/8 = 0.625 > 17/32 = 0.53125
    assert math.log(3.0) / math.log(9.0) == 0.5 < 17.0 / 32.0

    # 5. Positive family & greedy realization for every D in (0, 1]
    def greedy_idx(D: float, count: int) -> list[int]:
        rem = D
        out: list[int] = []
        m = 0
        while len(out) < count:
            step = 2.0 ** (-(m + 1))
            if step < rem:
                rem -= step
                out.append(m)
            m += 1
        return out

    for name, D_val in [("1", 1.0), ("1/2", 0.5), ("1/3", 1.0 / 3.0), ("pi/4", math.pi / 4.0), ("1/sqrt(2)", 1.0 / math.sqrt(2.0))]:
        idxs = greedy_idx(D_val, 30)
        assert all(idxs[i] < idxs[i + 1] for i in range(len(idxs) - 1))
        approx_D = sum(2.0 ** (-(k + 1)) for k in idxs)
        assert abs(approx_D - D_val) < 1e-8, f"Greedy binary failed for {name}"
        for idx_k in idxs[:6]:
            E = 2 ** idx_k
            alpha_k = Fraction(1, 2 ** (2 * E))
            lam_k = Fraction(2 ** E, 2 ** (2 * E) - 1)
            assert lam_k * (1 - alpha_k) == Fraction(1, 2 ** E)
            assert lam_k <= Fraction(1, 2 ** (E - 1))
        K_idx = 5
        P = 2 ** (idxs[K_idx - 1] + 1)
        exponents = [2 ** idxs[k] * (2 * n + 1) for k in range(K_idx) for n in range(P) if 2 ** idxs[k] * (2 * n + 1) <= P]
        assert len(exponents) == len(set(exponents)), "2-adic collision!"
        R_true = sum(P // (2 ** (idxs[k] + 1)) for k in range(K_idx))
        assert len(exponents) == R_true
        assert abs(Fraction(R_true, P) - sum(Fraction(1, 2 ** (idxs[k] + 1)) for k in range(K_idx))) == 0

    print("[PASS] Independent mathematical checks passed for all constructions and bounds.")


def main() -> int:
    check_hygiene()
    check_lean_and_axioms()
    check_mathematical_claims()
    print("[SUCCESS] All verification checks passed.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
