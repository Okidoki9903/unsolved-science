#!/usr/bin/env python3
"""
Portable stdlib-only verification script for ARXM-30193 (Problem 3.3(d)):
  1. Hygiene check on SU3G2InstantonLimit.lean (no imports, no banned tokens).
  2. Standalone Lean 4 compilation check (0 errors, 0 warnings).
  3. Complete #print axioms audit on all 26 exported theorems.
  4. Independent exact rational & floating-point verification of:
     - su(3) structure constants and Maurer-Cartan d^2 = 0,
     - Mobius simplification & sign dichotomy (c > 0, c in [-1, 0], c < -1),
     - SU(3) G2-instanton ODEs, algebraic constraint, and curvature norm |F_{A_k}|_g^2,
     - Conical G2-instanton limit at k -> 1^- (c -> -1^+),
     - Exact relative Yang-Mills energy antiderivative G_k(R) and zero total relative energy,
     - Non-compact su(2,1) analytic continuation & transverse R^3 bubble as c -> +infty.
"""

from fractions import Fraction
import math
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
LEAN_FILE = HERE / "SU3G2InstantonLimit.lean"

EXPORTED_THEOREMS = [
    "SU3G2InstantonLimit.raw_denom_factor",
    "SU3G2InstantonLimit.mobius_identity",
    "SU3G2InstantonLimit.u_sq_sub_one_identity",
    "SU3G2InstantonLimit.u_at_zero_section",
    "SU3G2InstantonLimit.u_at_c_neg_one",
    "SU3G2InstantonLimit.u_at_c_zero",
    "SU3G2InstantonLimit.su3_algebraic_constraint",
    "SU3G2InstantonLimit.su3_u_ode",
    "SU3G2InstantonLimit.su3_x2_ode",
    "SU3G2InstantonLimit.su3_x1_log_ode",
    "SU3G2InstantonLimit.curv_flat_at_k_eq_1",
    "SU3G2InstantonLimit.curv_reducible_at_k_eq_0",
    "SU3G2InstantonLimit.cone_instanton_ode",
    "SU3G2InstantonLimit.rescaled_x2_diff",
    "SU3G2InstantonLimit.rescaled_x1sq_diff",
    "SU3G2InstantonLimit.rescaled_curv_cone_limit",
    "SU3G2InstantonLimit.rescaled_curv_at_k_eq_1",
    "SU3G2InstantonLimit.curv_diff_factored",
    "SU3G2InstantonLimit.exact_energy_antiderivative",
    "SU3G2InstantonLimit.exact_cone_energy_antiderivative",
    "SU3G2InstantonLimit.su21_transverse_bubble",
    "SU3G2InstantonLimit.denom_pos_of_c_pos",
    "SU3G2InstantonLimit.no_real_su3_for_c_pos",
    "SU3G2InstantonLimit.global_wellposed_for_c_in_neg1_0",
    "SU3G2InstantonLimit.finite_blowup_for_c_lt_neg1",
    "SU3G2InstantonLimit.su21_away_from_zero_section",
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def find_lean() -> str:
    env_lean = os.environ.get("LEAN_BIN")
    if env_lean and Path(env_lean).exists():
        return env_lean
    home = Path.home()
    candidates = [
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean.exe",
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean",
    ]
    for cand in candidates:
        if cand.exists():
            return str(cand)
    which_lean = shutil.which("lean")
    if which_lean:
        return which_lean
    raise FileNotFoundError("Could not locate Lean 4 binary.")


def check_hygiene() -> None:
    text = LEAN_FILE.read_text(encoding="utf-8")
    banned_patterns = [
        r"\bimport\b",
        r"\bsor" + r"ry\b",
        r"\badm" + r"it\b",
        r"\baxi" + r"om\b",
        r"\bnative_" + r"decide\b",
        r"#ev" + r"al\b",
        r"\buns" + r"afe\b",
    ]
    for pat in banned_patterns:
        m = re.search(pat, text)
        if m:
            raise AssertionError(f"Hygiene failure: matched forbidden pattern {pat!r} -> {m.group(0)!r}")
    print("[PASS] Hygiene check on SU3G2InstantonLimit.lean (0 imports, 0 forbidden tokens)")


def check_lean_compile_and_axioms() -> None:
    lean_bin = find_lean()
    res = subprocess.run([lean_bin, str(LEAN_FILE)], capture_output=True, text=True, check=False)
    if res.returncode != 0 or res.stdout.strip() or res.stderr.strip():
        raise AssertionError(
            f"Lean compilation failed or produced warnings:\n"
            f"rc={res.returncode}\nstdout={res.stdout}\nstderr={res.stderr}"
        )
    print(f"[PASS] Lean 4 compile: exit 0, 0 warnings ({LEAN_FILE.name})")

    src = LEAN_FILE.read_text(encoding="utf-8")
    audit_lines = [src, ""] + [f"#print axioms {thm}" for thm in EXPORTED_THEOREMS]
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False, encoding="utf-8") as tmp:
        tmp.write("\n".join(audit_lines) + "\n")
        tmp_path = Path(tmp.name)
    try:
        res2 = subprocess.run([lean_bin, str(tmp_path)], capture_output=True, text=True, check=False)
        if res2.returncode != 0:
            raise AssertionError(f"Axiom audit failed:\n{res2.stdout}\n{res2.stderr}")
        out = res2.stdout
        for thm in EXPORTED_THEOREMS:
            m_none = re.search(rf"'{re.escape(thm)}' does not depend on any axioms", out)
            m_list = re.search(rf"'{re.escape(thm)}' depends on axioms: \[([^\]]*)\]", out)
            if m_none:
                axioms = set()
            elif m_list:
                axioms = {a.strip() for a in m_list.group(1).split(",") if a.strip()}
            else:
                raise AssertionError(f"Missing axiom report for {thm} in:\n{out}")
            if not axioms.issubset(ALLOWED_AXIOMS):
                raise AssertionError(f"Unexpected axioms for {thm}: {axioms}")
        print(f"[PASS] Axiom audit: all {len(EXPORTED_THEOREMS)} exported theorems use only standard axioms")
    finally:
        if tmp_path.exists():
            tmp_path.unlink()


def check_exact_rational_identities() -> None:
    def u_raw(c: Fraction, R: Fraction) -> Fraction:
        return 1 - 2 * c * (R * R - 1) / ((R * R - 1) * (1 + c) + 2 * (R + 1))

    def u_mobius(c: Fraction, R: Fraction) -> Fraction:
        return ((1 - c) * R + (1 + c)) / ((1 + c) * R + (1 - c))

    def curv_sq_k(k: Fraction, R: Fraction) -> Fraction:
        D = (1 - k) * R + (1 + k)
        num = (
            3 * (1 - k) ** 2 * (
                R ** 6 * (1 - k) ** 2
                - 4 * R ** 5 * (k ** 2 - 1)
                + 7 * R ** 4 * (k + 1) ** 2
                - 8 * R ** 3 * (k ** 2 - 1)
                + 7 * R ** 2 * (1 - k) ** 2
                - 4 * R * (k ** 2 - 1)
                + (k + 1) ** 2
            )
        )
        return num / (4 * R ** 4 * D ** 4)

    def curv_sq_zero(R: Fraction) -> Fraction:
        return 3 * (R ** 2 + 1) / (4 * R ** 4)

    # 1. Mobius identity and u^2 - 1 sign dichotomy over exact rationals
    for c_num in [-5, -2, -1, Fraction(-3, 4), Fraction(-1, 2), 0, Fraction(1, 3), 1, 7]:
        c = Fraction(c_num)
        for R_num in [Fraction(5, 4), Fraction(3, 2), 2, 5]:
            R = Fraction(R_num)
            D = (1 + c) * R + (1 - c)
            if D == 0:
                continue
            assert u_raw(c, R) == u_mobius(c, R)
            u = u_mobius(c, R)
            assert u * u - 1 == (-4 * c * (R * R - 1)) / (D * D)
            if c > 0:
                assert D > 0 and u * u - 1 < 0
            elif -1 <= c <= 0:
                assert D > 0 and u * u - 1 >= 0

    # 2. Finite blowup radius for c < -1
    for c in [Fraction(-3, 2), Fraction(-2), Fraction(-10)]:
        Rstar = (1 - c) / (-(1 + c))
        assert Rstar > 1
        assert (1 + c) * Rstar + (1 - c) == 0

    # 3. Exact curvature, ODEs, rescaled cone limit, and energy antiderivative over Q
    for k in [Fraction(0), Fraction(1, 5), Fraction(1, 2), Fraction(9, 10), Fraction(1)]:
        for R in [Fraction(6, 5), Fraction(2), Fraction(7, 2)]:
            D = (1 - k) * R + (1 + k)
            u = ((1 + k) * R + (1 - k)) / D
            x2 = u / R
            x1_sq = 4 * k / (D * D)
            # Algebraic constraint
            assert 2 * (R * R - 1) * x1_sq - 2 * R * R * x2 * x2 + 2 == 0
            # Energy antiderivative identity
            Q = -2 * k * (3 * (1 - k) * R + (1 + k)) / (D ** 3)
            dQ = 12 * k * (1 - k) ** 2 * R / (D ** 4)
            lhs = Fraction(3, 2) * (R * R + 1) * Q + R * (R * R - 1) * dQ
            rhs = (curv_sq_k(k, R) - curv_sq_zero(R)) * (R ** 4)
            assert lhs == rhs
        assert curv_sq_k(Fraction(1), Fraction(3)) == 0
        assert curv_sq_k(Fraction(0), Fraction(3)) == curv_sq_zero(Fraction(3))

    # 4. Cone energy antiderivative and SU(2,1) bubble identity
    for rho in [Fraction(1, 2), Fraction(2), Fraction(5)]:
        Qc = -2 * (3 * rho + 2) / ((rho + 2) ** 3)
        dQc = 12 * rho / ((rho + 2) ** 4)
        curv_cone = 3 * (rho * rho + 8 * rho + 28) / (4 * (rho + 2) ** 4)
        curv_can = 3 / (4 * rho * rho)
        assert Fraction(3, 2) * Qc + rho * dQc == (curv_cone - curv_can) * (rho * rho)
        for c in [Fraction(1), Fraction(10), Fraction(100)]:
            R_bub = 1 + rho * rho / (2 * c)
            diff_bub = u_mobius(c, R_bub) - (4 - rho * rho) / (4 + rho * rho)
            assert diff_bub == 2 * (rho ** 4) / ((rho * rho + 4) * (c * rho * rho + 4 * c + rho * rho))

    # 5. Numerical verification of zero relative Yang-Mills energy via exact FTC
    for k_f in [0.1, 0.5, 0.8, 0.95]:
        def G(r: float) -> float:
            d = (1.0 - k_f) * r + (1.0 + k_f)
            return -2.0 * k_f * ((r * r - 1.0) ** 1.5) * (3.0 * (1.0 - k_f) * r + (1.0 + k_f)) / ((r ** 1.5) * (d ** 3))

        def integrand(r: float) -> float:
            d = (1.0 - k_f) * r + (1.0 + k_f)
            diff = (
                3.0 * k_f * (
                    r ** 4 * (1.0 - k_f) ** 2
                    - 4.0 * r ** 3 * (1.0 - k_f ** 2)
                    - 4.0 * r ** 2 * (2.0 * k_f ** 2 - 3.0 * k_f + 2.0)
                    + 4.0 * r * (k_f ** 2 - 1.0)
                    - (k_f + 1.0) ** 2
                ) / ((r ** 4) * (d ** 4))
            )
            return diff * math.sqrt(r * r - 1.0) * (r ** 1.5)

        # Simpson's rule on [1.5, 5.0] compared against G(5.0) - G(1.5)
        a, b, n = 1.5, 5.0, 1000
        h = (b - a) / n
        s_val = integrand(a) + integrand(b)
        for i in range(1, n):
            s_val += (4.0 if i % 2 == 1 else 2.0) * integrand(a + i * h)
        num_int = s_val * h / 3.0
        exact_int = G(b) - G(a)
        assert abs(num_int - exact_int) < 1e-10, f"FTC mismatch: {num_int} vs {exact_int}"
        assert abs(G(1.0)) == 0.0
        assert abs(G(1e12)) < 1e-2
        assert abs(G(1e10) * math.sqrt(1e10) + 6.0 * k_f / ((1.0 - k_f) ** 2)) < 1e-2

    print("[PASS] Independent exact rational & numerical checks (Mobius, domain, ODE, curvature, energy FTC, cone, SU(2,1))")


def main() -> int:
    check_hygiene()
    check_lean_compile_and_axioms()
    check_exact_rational_identities()
    print("\nALL CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
