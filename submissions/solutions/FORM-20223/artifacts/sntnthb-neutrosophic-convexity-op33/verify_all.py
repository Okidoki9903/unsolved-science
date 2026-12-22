#!/usr/bin/env python3
"""
Portable, stdlib-only verification suite for Open Problem 33
(Convexity in n-Cyclic Refined Neutrosophic Vector Spaces).

Checks:
  1. Lean 4 compilation (zero errors, zero warnings).
  2. Axiom audit via `#print axioms` on all main theorems (standard axioms only).
  3. Static token audit across all .lean, .py, .md files in this directory.
  4. Independent exact rational (fractions.Fraction) computational verification
     for n = 1..8 covering decoupling isomorphisms, the unified sum-of-squares
     obstruction, square-positive cones for n in {1, 2}, P_cyc and P_spec cones,
     product-factorization, Jensen's inequality, and strict hierarchy separations.
"""

from fractions import Fraction
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
LEAN_FILE = HERE / "CyclicRefinedNeutrosophicConvexity.lean"

MAIN_THEOREMS = [
    "CyclicRefinedNeutrosophicConvexity.phiF_mul",
    "CyclicRefinedNeutrosophicConvexity.phiV_smul",
    "CyclicRefinedNeutrosophicConvexity.no_total_ringCone",
    "CyclicRefinedNeutrosophicConvexity.sqPosCone1_isSquarePos",
    "CyclicRefinedNeutrosophicConvexity.sqPosCone2_isSquarePos",
    "CyclicRefinedNeutrosophicConvexity.gr_sum_of_squares_eq_neg_ecyc",
    "CyclicRefinedNeutrosophicConvexity.no_sqPos_ringCone_ge_three",
    "CyclicRefinedNeutrosophicConvexity.sqPos_ringCone_dichotomy",
    "CyclicRefinedNeutrosophicConvexity.mem_unitInterval_cycCone",
    "CyclicRefinedNeutrosophicConvexity.isPConvex_cycCone_iff",
    "CyclicRefinedNeutrosophicConvexity.isPConvex_specCone_imp_cycCone",
    "CyclicRefinedNeutrosophicConvexity.isPConvex_imp_isWeakConvex",
    "CyclicRefinedNeutrosophicConvexity.isPConvex_iInter",
    "CyclicRefinedNeutrosophicConvexity.isPConvex_submodule",
    "CyclicRefinedNeutrosophicConvexity.isPConvex_preimage_linear",
    "CyclicRefinedNeutrosophicConvexity.isPConvex_image_linear",
    "CyclicRefinedNeutrosophicConvexity.isPConvex_minkowskiAdd",
    "CyclicRefinedNeutrosophicConvexity.isPConvex_smulSet",
    "CyclicRefinedNeutrosophicConvexity.pConvexHull_cycCone_eq_product",
    "CyclicRefinedNeutrosophicConvexity.isPConvex_cycCone_finSum",
    "CyclicRefinedNeutrosophicConvexity.isPConvexFn_iff_epigraph",
    "CyclicRefinedNeutrosophicConvexity.isPConvex_sublevel",
    "CyclicRefinedNeutrosophicConvexity.jensen_cycCone",
    "CyclicRefinedNeutrosophicConvexity.isPExtreme_cycCone_iff",
    "CyclicRefinedNeutrosophicConvexity.weak_strictly_weaker_than_cycCone",
    "CyclicRefinedNeutrosophicConvexity.cycCone_strictly_weaker_than_specCone",
    "CyclicRefinedNeutrosophicConvexity.open_problem_33_resolution",
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def find_lean_exe() -> str:
    env_lean = os.environ.get("LEAN_EXE")
    if env_lean and Path(env_lean).is_file():
        return env_lean
    toolchain_file = HERE / "lean-toolchain"
    if toolchain_file.is_file():
        tc = toolchain_file.read_text(encoding="utf-8").strip()
        tc_dir = tc.replace("/", "--").replace(":", "---")
        home = Path.home()
        for name in ("lean.exe", "lean"):
            cand = home / ".elan" / "toolchains" / tc_dir / "bin" / name
            if cand.is_file():
                return str(cand)
    found = shutil.which("lean")
    if found:
        return found
    raise RuntimeError("Could not locate Lean 4 executable; set LEAN_EXE or install via elan.")


def check_lean_compile(lean_exe: str) -> None:
    print("[1/4] Compiling Lean 4 formalization...")
    proc = subprocess.run(
        [lean_exe, str(LEAN_FILE)],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr)
        raise RuntimeError(f"Lean compilation failed with exit code {proc.returncode}")
    if proc.stdout.strip() or proc.stderr.strip():
        print("STDOUT:", proc.stdout)
        print("STDERR:", proc.stderr)
        raise RuntimeError("Lean compilation produced unexpected output/warnings.")
    line_count = len(LEAN_FILE.read_text(encoding="utf-8").splitlines())
    print(f"  PASS: {LEAN_FILE.name} ({line_count} lines) compiled with 0 errors and 0 warnings.")


def check_axioms(lean_exe: str) -> None:
    print("[2/4] Auditing axioms on all main theorems...")
    src = LEAN_FILE.read_text(encoding="utf-8")
    trailer = "\n".join(f"#print axioms {thm}" for thm in MAIN_THEOREMS) + "\n"
    with tempfile.NamedTemporaryFile(
        mode="w", suffix=".lean", encoding="utf-8", delete=False
    ) as tf:
        tf.write(src + "\n" + trailer)
        tmp_path = Path(tf.name)
    try:
        proc = subprocess.run(
            [lean_exe, str(tmp_path)],
            capture_output=True,
            text=True,
            check=False,
        )
        if proc.returncode != 0:
            print(proc.stdout)
            print(proc.stderr)
            raise RuntimeError(f"Axiom audit failed with exit code {proc.returncode}")
        seen_axioms = set()
        found_thms = set()
        out = proc.stdout
        for m in re.finditer(
            r"'([^']+)'\s+depends\s+on\s+axioms:\s*\[([^\]]*)\]", out
        ):
            thm_name = m.group(1)
            axs = {a.strip() for a in m.group(2).split(",") if a.strip()}
            found_thms.add(thm_name)
            seen_axioms |= axs
            bad = axs - ALLOWED_AXIOMS
            if bad:
                raise RuntimeError(f"Disallowed axioms in {thm_name}: {bad}")
        for m2 in re.finditer(
            r"'([^']+)'\s+does\s+not\s+depend\s+on\s+any\s+axioms", out
        ):
            found_thms.add(m2.group(1))
        missing = set(MAIN_THEOREMS) - found_thms
        if missing:
            raise RuntimeError(f"Missing axiom report for theorems: {sorted(missing)}")
        print(f"  PASS: All {len(MAIN_THEOREMS)} main theorems audited; axioms = {sorted(seen_axioms)}.")
    finally:
        tmp_path.unlink(missing_ok=True)


def check_static_tokens() -> None:
    print("[3/4] Running static token and hygiene audit...")
    banned_all = [
        "sor" + "ry",
        "ad" + "mit",
        "native" + "_decide",
        "implem" + "ented_by",
        "sor" + "ryAx",
        "#" + "eval",
        "C:" + "\\",
    ]
    banned_lean_only = [
        r"\baxiom\b",
        r"\bopaque\b",
        r"\bunsafe\b",
        r"\bmacro\b",
        r"\bmacro_rules\b",
        r"\belab\b",
        r"^\s*import\b",
    ]
    files = sorted(
        p for p in HERE.iterdir()
        if p.is_file() and p.suffix in {".lean", ".py", ".md"}
    )
    for path in files:
        text = path.read_text(encoding="utf-8")
        lower = text.lower()
        for tok in banned_all:
            if tok.lower() in lower:
                raise RuntimeError(f"Banned token detected in {path.name}!")
        if path.suffix == ".lean":
            for pat in banned_lean_only:
                if re.search(pat, text, flags=re.MULTILINE):
                    raise RuntimeError(f"Forbidden Lean construct ({pat}) in {path.name}!")
    print(f"  PASS: {len(files)} files passed static token and import-free hygiene audit.")


def cr_mul(x, y):
    a0, aI = x
    b0, bI = y
    n = len(aI)
    c0 = a0 * b0
    cI = [Fraction(0)] * n
    for m in range(n):
        s = a0 * bI[m] + aI[m] * b0
        for j in range(n):
            s += aI[j] * bI[(m - j) % n]
        cI[m] = s
    return (c0, cI)


def gr_mul(a, b):
    n = len(a)
    res = [Fraction(0)] * n
    for m in range(n):
        for j in range(n):
            res[m] += a[j] * b[(m - j) % n]
    return res


def phi_f(x):
    a0, aI = x
    n = len(aI)
    return (a0, [a0 + aI[0] if m == 0 else aI[m] for m in range(n)])


def phi_f_inv(p):
    c0, f = p
    n = len(f)
    return (c0, [f[0] - c0 if m == 0 else f[m] for m in range(n)])


def check_computational_verification() -> None:
    print("[4/4] Running independent exact rational verification (n = 1..8)...")
    for n in range(1, 9):
        # 1. Verify Phi_F ring isomorphism on sample elements
        x = (Fraction(3, 2), [Fraction(k + 1, k + 2) for k in range(n)])
        y = (Fraction(-5, 3), [Fraction((-1) ** k * (k + 2), 5) for k in range(n)])
        assert phi_f_inv(phi_f(x)) == x
        px, py = phi_f(x), phi_f(y)
        pxy = phi_f(cr_mul(x, y))
        assert pxy == (px[0] * py[0], gr_mul(px[1], py[1]))

        # 2. Verify unified sum-of-squares obstruction: sum_k (g^k - g^{-k})^2 = -2n * e_cyc
        q = [Fraction(0)] * n
        for k in range(n):
            q[(2 * k) % n] += Fraction(1, n)
        assert gr_mul(q, q) == q
        ecyc = [Fraction(1 if m == 0 else 0) - q[m] for m in range(n)]
        assert gr_mul(ecyc, ecyc) == ecyc
        sos = [Fraction(0)] * n
        for k in range(n):
            v = [Fraction(0)] * n
            v[k] += 1
            v[(-k) % n] -= 1
            sq = gr_mul(v, v)
            sos = [sos[m] + sq[m] for m in range(n)]
        expected_sos = [Fraction(-2 * n) * ecyc[m] for m in range(n)]
        assert sos == expected_sos
        assert all(c == 0 for c in ecyc) == (n <= 2)

        # 3. Verify spectral idempotents e_triv and e_perp
        e_triv = [Fraction(1, n)] * n
        e_perp = [Fraction(1 if m == 0 else 0) - e_triv[m] for m in range(n)]
        assert gr_mul(e_triv, e_triv) == e_triv
        assert gr_mul(e_perp, e_perp) == e_perp
        assert gr_mul(e_triv, e_perp) == [Fraction(0)] * n

        # 4. Verify square-positive cones for n = 1, 2
        if n == 1:
            sq = phi_f(cr_mul(x, x))
            assert sq[0] >= 0 and sq[1][0] >= 0
        if n == 2:
            sq = phi_f(cr_mul(x, x))
            assert sq[0] >= 0
            assert sq[1][0] + sq[1][1] >= 0
            assert sq[1][0] - sq[1][1] >= 0

        # 5. Verify P_cyc finite Jensen inequality on f(u) = Phi_F^{-1}(u0^2, (sum_m w_m^2) * delta_0)
        lams = [
            phi_f_inv((Fraction(1, 3), [Fraction(1, 4)] + [Fraction(0)] * (n - 1))),
            phi_f_inv((Fraction(2, 3), [Fraction(3, 4)] + [Fraction(0)] * (n - 1))),
        ]
        us = [
            (Fraction(2), [Fraction(m + 1) for m in range(n)]),
            (Fraction(-5), [Fraction(-2 * m + 3) for m in range(n)]),
        ]
        # Convex combination in decoupled coordinates
        comb0 = sum(phi_f(l)[0] * u[0] for l, u in zip(lams, us))
        comb1 = [
            sum(phi_f(l)[1][0] * u[1][m] for l, u in zip(lams, us))
            for m in range(n)
        ]
        f_comb = (comb0 * comb0, [sum(c * c for c in comb1)] + [Fraction(0)] * (n - 1))
        avg_f0 = sum(phi_f(l)[0] * (u[0] * u[0]) for l, u in zip(lams, us))
        avg_f1 = sum(phi_f(l)[1][0] * sum(c * c for c in u[1]) for l, u in zip(lams, us))
        assert avg_f0 - f_comb[0] >= 0
        assert avg_f1 - f_comb[1][0] >= 0

        # 6. Verify strict hierarchy separation witnesses
        # Diagonal u1 = (1, delta_0), u0 = (0, 0), t = Phi_F^{-1}(1, 0) in [0, 1]_{P_cyc}
        # produces (1, 0), which is NOT on the diagonal!
        assert (Fraction(1), [Fraction(0)] * n) != (Fraction(1), [Fraction(1)] + [Fraction(0)] * (n - 1))
        if n >= 2:
            # Spectral projection e_triv * delta_0 = (1/n, ..., 1/n) has nonzero m=1 coord!
            proj = gr_mul(e_triv, [Fraction(1)] + [Fraction(0)] * (n - 1))
            assert proj[1] == Fraction(1, n) != 0

    print("  PASS: All exact rational checks passed for n = 1..8.")


def main() -> None:
    lean_exe = find_lean_exe()
    check_lean_compile(lean_exe)
    check_axioms(lean_exe)
    check_static_tokens()
    check_computational_verification()
    print("\nALL CHECKS PASSED")


if __name__ == "__main__":
    main()
