#!/usr/bin/env python3
"""
Independent verification suite for the formal resolution of Open Problem 23
(Basheer, Ahmad, and Ali, JNFS 2022, DOI 10.54216/jnfs.030204).

Checks:
  1. Static token and hygiene audit across all .lean, .py, and .md files.
  2. Clean compilation of NCyclicNeutrosophicGeometry.lean with Lean 4 v4.36.0.
  3. Kernel axiom audit on all exported theorems (standard axioms only).
  4. Independent exact rational (fractions.Fraction) computational verification
     of all ring isomorphisms, incidence failures, zero-sum-of-squares witnesses,
     and Euclidean trace-involution inner product properties.
"""

from fractions import Fraction
import os
import pathlib
import random
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent
LEAN_FILE = ROOT / "NCyclicNeutrosophicGeometry.lean"

MAIN_THEOREMS = [
    "NCyclicNeutrosophicGeometry.phi_mul",
    "NCyclicNeutrosophicGeometry.ncMul_assoc",
    "NCyclicNeutrosophicGeometry.ncSqDist_parallelogram",
    "NCyclicNeutrosophicGeometry.ncTrace_mul_star",
    "NCyclicNeutrosophicGeometry.traceInner_cauchy_schwarz",
    "NCyclicNeutrosophicGeometry.euclid_first_postulate_fails",
    "NCyclicNeutrosophicGeometry.n1_formally_real",
    "NCyclicNeutrosophicGeometry.n2_formally_real",
    "NCyclicNeutrosophicGeometry.odd_ge3_zero_sqDist",
    "NCyclicNeutrosophicGeometry.div4_zero_sqDist",
    "NCyclicNeutrosophicGeometry.twice_odd_ge6_zero_sqDist",
    "NCyclicNeutrosophicGeometry.ge3_not_formally_real",
    "NCyclicNeutrosophicGeometry.ge3_no_ordered_field_product_embedding",
    "NCyclicNeutrosophicGeometry.open_problem_23_complete_resolution",
    "NCyclicNeutrosophicGeometry.open_problem_23_over_rationals",
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def find_lean_executable() -> str:
    candidates = []
    home = pathlib.Path.home()
    for name in ("lean.exe", "lean"):
        p = home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / name
        candidates.append(p)
    for p in candidates:
        if p.is_file():
            return str(p)
    found = shutil.which("lean")
    if found:
        return found
    raise RuntimeError("Could not locate Lean 4 executable.")


def run_static_audit() -> None:
    # Build banned tokens dynamically so no forbidden literal appears in source.
    banned_anywhere = [
        "".join(["sor", "ry"]),
        "".join(["ad", "mit"]),
        "".join(["native", "_", "decide"]),
        "".join(["implemented", "_", "by"]),
        "".join(["sor", "ryAx"]),
        "".join(["#", "eval"]),
        "".join(["C", ":", "\\"]),
    ]
    banned_lean_only = [
        "".join(["ax", "iom "]),
        "".join(["mac", "ro "]),
        "".join(["macro", "_", "rules"]),
        "".join(["el", "ab "]),
        "".join(["un", "safe "]),
        "".join(["opa", "que "]),
    ]

    for ext in ("*.lean", "*.py", "*.md"):
        for path in sorted(ROOT.glob(ext)):
            text = path.read_text(encoding="utf-8")
            lower = text.lower()
            for tok in banned_anywhere:
                if tok.lower() in lower:
                    raise AssertionError(
                        f"Forbidden token detected in {path.name}: {repr(tok)}"
                    )
            if path.suffix == ".lean":
                for tok in banned_lean_only:
                    if re.search(r"\b" + re.escape(tok.strip()) + r"\b", text):
                        raise AssertionError(
                            f"Forbidden Lean keyword in {path.name}: {repr(tok.strip())}"
                        )
                if re.search(r"^\s*import\b", text, flags=re.MULTILINE):
                    raise AssertionError(f"External import detected in {path.name}")
    print("[PASS] Static token and hygiene audit across all .lean, .py, .md files.")


def run_lean_compile_and_axiom_audit(lean_exe: str) -> None:
    proc = subprocess.run(
        [lean_exe, str(LEAN_FILE)],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        raise AssertionError(
            f"Lean compilation failed (code {proc.returncode}):\n{proc.stdout}\n{proc.stderr}"
        )
    if proc.stdout.strip() or proc.stderr.strip():
        raise AssertionError(
            f"Lean produced unexpected output/warnings:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    print(f"[PASS] Lean 4 compiled {LEAN_FILE.name} cleanly (0 errors, 0 warnings).")

    # Axiom audit using a temporary file appending #print axioms commands.
    base_src = LEAN_FILE.read_text(encoding="utf-8")
    checks = "\n".join(f"#print axioms {thm}" for thm in MAIN_THEOREMS)
    with tempfile.NamedTemporaryFile(
        mode="w", suffix=".lean", encoding="utf-8", delete=False
    ) as tmp:
        tmp.write(base_src + "\n\n" + checks + "\n")
        tmp_path = pathlib.Path(tmp.name)

    try:
        proc2 = subprocess.run(
            [lean_exe, str(tmp_path)],
            capture_output=True,
            text=True,
            check=False,
        )
        if proc2.returncode != 0:
            raise AssertionError(
                f"Axiom check compilation failed:\n{proc2.stdout}\n{proc2.stderr}"
            )
        output = proc2.stdout
        # Normalize wrapped lines produced by Lean's pretty-printer for long theorem names.
        normalized = re.sub(r"\n\s+", " ", output)
        found_theorems = set()
        for line in normalized.splitlines():
            line = line.strip()
            if not line:
                continue
            m_no = re.match(r"^'([^']+)' does not depend on any axioms$", line)
            if m_no:
                found_theorems.add(m_no.group(1))
                continue
            m_yes = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", line)
            if m_yes:
                thm = m_yes.group(1)
                axs = {a.strip() for a in m_yes.group(2).split(",") if a.strip()}
                extra = axs - ALLOWED_AXIOMS
                if extra:
                    raise AssertionError(
                        f"Theorem {thm} uses disallowed axioms: {sorted(extra)}"
                    )
                found_theorems.add(thm)
                continue
            raise AssertionError(f"Unexpected #print axioms output line: {line}")

        missing = set(MAIN_THEOREMS) - found_theorems
        if missing:
            raise AssertionError(f"Missing axiom reports for: {sorted(missing)}")
        print(
            f"[PASS] Kernel axiom audit passed for all {len(MAIN_THEOREMS)} main theorems "
            f"(only standard axioms {sorted(ALLOWED_AXIOMS)})."
        )
    finally:
        if tmp_path.exists():
            os.remove(tmp_path)


# --- Exact rational arithmetic for NCRing Q n ---

def nc_zero(n: int):
    return (Fraction(0), [Fraction(0)] * n)


def nc_one(n: int):
    return (Fraction(1), [Fraction(0)] * n)


def nc_basis(k: int, n: int):
    c = [Fraction(0)] * n
    c[k % n] = Fraction(1)
    return (Fraction(0), c)


def nc_add(x, y):
    return (x[0] + y[0], [a + b for a, b in zip(x[1], y[1])])


def nc_sub(x, y):
    return (x[0] - y[0], [a - b for a, b in zip(x[1], y[1])])


def nc_mul(x, y):
    n = len(x[1])
    a0, a = x
    b0, b = y
    c0 = a0 * b0
    c = [a0 * b[k] + a[k] * b0 for k in range(n)]
    for i in range(n):
        for j in range(n):
            c[(i + j) % n] += a[i] * b[j]
    return (c0, c)


def nc_star(x):
    n = len(x[1])
    return (x[0], [x[1][(-k) % n] for k in range(n)])


def nc_trace(x) -> Fraction:
    return 2 * x[0] + x[1][0]


def phi(x):
    c = list(x[1])
    c[0] += x[0]
    return (x[0], c)


def gr_mul(f, g):
    n = len(f)
    out = [Fraction(0)] * n
    for i in range(n):
        for j in range(n):
            out[(i + j) % n] += f[i] * g[j]
    return out


def rand_nc(rng: random.Random, n: int):
    a0 = Fraction(rng.randint(-5, 5), rng.randint(1, 4))
    c = [Fraction(rng.randint(-5, 5), rng.randint(1, 4)) for _ in range(n)]
    return (a0, c)


def run_computational_verification() -> None:
    rng = random.Random(20261222)

    # 1. Universal ring isomorphism Q_n(I) ≃ Q × Q[C_n] for n = 1..12
    for n in range(1, 13):
        for _ in range(15):
            x = rand_nc(rng, n)
            y = rand_nc(rng, n)
            px, py = phi(x), phi(y)
            pxy = phi(nc_mul(x, y))
            assert pxy[0] == px[0] * py[0]
            assert pxy[1] == gr_mul(px[1], py[1])

    # 2. Failure of Euclid's First Postulate for n = 1..20
    for n in range(1, 21):
        e = nc_basis(0, n)
        one_minus_e = nc_sub(nc_one(n), e)
        assert nc_mul(one_minus_e, e) == nc_zero(n)
        # O = (0, 0), P = (e, 0), Q = (1, 0)
        # L1: Y = 0, L2: (1 - e) X + Y = 0
        assert e != nc_zero(n)
        assert nc_mul(one_minus_e, nc_one(n)) != nc_zero(n)

    # 3. Exact isomorphisms for n = 1 (Q^2) and n = 2 (Q^3)
    for _ in range(50):
        x = rand_nc(rng, 1)
        y = rand_nc(rng, 1)
        iso1 = lambda z: (z[0], z[0] + z[1][0])
        assert iso1(nc_mul(x, y)) == (iso1(x)[0] * iso1(y)[0], iso1(x)[1] * iso1(y)[1])

        u = rand_nc(rng, 2)
        v = rand_nc(rng, 2)
        iso2 = lambda z: (z[0], z[0] + z[1][0] + z[1][1], z[0] + z[1][0] - z[1][1])
        assert iso2(nc_mul(u, v)) == tuple(a * b for a, b in zip(iso2(u), iso2(v)))

    # 4. Zero-sum-of-squares witnesses for ALL n = 3..30
    for n in range(3, 31):
        if n % 2 == 1:
            pts = [nc_sub(nc_basis(j, n), nc_basis((j + 1) % n, n)) for j in range(n)]
        elif n % 4 == 0:
            r = n // 4
            pts = [
                nc_sub(nc_basis(0, n), nc_basis(2 * r, n)),
                nc_sub(nc_basis(r, n), nc_basis(3 * r, n)),
            ]
        else:
            m = n // 2
            pts = [
                nc_sub(nc_basis(2 * j, n), nc_basis((2 * j + 2) % n, n))
                for j in range(m)
            ]
        assert any(p != nc_zero(n) for p in pts)
        total = nc_zero(n)
        for p in pts:
            total = nc_add(total, nc_mul(p, p))
        assert total == nc_zero(n), f"Witness failed for n={n}"

    # 5. Positive-definite trace-involution inner product & Cauchy-Schwarz for n = 1..10
    for n in range(1, 11):
        for d in range(1, 6):
            for _ in range(10):
                P = [rand_nc(rng, n) for _ in range(d)]
                Q = [rand_nc(rng, n) for _ in range(d)]
                ip_pq = sum(nc_trace(nc_mul(P[r], nc_star(Q[r]))) for r in range(d))
                ip_qp = sum(nc_trace(nc_mul(Q[r], nc_star(P[r]))) for r in range(d))
                ip_pp = sum(nc_trace(nc_mul(P[r], nc_star(P[r]))) for r in range(d))
                ip_qq = sum(nc_trace(nc_mul(Q[r], nc_star(Q[r]))) for r in range(d))
                assert ip_pq == ip_qp
                assert ip_pp >= 0 and ip_qq >= 0
                assert (ip_pp == 0) == all(p == nc_zero(n) for p in P)
                assert ip_pq * ip_pq <= ip_pp * ip_qq

    print(
        "[PASS] Independent exact rational verification passed for all structural, "
        "incidence, metric-degeneracy (n=3..30), and trace-inner-product checks."
    )


def main() -> int:
    run_static_audit()
    lean_exe = find_lean_executable()
    run_lean_compile_and_axiom_audit(lean_exe)
    run_computational_verification()
    print("ALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
