#!/usr/bin/env python3
"""
Independent verification harness for Problem 11.6 of Pandey & Pandey (2026)
formalized in ProductsRelativelyFlat.lean (Lean 4 v4.36.0, Init-only).
Standard library only.
"""

from fractions import Fraction
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys


EXPECTED_THEOREMS = [
    "ProductsRelativelyFlat.tor1_prod_iff_syzygy_ML",
    "ProductsRelativelyFlat.tor1_prod_iff_uniform_PPStab",
    "ProductsRelativelyFlat.cyclic_tor1_prod_iff",
    "ProductsRelativelyFlat.maxFlat_prod_iff",
    "ProductsRelativelyFlat.fp_chase_recovery",
    "ProductsRelativelyFlat.monoidRing_sharp_separation",
    "ProductsRelativelyFlat.boolRing_maxFlat_closed_prod",
    "ProductsRelativelyFlat.boolRing_exists_non_fg_maxIdeal",
]

STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def find_lean_executable() -> str:
    env_lean = os.environ.get("LEAN_EXE")
    if env_lean and Path(env_lean).is_file():
        return env_lean
    home = Path.home()
    candidates = [
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean.exe",
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean",
    ]
    for cand in candidates:
        if cand.is_file():
            return str(cand)
    found = shutil.which("lean")
    if found:
        return found
    raise FileNotFoundError("Could not locate Lean 4.36.0 executable.")


def check_live_lean(root: Path) -> None:
    lean_exe = find_lean_executable()
    lean_file = root / "ProductsRelativelyFlat.lean"
    proc = subprocess.run(
        [lean_exe, str(lean_file)],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr, file=sys.stderr)
        raise AssertionError(f"Lean exited with code {proc.returncode}")
    if proc.stderr.strip():
        raise AssertionError(f"Unexpected stderr from Lean:\n{proc.stderr}")

    lines = [line.strip() for line in proc.stdout.splitlines() if line.strip()]
    found_axioms = {}
    for line in lines:
        m = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", line)
        if not m:
            raise AssertionError(f"Unexpected Lean output (warning/error): {line}")
        thm = m.group(1)
        ax_list = [a.strip() for a in m.group(2).split(",") if a.strip()]
        found_axioms[thm] = set(ax_list)

    for thm in EXPECTED_THEOREMS:
        if thm not in found_axioms:
            raise AssertionError(f"Missing axiom audit output for {thm}")
        extra = found_axioms[thm] - STANDARD_AXIOMS
        if extra:
            raise AssertionError(f"Non-standard axioms for {thm}: {extra}")
    print(f"[PASS] Live Lean 4 compilation and axiom audit ({len(EXPECTED_THEOREMS)} main theorems).")


def check_hygiene(root: Path) -> None:
    banned_tokens = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "implemented_" + "by",
        "sor" + "ryAx",
        "#ev" + "al",
        "C:" + "\\",
    ]
    files_to_scan = [
        root / "ProductsRelativelyFlat.lean",
        root / "README.md",
        root / "REPORT.md",
        root / "verify_all.py",
        root / "lean-toolchain",
    ]
    for path in files_to_scan:
        if not path.is_file():
            raise AssertionError(f"Missing deliverable: {path.name}")
        text = path.read_text(encoding="utf-8")
        lower_text = text.lower()
        for tok in banned_tokens:
            if tok.lower() in lower_text:
                raise AssertionError(f"Banned token detected in {path.name}")

    lean_text = (root / "ProductsRelativelyFlat.lean").read_text(encoding="utf-8")
    forbidden_lean_decls = [
        r"(?m)^\s*import\b",
        r"(?m)^\s*axiom\b",
        r"(?m)^\s*macro\b",
        r"(?m)^\s*macro_rules\b",
        r"(?m)^\s*elab\b",
        r"(?m)^\s*unsafe\b",
        r"(?m)^\s*opaque\b",
    ]
    for pat in forbidden_lean_decls:
        if re.search(pat, lean_text):
            raise AssertionError(f"Forbidden Lean declaration matching {pat}")

    tc = (root / "lean-toolchain").read_text(encoding="utf-8").strip()
    if tc != "leanprover/lean4:v4.36.0":
        raise AssertionError(f"Unexpected lean-toolchain content: {tc}")

    # GFM math hygiene on Markdown files
    for md_name in ("README.md", "REPORT.md"):
        md_text = (root / md_name).read_text(encoding="utf-8")
        if re.search(r"\*\$[^$]+\$\*", md_text):
            raise AssertionError(f"Italic-wrapped math found in {md_name}")
        # Check bare inline $...$ (excluding $$...$$ and $`...`$) for underscores
        stripped = re.sub(r"\$\$[\s\S]*?\$\$", "", md_text)
        stripped = re.sub(r"\$`[^`]*`\$", "", stripped)
        for m in re.finditer(r"(?<!\$)\$(?!\$)([^$\n]+?)(?<!\$)\$(?!\$)", stripped):
            if "_" in m.group(1):
                raise AssertionError(f"Underscore inside bare inline math in {md_name}: ${m.group(1)}$")

    print("[PASS] Static hygiene, zero banned tokens, and GFM math checks.")


def check_computational_models() -> None:
    # 1. Dyadic monoid ring F_2[x^{D_{>=0}}]: Euclidean Bezout GCD on grid 2^{-K} N
    def poly_mul(p: set[int], q: set[int]) -> set[int]:
        out: set[int] = set()
        for a in p:
            for b in q:
                if (a + b) in out:
                    out.remove(a + b)
                else:
                    out.add(a + b)
        return out

    def poly_add(p: set[int], q: set[int]) -> set[int]:
        return p ^ q

    def poly_bezout(f: set[int], g: set[int]) -> tuple[set[int], set[int], set[int]]:
        a, b = set(f), set(g)
        u0, v0 = {0}, set()
        u1, v1 = set(), {0}
        while b:
            da = max(a) if a else -1
            db = max(b)
            if da < db:
                a, b = b, a
                u0, u1 = u1, u0
                v0, v1 = v1, v0
                continue
            shift = {da - db}
            a = poly_add(a, poly_mul(shift, b))
            u0 = poly_add(u0, poly_mul(shift, u1))
            v0 = poly_add(v0, poly_mul(shift, v1))
        return a, u0, v0

    test_pairs = [
        ({0, 1, 3}, {0, 2, 4}),
        ({1, 2, 5}, {2, 3, 6}),
        ({0, 3, 7}, {1, 4, 5}),
    ]
    for f, g in test_pairs:
        d, u, v = poly_bezout(f, g)
        assert d == poly_add(poly_mul(u, f), poly_mul(v, g))

    # 2. Verify C_n = R / J_n threshold obstruction for all dyadic r = a / 2^k in (0, 1]
    for k in range(0, 7):
        for a in range(1, 2 ** k + 1):
            r = Fraction(a, 2 ** k)
            assert Fraction(0) < r <= Fraction(1)
            # In coordinate n = k, threshold is 1 - 1 / 2^(k+1)
            thresh_k = Fraction(1) - Fraction(1, 2 ** (k + 1))
            # x^1 is in J_k (1 > thresh_k), while x^{1-r} is NOT in J_k (1 - r <= thresh_k)
            assert Fraction(1) > thresh_k
            assert (Fraction(1) - r) <= thresh_k

    # 3. Boolean ring finite model F_2^m: Boolean join absorption e * a_i = a_i
    for m in range(1, 7):
        mask_all = (1 << m) - 1
        sample = [mask_all & (0b101010 >> i) for i in range(4)]
        join_val = 0
        for a in sample:
            # Boolean join a + b + a*b in F_2^m is bitwise OR
            join_val = (join_val ^ a) ^ (join_val & a)
        for a in sample:
            assert (join_val & a) == a

    print("[PASS] Independent Python verification of dyadic Bezout GCD, C_n threshold obstruction, and Boolean join.")


def main() -> None:
    root = Path(__file__).resolve().parent
    check_hygiene(root)
    check_computational_models()
    check_live_lean(root)
    print("ALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
