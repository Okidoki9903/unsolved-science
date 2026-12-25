#!/usr/bin/env python3
"""
Independent verification harness for the complete constructive resolution of
Open Problem 14 in Basheer-Ahmad-Ali (JNFS 2022, DOI: 10.54216/jnfs.030204).

Stdlib-only, portable across Windows/Linux/macOS.
"""

from itertools import product
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
LEAN_FILE = HERE / "CyclicNeutrosophicDupletsTriplets.lean"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def find_lean() -> str:
    found = shutil.which("lean")
    if found:
        return found
    home = Path.home()
    candidates = [
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean.exe",
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean",
        home / ".elan" / "bin" / "lean.exe",
        home / ".elan" / "bin" / "lean",
    ]
    for cand in candidates:
        if cand.exists():
            return str(cand)
    raise RuntimeError("Could not locate `lean` binary.")


def audit_hygiene() -> None:
    """Verify zero banned tokens or metaprogramming escape hatches across all files."""
    # Dynamically assembled audit tokens (zero literal banned tokens in source)
    banned_universal = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "implemented_" + "by",
        "sor" + "ryAx",
        "#" + "eval",
        "C:" + "\\",
    ]
    banned_lean_only = [
        r"\bmac" + r"ro\b",
        r"\bmacro_" + r"rules\b",
        r"\bel" + r"ab\b",
        r"\bun" + r"safe\b",
        r"\bopa" + r"que\b",
        r"\bax" + r"iom\b",
    ]
    for path in sorted(HERE.iterdir()):
        if not path.is_file() or path.suffix not in {".lean", ".py", ".md"}:
            continue
        text = path.read_text(encoding="utf-8")
        low = text.lower()
        for tok in banned_universal:
            if tok.lower() in low:
                raise AssertionError(f"Hygiene failure: forbidden token detected in {path.name}")
        if path.suffix == ".lean":
            for pat in banned_lean_only:
                if re.search(pat, text):
                    raise AssertionError(f"Lean hygiene failure: pattern {pat} in {path.name}")
    print("[PASS] Source hygiene audit (zero banned tokens, zero custom axioms, zero metaprogramming).")


def verify_lean() -> None:
    """Compile CyclicNeutrosophicDupletsTriplets.lean and audit axioms."""
    lean_bin = find_lean()
    proc = subprocess.run(
        [lean_bin, LEAN_FILE.name],
        cwd=str(HERE),
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr)
        raise RuntimeError(f"Lean compilation failed with exit code {proc.returncode}")
    if proc.stderr.strip():
        raise RuntimeError(f"Unexpected Lean stderr output:\n{proc.stderr}")

    lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
    axiom_count = 0
    joined = "\n".join(lines)
    if "warning:" in joined.lower() or "error:" in joined.lower():
        raise RuntimeError(f"Lean emitted warnings or errors:\n{proc.stdout}")

    # Parse #print axioms blocks
    blocks = re.findall(
        r"'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)",
        proc.stdout,
        flags=re.MULTILINE,
    )
    if len(blocks) < 19:
        raise AssertionError(f"Expected >= 19 axiom audit lines, got {len(blocks)}")
    for decl, ax_str in blocks:
        axiom_count += 1
        if ax_str:
            used = {a.strip() for a in ax_str.split(",") if a.strip()}
            bad = used - ALLOWED_AXIOMS
            if bad:
                raise AssertionError(f"Declaration {decl} uses non-standard axioms: {bad}")
    print(f"[PASS] Lean 4 compilation succeeded (0 errors, 0 warnings, {axiom_count} theorems audited with standard axioms only).")


# ============================================================================
# Independent Computational Verification of All Structural & Counting Theorems
# ============================================================================

def nc_mul(x, y, mod=None):
    n = len(x) - 1
    out = [0] * (n + 1)
    out[0] = x[0] * y[0]
    for k in range(1, n + 1):
        s = x[0] * y[k] + x[k] * y[0]
        for i in range(1, n + 1):
            j = (k - i) % n
            if j == 0:
                j = n
            s += x[i] * y[j]
        out[k] = s
    if mod is not None:
        out = [v % mod for v in out]
    return tuple(out)


def phi(x, mod=None):
    """Isomorphism R_n(I) -> R x R[C_n], storing I_n at index 0 of R[C_n]."""
    n = len(x) - 1
    c = [0] * n
    c[0] = x[0] + x[n]
    for k in range(1, n):
        c[k] = x[k]
    if mod is not None:
        c = [v % mod for v in c]
    return x[0] % mod if mod is not None else x[0], tuple(c)


def phi_inv(a0, c, mod=None):
    n = len(c)
    out = [0] * (n + 1)
    out[0] = a0
    for k in range(1, n):
        out[k] = c[k]
    out[n] = c[0] - a0
    if mod is not None:
        out = [v % mod for v in out]
    return tuple(out)


def cyc_mul(a, b, mod=None):
    n = len(a)
    out = [0] * n
    for k in range(n):
        s = 0
        for i in range(n):
            s += a[i] * b[(k - i) % n]
        out[k] = s % mod if mod is not None else s
    return tuple(out)


def verify_finite_field_counts() -> None:
    def brute_counts(p, n):
        elems = list(product(range(p), repeat=n + 1))
        idemp = [e for e in elems if nc_mul(e, e, p) == e]
        duplets = sum(
            1 for x in elems for y in elems
            if nc_mul(x, y, p) == x and nc_mul(y, x, p) == x
        )
        triplets = 0
        for y in idemp:
            xs = [x for x in elems if nc_mul(x, y, p) == x]
            for x in xs:
                for z in xs:
                    if nc_mul(x, z, p) == y:
                        triplets += 1
        return len(idemp), duplets, triplets

    # Split semisimple cases (n | p - 1)
    for p, n in [(3, 1), (3, 2), (5, 2)]:
        idemp, dup, trip = brute_counts(p, n)
        assert idemp == 2 ** (n + 1), (p, n, idemp)
        assert dup == (2 * p - 1) ** (n + 1), (p, n, dup)
        assert trip == p ** (n + 1), (p, n, trip)

    # Modular prime-power cases (n = p^k)
    for p, n in [(2, 2), (2, 4), (3, 3)]:
        idemp, dup, trip = brute_counts(p, n)
        assert idemp == 4, (p, n, idemp)
        assert dup == (2 * p - 1) * (p ** n + n * (p - 1) * (p ** (n - 1))), (p, n, dup)
        assert trip == p * (1 + (p - 1) * (p ** (n - 1))), (p, n, trip)

    # Non-split coprime case: F_2, n = 3 (t^3 - 1 = (t - 1)(t^2 + t + 1) => F_2 x F_2 x F_4)
    idemp, dup, trip = brute_counts(2, 3)
    assert (idemp, dup, trip) == (8, 63, 16)
    print("[PASS] Exhaustive finite-field verification (split, modular prime-power, and non-split coprime).")


def verify_dft_algorithm() -> None:
    """Verify constructive DFT spectral generation of all duplets & triplets over F_5, n = 2 (zeta = 4) and F_7, n = 3 (zeta = 2)."""
    for p, n, zeta in [(5, 2, 4), (7, 3, 2)]:
        assert pow(zeta, n, p) == 1
        for k in range(1, n):
            assert pow(zeta, k, p) != 1
        n_inv = pow(n, p - 2, p)

        def dft_fwd(x):
            a0, c = phi(x, p)
            spec = tuple(
                sum(c[k] * pow(zeta, j * k, p) for k in range(n)) % p
                for j in range(n)
            )
            return a0, spec

        def dft_inv(a0, spec):
            c = tuple(
                (n_inv * sum(spec[j] * pow(zeta, j * ((n - k) % n), p) for j in range(n))) % p
                for k in range(n)
            )
            return phi_inv(a0, c, p)

        # Verify bijection and ring isomorphism on sample elements
        samples = [(i % p, *((i + k) % p for k in range(1, n + 1))) for i in range(15)]
        for x in samples:
            assert dft_inv(*dft_fwd(x)) == x
        for x in samples[:5]:
            for y in samples[:5]:
                a0, sx = dft_fwd(x)
                b0, sy = dft_fwd(y)
                c0, sxy = dft_fwd(nc_mul(x, y, p))
                assert c0 == (a0 * b0) % p
                assert sxy == tuple((sx[j] * sy[j]) % p for j in range(n))

        # Constructive triplet generation via spectral masks & units
        generated_triplets = set()
        for mask in product([False, True], repeat=n + 1):
            unit_choices = [range(1, p) if m else [0] for m in mask]
            for u in product(*unit_choices):
                x = dft_inv(u[0], u[1:])
                y = dft_inv(1 if mask[0] else 0, tuple(1 if m else 0 for m in mask[1:]))
                z = dft_inv(
                    pow(u[0], p - 2, p) if mask[0] else 0,
                    tuple(pow(u[j + 1], p - 2, p) if mask[j + 1] else 0 for j in range(n)),
                )
                assert nc_mul(x, y, p) == x and nc_mul(y, x, p) == x
                assert nc_mul(y, z, p) == z and nc_mul(z, y, p) == z
                assert nc_mul(x, z, p) == y and nc_mul(z, x, p) == y
                generated_triplets.add((x, y, z))
        assert len(generated_triplets) == p ** (n + 1)
    print("[PASS] Constructive DFT algorithm verified on F_5 (n=2) and F_7 (n=3).")


def verify_integer_theorems() -> None:
    """Verify Z_5(I) infinite-order triplet family and non-idempotent duplets for n = 2..7."""
    # Z_5(I) fundamental unit v = 1 - g - g^4
    v = (1, -1, 0, 0, -1)
    v_inv = (1, 0, -1, -1, 0)
    assert cyc_mul(v, v_inv) == (1, 0, 0, 0, 0)
    I5 = (0, 0, 0, 0, 0, 1)

    a, b, c = 1, 0, 0
    cur = (1, 0, 0, 0, 0)
    cur_inv = (1, 0, 0, 0, 0)
    seen = set()
    for _ in range(16):
        assert cur == (a, -b, c, c, -b)
        x = phi_inv(0, cur)
        z = phi_inv(0, cur_inv)
        assert nc_mul(x, I5) == x and nc_mul(I5, x) == x
        assert nc_mul(I5, z) == z and nc_mul(z, I5) == z
        assert nc_mul(x, z) == I5 and nc_mul(z, x) == I5
        assert x not in seen
        seen.add(x)
        a, b, c = a + 2 * b, a + b + c, b
        cur = cyc_mul(cur, v)
        cur_inv = cyc_mul(cur_inv, v_inv)

    # Non-idempotent imperfect duplets in Z_n(I) for n = 2..7
    for n in range(2, 8):
        x = phi_inv(0, tuple([1] * n))
        y = phi_inv(0, tuple(1 if i == 1 else 0 for i in range(n)))
        assert nc_mul(x, y) == x and nc_mul(y, x) == x
        assert nc_mul(y, y) != y
    print("[PASS] Integer ring Z_n(I) theorems verified (Z_5(I) infinite family & Z_n(I) non-idempotent duplets).")


def main() -> int:
    audit_hygiene()
    verify_lean()
    verify_finite_field_counts()
    verify_dft_algorithm()
    verify_integer_theorems()
    print("ALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
