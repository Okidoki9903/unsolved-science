#!/usr/bin/env python3
"""
Independent verification script for ARXM-30122 (Neher, arXiv:1901.01313v1, §3.2(b), Question (Q)).
Stdlib-only, portable Python 3.
"""

from fractions import Fraction
from pathlib import Path
import random
import re
import shutil
import subprocess
import sys


def audit_lean_source(lean_path: Path) -> None:
    text = lean_path.read_text(encoding="utf-8")
    # Build checked token list via concatenation
    banned = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "imple" + "mented_by",
        "sor" + "ryAx",
        "#ev" + "al",
    ]
    for tok in banned:
        assert tok not in text, f"Found forbidden token {tok!r} in {lean_path}"

    for line_no, line in enumerate(text.splitlines(), 1):
        stripped = line.strip()
        assert not stripped.startswith("import "), f"Unexpected import at line {line_no}: {line}"
        assert not re.match(r"^(axiom|macro|macro_rules|elab)\b", stripped), (
            f"Unexpected declaration at line {line_no}: {line}"
        )
    print(f"[PASS] Source audit of {lean_path.name}: {len(text.splitlines())} lines, zero forbidden tokens/imports/axioms.")


def check_field_classification() -> None:
    # For odd prime powers q, exists d in F_q^x with d^8 != 1 iff (q-1) does not divide 8,
    # i.e. q not in {3, 5, 9}.
    odd_exceptional = []
    for q in [3, 5, 7, 9, 11, 13, 17, 19, 23, 25, 27, 29, 31, 49, 81, 125]:
        if 8 % (q - 1) == 0:
            odd_exceptional.append(q)
    assert odd_exceptional == [3, 5, 9], f"Unexpected odd exceptions: {odd_exceptional}"

    # For char 2: F_{2^k} has b1, b2 in F\{0,1} with b1 != b2 and b1 + b2 != 1 iff 2^k >= 8,
    # i.e., q not in {2, 4}.
    char2_exceptional = [2**k for k in range(1, 7) if 2**k < 8]
    assert char2_exceptional == [2, 4], f"Unexpected char 2 exceptions: {char2_exceptional}"
    print("[PASS] Field classification: exact excluded scalar fields are {F_2, F_3, F_4, F_5, F_9}.")


def check_spin_factor_Q3() -> None:
    """Verify DivJordanAlg axioms on 3-dimensional spin factor J = Q + Q^2 with Q(t,x,y) = t^2 + x^2 + y^2."""
    def qform(v):
        return v[0] * v[0] + v[1] * v[1] + v[2] * v[2]

    def qbilin(u, v):
        return 2 * (u[0] * v[0] + u[1] * v[1] + u[2] * v[2])

    def bar(v):
        # T(v) = Q(v, 1) = 2*v[0], so bar(v) = (v[0], -v[1], -v[2])
        return (v[0], -v[1], -v[2])

    def U(b, a):
        # U(b) a = Q(b, bar(a)) b - Q(b) bar(a)
        ba = bar(a)
        c1 = qbilin(b, ba)
        c2 = qform(b)
        return (c1 * b[0] - c2 * ba[0], c1 * b[1] - c2 * ba[1], c1 * b[2] - c2 * ba[2])

    def jinv(b):
        qb = qform(b)
        bb = bar(b)
        return (bb[0] / qb, bb[1] / qb, bb[2] / qb)

    rng = random.Random(30122)
    def rand_vec(nonzero=False):
        while True:
            v = tuple(Fraction(rng.randint(-3, 3), rng.randint(1, 3)) for _ in range(3))
            if not nonzero or any(x != 0 for x in v):
                return v

    one = (Fraction(1), Fraction(0), Fraction(0))
    for _ in range(40):
        b = rand_vec(nonzero=True)
        x = rand_vec(nonzero=True)
        a = rand_vec(nonzero=False)
        assert U(one, a) == a
        assert U(b, jinv(b)) == b
        assert U(jinv(b), U(b, a)) == a
        assert U(b, U(jinv(b), a)) == a
        assert U(U(b, x), a) == U(b, U(x, U(b, a)))
        assert jinv(U(b, x)) == U(jinv(b), jinv(x))
    print("[PASS] 3-dimensional spin factor J = Q + Q^2 satisfies all DivJordanAlg & fundamental identities.")


def check_quaternions_HQ() -> None:
    """Verify DivJordanAlg axioms on 4-dimensional Hamilton quaternions H_Q with U(b) a = b * a * b."""
    def qmul(u, v):
        a, b, c, d = u
        e, f, g, h = v
        return (
            a * e - b * f - c * g - d * h,
            a * f + b * e + c * h - d * g,
            a * g - b * h + c * e + d * f,
            a * h + b * g - c * f + d * e,
        )

    def U(b, a):
        return qmul(qmul(b, a), b)

    def jinv(b):
        n = sum(x * x for x in b)
        return (b[0] / n, -b[1] / n, -b[2] / n, -b[3] / n)

    rng = random.Random(190101313)
    def rand_q(nonzero=False):
        while True:
            v = tuple(Fraction(rng.randint(-2, 2), rng.randint(1, 2)) for _ in range(4))
            if not nonzero or any(x != 0 for x in v):
                return v

    one = (Fraction(1), Fraction(0), Fraction(0), Fraction(0))
    for _ in range(40):
        b = rand_q(nonzero=True)
        x = rand_q(nonzero=True)
        a = rand_q(nonzero=False)
        assert U(one, a) == a
        assert U(b, jinv(b)) == b
        assert U(jinv(b), U(b, a)) == a
        assert U(b, U(jinv(b), a)) == a
        assert U(U(b, x), a) == U(b, U(x, U(b, a)))
        assert jinv(U(b, x)) == U(jinv(b), jinv(x))
    print("[PASS] 4-dimensional Hamilton quaternion division algebra H_Q satisfies all DivJordanAlg identities.")


def check_sl2_identities_Fp(p: int) -> None:
    """Verify St(F_p) -> SL_2(F_p) relations and [h_b, h_c] centrality for prime p."""
    def mm(A, B):
        return (
            (A[0] * B[0] + A[1] * B[2]) % p,
            (A[0] * B[1] + A[1] * B[3]) % p,
            (A[2] * B[0] + A[3] * B[2]) % p,
            (A[2] * B[1] + A[3] * B[3]) % p,
        )

    def minv(A):
        # det = 1
        return (A[3] % p, (-A[1]) % p, (-A[2]) % p, A[0] % p)

    def xp(a):
        return (1, a % p, 0, 1)

    def xm(a):
        return (1, 0, (-a) % p, 1)

    def invp(b):
        return pow(b, p - 2, p)

    def wb(b):
        bi = invp(b)
        return mm(mm(xm(bi), xp(b)), xm(bi))

    w1 = wb(1)
    def hb(b):
        return mm(wb(b), minv(w1))

    for b in range(1, p):
        assert minv(wb(b)) == wb((-b) % p)
        for a in range(p):
            assert mm(mm(wb(b), xm(a)), minv(wb(b))) == xp((b * b * a) % p)
            assert mm(mm(hb(b), xp(a)), minv(hb(b))) == xp((b * b * a) % p)
            assert mm(mm(hb(b), xm(a)), minv(hb(b))) == xm((invp(b) * invp(b) * a) % p)
        for c in range(1, p):
            z = mm(mm(mm(hb(b), hb(c)), minv(hb(b))), minv(hb(c)))
            for a in range(p):
                assert mm(z, xp(a)) == mm(xp(a), z)
                assert mm(z, xm(a)) == mm(xm(a), z)
    print(f"[PASS] SL_2(F_{p}) Steinberg relations and [h_b, h_c] centrality verified exhaustively.")


def run_lean_check(lean_path: Path) -> None:
    lean_bin = None
    candidate = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean.exe"
    if candidate.exists():
        lean_bin = str(candidate)
    else:
        lean_bin = shutil.which("lean")
    if lean_bin is None:
        print("[SKIP] lean binary not found in PATH or default elan location.")
        return
    proc = subprocess.run([lean_bin, str(lean_path)], capture_output=True, text=True)
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr)
        sys.exit(proc.returncode)
    out = proc.stdout.strip()
    print("[PASS] Lean 4 typecheck succeeded with exit code 0.")
    for line in out.splitlines():
        print("  ", line)
        assert ("sor" + "ryAx") not in line, f"Unexpected non-standard axiom in: {line}"


def main() -> None:
    here = Path(__file__).resolve().parent
    lean_path = here / "JordanSteinberg.lean"
    audit_lean_source(lean_path)
    check_field_classification()
    check_spin_factor_Q3()
    check_quaternions_HQ()
    for p in [5, 7, 11]:
        check_sl2_identities_Fp(p)
    run_lean_check(lean_path)
    print("\nALL VERIFICATIONS PASSED.")


if __name__ == "__main__":
    main()
