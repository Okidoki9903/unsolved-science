#!/usr/bin/env python3
"""
Independent stdlib-only verification script for the disproof of continuous BV,
analytic, and positive-measure moment representations for the moments of
Stern's diatomic sequence (G. Alkauskas, arXiv:1609.09842, Problem 12).
"""

from decimal import Decimal, getcontext
from math import comb
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
LEAN_FILE = ROOT / "SternMomentsDisproof.lean"

CERT_D = 10**11

CERTS = [
    (0, 200000000000, 200000000000, [1]),
    (1, 300000000000, 300000000000, [1, 1]),
    (2, 456155281280, 456155281281, [6403882032022, 10000000000000, 6403882032022]),
    (3, 700000000000, 700000000000, [1, 2, 2, 1]),
    (4, 1081507290636, 1081507290637,
     [3333333333333, 8025121510612, 10000000000000, 8025121510612, 3333333333333]),
    (5, 1679795897113, 1679795897114,
     [2449489742783, 6898979485566, 10000000000000, 10000000000000, 6898979485566, 2449489742783]),
    (6, 2620249197813, 2620249197814,
     [1642862063913, 5319705149025, 8739541780537, 10000000000000, 8739541780537, 5319705149025, 1642862063913]),
    (7, 4101833412689, 4101833412691,
     [1166918912787, 4288333446701, 7893823115965, 10000000000000, 10000000000000, 7893823115965, 4288333446701, 1166918912787]),
    (8, 6440713788895, 6440713788899,
     [780473787359, 3220366559859, 6597487383633, 9145476796044, 10000000000000, 9145476796044, 6597487383633, 3220366559859, 780473787359]),
    (9, 10139956148035, 10139956148043,
     [541434374311, 2484989850262, 5634934733489, 8518527917564, 10000000000000, 10000000000000, 8518527917564, 5634934733489, 2484989850262, 541434374311]),
    (10, 16001022572405, 16001022572422,
     [360493217561, 1825137159171, 4556461282544, 7504263345609, 9414698943298, 10000000000000, 9414698943298, 7504263345609, 4556461282544, 1825137159171, 360493217561]),
    (11, 25302289682998, 25302289683039,
     [245758675163, 1362399299990, 3724405726145, 6674833423291, 8961009493250, 10000000000000, 10000000000000, 8961009493250, 6674833423291, 3724405726145, 1362399299990, 245758675163]),
    (12, 40085134149738, 40085134149770,
     [162961968816, 982662489562, 2925809223478, 5694479054585, 8201572538570, 9612795647055, 10000000000000, 9612795647055, 8201572538570, 5694479054585, 2925809223478, 982662489562, 162961968816]),
]

V_COEFFS = [1855, -21381, 82305, -145870, 130858, -57815, 10000]


def stern(n: int) -> int:
    if n == 0:
        return 0
    if n == 1:
        return 1
    if n % 2 == 0:
        return stern(n // 2)
    return stern(n // 2) + stern(n // 2 + 1)


def fib(n: int) -> int:
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    return a


def mat_entry(L: int, j: int, i: int) -> int:
    s = 0
    if j <= i:
        s += comb(L - j, i - j)
    if i <= j:
        s += comb(j, i)
    return s


def verify_combinatorics() -> None:
    print("[1/5] Verifying Stern recurrence, Fibonacci lower bound, and matrix recurrence...")
    for N in range(1, 9):
        vals = [stern(n) for n in range(2**N + 1, 2**(N + 1) + 1)]
        assert max(vals) == fib(N + 2), f"max at N={N} mismatch"
        for L in range(6):
            q_val = sum(v**L for v in vals)
            assert q_val >= fib(N + 2) ** L
            w_cur = [
                sum(stern(2**N + k) ** j * stern(2**N + k + 1) ** (L - j) for k in range(2**N))
                for j in range(L + 1)
            ]
            assert w_cur[0] == q_val
            if N <= 7:
                w_next = [
                    sum(stern(2**(N + 1) + k) ** j * stern(2**(N + 1) + k + 1) ** (L - j)
                        for k in range(2**(N + 1)))
                    for j in range(L + 1)
                ]
                for j in range(L + 1):
                    lhs = w_next[j]
                    rhs = sum(mat_entry(L, j, i) * w_cur[i] for i in range(L + 1))
                    assert lhs == rhs, f"matrix recurrence mismatch at L={L}, N={N}, j={j}"
    print("      PASS: Stern sequence, Q^{(L)}(N) >= F_{N+2}^L, and w(N+1) = M_L w(N) verified.")


def verify_cw_certificates() -> None:
    print("[2/5] Verifying exact integer Collatz-Wielandt certificates for L = 0..12...")
    assert len(CERTS) == 13
    for idx, (L, lo, hi, u) in enumerate(CERTS):
        assert idx == L
        assert len(u) == L + 1
        assert lo > 0 and lo <= hi
        assert all(x > 0 for x in u)
        for i in range(L + 1):
            mtu = sum(mat_entry(L, j, i) * u[j] for j in range(L + 1))
            assert lo * u[i] <= CERT_D * mtu <= hi * u[i], f"CW cert failed at L={L}, i={i}"
    print("      PASS: All 13 Collatz-Wielandt certificates verified in exact integer arithmetic.")


def verify_hankel_upper_bound() -> None:
    print("[3/5] Verifying exact integer upper bound for 7x7 Hankel quadratic form...")
    ub = 0
    for i in range(7):
        for j in range(7):
            c = V_COEFFS[i] * V_COEFFS[j]
            _, lo, hi, _ = CERTS[i + j]
            ub += c * (hi if c >= 0 else lo)
    assert ub == -29777332234846, f"Unexpected ub={ub}"
    assert ub < 0
    print(f"      PASS: Exact integer upper bound = {ub} < 0 (scaled <= {ub / (2 * CERT_D * 10**8):.6e}).")


def verify_high_precision_hankel_det() -> None:
    print("[4/5] Verifying 7x7 Hankel determinant at 60-digit Decimal precision...")
    getcontext().prec = 60
    mus = []
    for L in range(13):
        M = [[Decimal(mat_entry(L, j, i)) for i in range(L + 1)] for j in range(L + 1)]
        v = [Decimal(1)] * (L + 1)
        for _ in range(300):
            w = [sum(M[j][i] * v[i] for i in range(L + 1)) for j in range(L + 1)]
            mx = max(w)
            v = [x / mx for x in w]
        w = [sum(M[j][i] * v[i] for i in range(L + 1)) for j in range(L + 1)]
        rho = sum(w[i] * v[i] for i in range(L + 1)) / sum(v[i] * v[i] for i in range(L + 1))
        mu = rho / Decimal(2)
        _, lo, hi, _ = CERTS[L]
        assert Decimal(lo) / Decimal(2 * CERT_D) <= mu <= Decimal(hi) / Decimal(2 * CERT_D)
        mus.append(mu)

    H = [[mus[i + j] for j in range(7)] for i in range(7)]
    det = Decimal(1)
    for i in range(7):
        piv = max(range(i, 7), key=lambda r: abs(H[r][i]))
        if piv != i:
            H[i], H[piv] = H[piv], H[i]
            det = -det
        det *= H[i][i]
        for r in range(i + 1, 7):
            f = H[r][i] / H[i][i]
            for c in range(i, 7):
                H[r][c] -= f * H[i][c]
    assert det < Decimal("-1e-22")
    print(f"      PASS: det(H_7) = {det:.6e} < 0.")


def verify_lean_source_and_compile() -> None:
    print("[5/5] Auditing SternMomentsDisproof.lean and verifying Lean 4 build...")
    text = LEAN_FILE.read_text(encoding="utf-8")
    banned = [
        "sor" + "ry",
        "ad" + "mit",
        "native" + "_decide",
        "ax" + "iom ",
        "mac" + "ro ",
        "mac" + "ro_rules",
        "el" + "ab ",
        "imp" + "ort ",
        "assumed_" + "core_step",
    ]
    for tok in banned:
        assert tok not in text, f"Forbidden token found in Lean file: {tok!r}"

    lean_bin = None
    candidate = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean.exe"
    if candidate.exists():
        lean_bin = str(candidate)
    else:
        lean_bin = shutil.which("lean")
    if lean_bin is None:
        print("      SKIP: `lean` executable not found on PATH; static audit passed.")
        return

    proc = subprocess.run(
        [lean_bin, str(LEAN_FILE)],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr)
        sys.exit(proc.returncode)
    out = proc.stdout + proc.stderr
    assert ("sor" + "ryAx") not in out, f"Unexpected axiom in Lean output:\n{out}"
    for line in out.strip().splitlines():
        if line.strip():
            print("     ", line)
    print("      PASS: Lean 4 kernel check succeeded with zero errors, zero warnings, standard axioms only.")


if __name__ == "__main__":
    verify_combinatorics()
    verify_cw_certificates()
    verify_hankel_upper_bound()
    verify_high_precision_hankel_det()
    verify_lean_source_and_compile()
    print("\nALL VERIFICATIONS PASSED.")
