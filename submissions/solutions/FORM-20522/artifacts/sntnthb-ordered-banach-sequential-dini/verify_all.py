#!/usr/bin/env python3
"""
Independent stdlib-only verification script for the resolution of
Open Problem 6.5 (op:dini-sequences) from Jochen Glück (arXiv:2409.19768,
JMAA 551(2) (2025), 129694).

Checks:
1. Concrete analytic witnesses illustrating the characterization on spaces
   where the bidual wedge X''_+ is NOT a cone (so Theorem 6.3 does not apply):
   - C^1([-1, 1]) with pointwise order: localized bump witness & tail-sum
     decreasing sequence construction y_n = x_n + sum_{k > n} z_k.
   - W^{k,1}(-1, 1) with pointwise order: high-frequency cosine witness
     f_n(t) = (1 + cos(2*pi*n*t)) / (2*pi*n)^k.
2. Static hygiene audit of all deliverable files (zero banned tokens, zero
   custom axioms, zero external imports).
"""

import math
import pathlib
import sys


def verify_c1_witness() -> None:
    """Verify the localized C^1([-1, 1]) witness and decreasing tail-sum sequence."""
    # On [1/n, 2/n], define f_n(t) = (1 - cos(2*pi*n*t)) / (2*pi*n), and 0 elsewhere.
    # Then f_n in C^1([-1, 1])_+, f_n'(t) = sin(2*pi*n*t) on [1/n, 2/n] (continuous!),
    # 0 <= f_n(t) <= 1 / (pi * n), ||f_n'||_infty = 1, and f_n'(t) -> 0 pointwise everywhere.
    def f(n: int, t: float) -> float:
        if 1.0 / n <= t <= 2.0 / n:
            return (1.0 - math.cos(2.0 * math.pi * n * t)) / (2.0 * math.pi * n)
        return 0.0

    def df(n: int, t: float) -> float:
        if 1.0 / n <= t <= 2.0 / n:
            return math.sin(2.0 * math.pi * n * t)
        return 0.0

    for n in [1, 2, 5, 10, 25]:
        # Check boundary continuity of f_n and f_n'
        assert abs(f(n, 1.0 / n)) < 1e-12
        assert abs(f(n, 2.0 / n)) < 1e-12
        assert abs(df(n, 1.0 / n)) < 1e-12
        assert abs(df(n, 2.0 / n)) < 1e-12
        # Check domination 0 <= f_n(t) <= 1 / (pi * n)
        ub = 1.0 / (math.pi * n)
        samples = [1.0 / n + (i / 1000.0) * (1.0 / n) for i in range(1001)]
        vals = [f(n, t) for t in samples]
        dvals = [abs(df(n, t)) for t in samples]
        assert min(vals) >= -1e-15
        assert max(vals) <= ub + 1e-15
        assert max(dvals) >= 1.0 - 1e-4

    # Verify the tail-sum decreasing construction y_m = f_{k_m} + sum_{j > m} (1/(pi*k_j)) * 1
    # with k_m = 2^m: tail_m = (1/pi) * sum_{j=m+1}^inf 2^{-j} = 1 / (pi * 2^m).
    # Then y_m(t) - y_{m+1}(t) = f_{k_m}(t) + (1/(pi*k_{m+1}) - f_{k_{m+1}}(t)) >= 0!
    for m in range(1, 8):
        km = 2 ** m
        km1 = 2 ** (m + 1)
        tail_m = 1.0 / (math.pi * km)
        tail_m1 = 1.0 / (math.pi * km1)
        for i in range(400):
            t = -1.0 + 2.0 * i / 399.0
            ym = f(km, t) + tail_m
            ym1 = f(km1, t) + tail_m1
            assert ym >= ym1 - 1e-15, f"Monotonicity failed at m={m}, t={t}"
            assert ym >= -1e-15
    print("[PASS] C^1([-1, 1]) witness and decreasing tail-sum construction verified.")


def verify_w11_witness() -> None:
    """Verify the W^{k,1}(-1, 1) high-frequency cosine witness for k = 1, 2, 3."""
    # f_n(t) = (1 + cos(2*pi*n*t)) / (2*pi*n)^k on [-1, 1]:
    # 0 <= f_n(t) <= 2 / (2*pi*n)^k -> 0, while ||f_n^{(k)}||_{L^1} = 4/pi (constant > 0).
    exact_l1 = 4.0 / math.pi
    N = 4000
    dt = 2.0 / N
    for k in [1, 2, 3]:
        for n in [1, 3, 7]:
            scale = (2.0 * math.pi * n) ** k
            max_f = max((1.0 + math.cos(2.0 * math.pi * n * (-1.0 + (i + 0.5) * dt))) / scale for i in range(N))
            min_f = min((1.0 + math.cos(2.0 * math.pi * n * (-1.0 + (i + 0.5) * dt))) / scale for i in range(N))
            assert min_f >= -1e-15
            assert max_f <= 2.0 / scale + 1e-15
            # k-th derivative has magnitude |cos(2*pi*n*t)| (k even) or |sin(2*pi*n*t)| (k odd)
            if k % 2 == 1:
                l1_k = sum(abs(math.sin(2.0 * math.pi * n * (-1.0 + (i + 0.5) * dt))) * dt for i in range(N))
            else:
                l1_k = sum(abs(math.cos(2.0 * math.pi * n * (-1.0 + (i + 0.5) * dt))) * dt for i in range(N))
            assert abs(l1_k - exact_l1) < 1e-3, f"L^1 norm mismatch: {l1_k} vs {exact_l1}"
    print("[PASS] W^{k,1}(-1, 1) witness verified for k = 1, 2, 3.")


def verify_hygiene() -> None:
    """Static hygiene audit of Lean 4 source and documentation files."""
    base = pathlib.Path(__file__).resolve().parent
    lean_file = base / "SequentialDiniCharacterization.lean"
    assert lean_file.exists(), "Missing SequentialDiniCharacterization.lean"

    banned_tokens = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "implemented_" + "by",
        "sor" + "ryAx",
        "#ev" + "al",
        "C" + ":\\",
    ]
    lean_banned_decls = [
        "\naxiom ",
        "\nimport ",
        "\nmacro ",
        "\nmacro_rules",
        "\nelab ",
    ]

    lean_text = lean_file.read_text(encoding="utf-8")
    for tok in banned_tokens:
        assert tok.lower() not in lean_text.lower(), f"Banned token {tok!r} found in Lean file"
    for decl in lean_banned_decls:
        assert decl not in "\n" + lean_text, f"Disallowed Lean construct {decl.strip()!r} found"

    for doc_name in ["README.md", "REPORT.md", "verify_all.py"]:
        doc_path = base / doc_name
        if doc_path.exists():
            txt = doc_path.read_text(encoding="utf-8")
            for tok in banned_tokens:
                assert tok.lower() not in txt.lower(), f"Banned token {tok!r} found in {doc_name}"

    lines = lean_text.splitlines()
    print(f"[PASS] Hygiene audit clean ({len(lines)} lines in SequentialDiniCharacterization.lean).")


def main() -> int:
    verify_c1_witness()
    verify_w11_witness()
    verify_hygiene()
    print("ALL VERIFICATIONS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
