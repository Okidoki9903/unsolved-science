#!/usr/bin/env python3
r"""
Independent verification script for Smarandache's Unsolved Problem 34 (Case 12):
  x^(m/n) - floor(x) = m/n   for y = m/n in Q \ Z (n >= 2, gcd(|m|, n) = 1).

Uses Python standard library only.
"""

import math
from pathlib import Path


def brute_pos_floors(m: int, n: int, k_limit: int = 80) -> list[int]:
    """Exact integer-inequality scan for positive solutions x > 0 with floor k."""
    sols = []
    for k in range(0, k_limit):
        if m > 0:
            if (k ** m) * (n ** n) <= (k * n + m) ** n < ((k + 1) ** m) * (n ** n):
                sols.append(k)
        else:
            p = -m
            if k * n - p > 0:
                r = k * n - p
                if (k ** p) * (r ** n) <= (n ** n) < ((k + 1) ** p) * (r ** n):
                    sols.append(k)
    return sols


def theory_pos_floors(m: int, n: int) -> list[int]:
    """Exact classification from SmarandacheP34.lean for positive solutions x > 0."""
    if m > 2 * n:
        return [1]
    if n < m < 2 * n:
        res = []
        k = 1
        while (k ** m) * (n ** n) <= (k * n + m) ** n:
            res.append(k)
            k += 1
        return res
    if 0 < m < n:
        return [0]
    p = -m
    k = p // n + 1
    r = k * n - p
    if (k ** p) * (r ** n) <= (n ** n) < ((k + 1) ** p) * (r ** n):
        return [k]
    return []


def brute_neg_floors(m: int, n: int, j_limit: int = 80) -> list[int]:
    """Exact integer-inequality scan for negative solutions x < 0 with floor -j."""
    if n % 2 == 0:
        return []
    sols = []
    for j in range(1, j_limit):
        if m % 2 == 0:
            if m > 0 and m - j * n > 0:
                if ((j - 1) ** m) * (n ** n) < (m - j * n) ** n <= (j ** m) * (n ** n):
                    sols.append(-j)
        else:
            if m > 0 and j * n - m > 0:
                if ((j - 1) ** m) * (n ** n) < (j * n - m) ** n <= (j ** m) * (n ** n):
                    sols.append(-j)
            elif m < 0:
                p = -m
                if ((j - 1) ** p) * ((j * n + p) ** n) < (n ** n) <= (j ** p) * ((j * n + p) ** n):
                    sols.append(-j)
    return sols


def theory_neg_floors(m: int, n: int) -> list[int]:
    """Exact classification from SmarandacheP34.lean for negative solutions x < 0."""
    if n % 2 == 0:
        return []
    if m < 0:
        return [-1] if (m % 2 != 0) else []
    if m % 2 == 0:
        if n < m < 2 * n:
            return [-1]
        if m > 3 * n:
            return [-2]
        return []
    if m > n:
        return []
    res = []
    j = 1
    while (j * n - m) ** n <= (j ** m) * (n ** n):
        res.append(-j)
        j += 1
    return res


def verify_numeric(m: int, n: int, k: int, positive: bool) -> None:
    """Floating-point cross-check that the reconstructed root satisfies x^(m/n) - floor(x) = m/n."""
    y = m / n
    val = k + y
    if positive:
        assert val > 0
        x = val ** (n / m)
        assert math.floor(x) == k
        lhs = (x ** (m / n)) - math.floor(x)
        assert abs(lhs - y) < 1e-8, f"Residual too large for y={m}/{n}, k={k}: {lhs} vs {y}"
    else:
        assert n % 2 == 1
        if m % 2 == 0:
            assert val > 0
            x = -(val ** (n / m))
            lhs = (abs(x) ** (m / n)) - math.floor(x)
        else:
            assert val < 0
            x = -((-val) ** (n / m))
            lhs = -(abs(x) ** (m / n)) - math.floor(x)
        assert math.floor(x) == k
        assert abs(lhs - y) < 1e-8, f"Residual too large for y={m}/{n}, k={k}: {lhs} vs {y}"


def main() -> None:
    tested = 0
    total_pos = 0
    total_neg = 0

    for n in range(2, 16):
        for m in range(-45, 46):
            if m == 0 or math.gcd(abs(m), n) != 1:
                continue
            tested += 1
            bp = brute_pos_floors(m, n)
            tp = theory_pos_floors(m, n)
            assert bp == tp, f"Positive mismatch at {m}/{n}: {bp} != {tp}"
            for k in tp:
                verify_numeric(m, n, k, positive=True)
            total_pos += len(tp)

            bn = brute_neg_floors(m, n)
            tn = theory_neg_floors(m, n)
            assert bn == tn, f"Negative mismatch at {m}/{n}: {bn} != {tn}"
            for k in tn:
                verify_numeric(m, n, k, positive=False)
            total_neg += len(tn)

    # Verify Regime 4 concrete witnesses
    assert theory_pos_floors(-7, 4) == [2]
    verify_numeric(-7, 4, 2, positive=True)
    assert theory_pos_floors(-3, 2) == []

    # Verify unboundedness families
    for K in range(1, 7):
        n = K * K + 2
        m = n + 1
        assert math.gcd(m, n) == 1
        sols = theory_pos_floors(m, n)
        assert len(sols) >= K and sols[:K] == list(range(1, K + 1))

    for J in range(1, 5):
        n = 2 * (J ** 3) + 3
        m = n - 2
        assert n % 2 == 1 and m % 2 == 1 and math.gcd(m, n) == 1
        sols = theory_neg_floors(m, n)
        assert len(sols) >= J and sols[:J] == [-j for j in range(1, J + 1)]

    # Verify Case 5 correction (y = 2, x = 2)
    assert (2 ** 2) - math.floor(2) == 2

    # Check Lean source presence and zero external imports
    lean_path = Path(__file__).resolve().parent / "SmarandacheP34.lean"
    assert lean_path.is_file(), "SmarandacheP34.lean not found"
    lines = lean_path.read_text(encoding="utf-8").splitlines()
    imports = [ln for ln in lines if ln.strip().startswith("import ")]
    assert len(imports) == 0, f"Unexpected imports: {imports}"

    print(f"PASS: Verified {tested} reduced rational exponents in Q\\Z "
          f"({total_pos} positive roots, {total_neg} negative roots).")
    print(f"PASS: Regime 4 witnesses (-7/4 -> k=2, -3/2 -> empty), "
          f"unbounded families, and Case 5 (y=2, x=2) verified.")
    print(f"PASS: SmarandacheP34.lean has {len(lines)} lines and 0 external imports.")


if __name__ == "__main__":
    main()
