"""Independent re-check of SOC-20008: minimum PH order of c(a^2+b^2)/((s+c)((s+a)^2+b^2)).

Written from the statement only (n = ceil(pi/atan((a-c)/b)) for a>c, b>0; n = 3 for b = 0).
Differences from the merged script: n comes from powers of the Gaussian rational (b + i d)
with an exact sign test (no angle doubling), the generator is built from the polygon
chords by a separate solve, and the transfer function is compared with F(s) at n+4 rational
points by exact Gaussian elimination (not by Cayley-Hamilton moment identities).
Standard library only; results are written next to this file.
"""
import json
import pathlib
from fractions import Fraction as F


def order_formula(a, b, c):
    """Exact ceil(pi/atan(d/b)): smallest m with arg((b+id)^m) >= pi."""
    d = a - c
    re_, im_ = F(1), F(0)
    m = 0
    while True:
        re_, im_ = re_ * b - im_ * d, re_ * d + im_ * b
        m += 1
        # argument of (b+id)^m is m*phi, phi in (0, pi/2); crossing pi <=> im <= 0 after positive
        if im_ <= 0:
            return m


def solve(M, rhs):
    """Exact Gauss-Jordan; M list of rows of Fractions, rhs list."""
    n = len(M)
    A = [row[:] + [rhs[i]] for i, row in enumerate(M)]
    for col in range(n):
        piv = next(r for r in range(col, n) if A[r][col] != 0)
        A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        A[col] = [x / pv for x in A[col]]
        for r in range(n):
            if r != col and A[r][col] != 0:
                f = A[r][col]
                A[r] = [x - f * y for x, y in zip(A[r], A[col])]
    return [A[i][n] for i in range(n)]


def build_T(a, b, c, n):
    d = a - c
    den = b * b + d * d
    step = ((b * b - d * d) / den, 2 * b * d / den)  # e^{i theta}
    pts = [(F(1), F(0))]
    for _ in range(n - 1):
        x, y = pts[-1]
        pts.append((x * step[0] - y * step[1], x * step[1] + y * step[0]))
    lam = den / (2 * d)
    Q = [[F(0)] * n for _ in range(n)]
    for j in range(n - 1):
        Q[j][j], Q[j][j + 1] = -lam, lam
    zx, zy = pts[-1]
    u = (pts[0][0] - zx, pts[0][1] - zy)
    v = (pts[n - 2][0] - zx, pts[n - 2][1] - zy)
    w = (-d * zx - b * zy, b * zx - d * zy)  # (-d+ib) z
    det = u[0] * v[1] - u[1] * v[0]
    p = (w[0] * v[1] - w[1] * v[0]) / det
    q = (u[0] * w[1] - u[1] * w[0]) / det
    assert p > 0 and q >= 0
    Q[n - 1][0] += p
    Q[n - 1][n - 2] += q
    Q[n - 1][n - 1] = -(p + q)
    for j in range(n):
        assert sum(Q[j]) == 0
        assert sum(Q[j][k] * pts[k][0] for k in range(n)) == -d * pts[j][0] - b * pts[j][1]
        assert sum(Q[j][k] * pts[k][1] for k in range(n)) == b * pts[j][0] - d * pts[j][1]
    r = d / b
    h = [1 - x - r * y for x, y in pts]
    assert h[0] == 0 and h[1] == 0 and all(t > 0 for t in h[2:])
    A = [[Q[i][k] - (c if i == k else 0) for k in range(n)] for i in range(n)]
    negA = [[-t for t in row] for row in A]
    vv = solve(negA, h)  # (-A) v = h
    assert all(t > 0 for t in vv)
    T = [[A[i][k] * vv[k] / vv[i] for k in range(n)] for i in range(n)]
    exit_ = [-sum(row) for row in T]
    for i in range(n):
        assert T[i][i] < 0 and all(T[i][k] >= 0 for k in range(n) if k != i) and exit_[i] >= 0
    return T, exit_


def transfer_matches(a, b, c, T, exit_):
    n = len(T)
    for s in [F(k, 3) + 1 for k in range(n + 4)]:
        M = [[(s if i == k else 0) - T[i][k] for k in range(n)] for i in range(n)]
        x = solve(M, exit_)  # (sI - T)^{-1} k, initial state 0
        target = c * (a * a + b * b) / ((s + c) * ((s + a) ** 2 + b * b))
        if x[0] != target:
            return False
    return True


def check(a, b, c):
    a, b, c = F(a), F(b), F(c)
    if b == 0:
        return 3, True
    n = order_formula(a, b, c)
    T, exit_ = build_T(a, b, c, n)
    return n, transfer_matches(a, b, c, T, exit_)


if __name__ == "__main__":
    cases = [("1", "0", "3", 3), ("2", "0", "2", 3), ("3", "1", "1", 3), ("2", "999/1000", "1", 4),
             ("2", "1", "1", 4), ("2", "1001/1000", "1", 5), ("2", "6/5", "1", 5),
             ("7/4", "3", "1", 13), ("11/10", "1", "1", 32),
             ("5/2", "1/3", "1", None)]
    rows = []
    for a, b, c, expect in cases:
        n, ok = check(a, b, c)
        rows.append({"a": a, "b": b, "c": c, "n_independent": n, "merged_script_n": expect, "transfer_exact": ok})
        print(a, b, c, "n =", n, "merged =", expect, "transfer exact:", ok)
    agree = all(r["transfer_exact"] for r in rows) and all(
        r["n_independent"] == r["merged_script_n"] for r in rows if r["merged_script_n"] is not None)
    print("AGREE" if agree else "DISAGREE")
    out = pathlib.Path(__file__).parent / "startupbros-replication-phase-order.out.json"
    out.write_text(json.dumps({"cases": rows, "agree": agree}, indent=1))
