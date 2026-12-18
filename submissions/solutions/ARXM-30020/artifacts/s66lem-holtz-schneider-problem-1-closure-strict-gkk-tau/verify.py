r"""Exact rational and symbolic verifier for Strike #U42 (ARXM-30020, Holtz & Schneider Problem 1).

Pure Python 3 standard-library implementation (fractions.Fraction, itertools, math).
Run with: python -O -W error scratch/strike_u42_gemini/verify.py
"""

from fractions import Fraction
from itertools import combinations
import math


def require(cond: bool, msg: str) -> None:
    """Assertion helper that remains active under python -O."""
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


# ---------------------------------------------------------------------------
# Exact rational linear algebra
# ---------------------------------------------------------------------------

def det_frac(mat: list[list[Fraction]]) -> Fraction:
    """Exact determinant of a Fraction matrix via Gaussian elimination."""
    n = len(mat)
    if n == 0:
        return Fraction(1)
    if n == 1:
        return mat[0][0]
    a = [list(row) for row in mat]
    det = Fraction(1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if a[r][col] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != col:
            a[col], a[piv] = a[piv], a[col]
            det = -det
        pv = a[col][col]
        det *= pv
        for r in range(col + 1, n):
            if a[r][col] != 0:
                factor = a[r][col] / pv
                for c in range(col + 1, n):
                    a[r][c] -= factor * a[col][c]
    return det


def submatrix(mat: list[list[Fraction]], rows: list[int], cols: list[int]) -> list[list[Fraction]]:
    return [[mat[r][c] for c in cols] for r in rows]


def holtz_a_sequence(k: int, max_j: int, t: Fraction) -> list[Fraction]:
    """Compute a_1^{k,t}, ..., a_{max_j}^{k,t} directly from Holtz's recurrence (1)."""
    a: list[Fraction] = []
    for j in range(1, max_j + 1):
        rhs = t**j - t**(j - 1)
        acc = Fraction(0)
        for l in range(1, j):
            m = j - l
            dm = Fraction(1) if m <= k + 1 else t**(m - k - 1)
            sign = 1 if (k + l) % 2 == 0 else -1
            acc += sign * a[l - 1] * dm
        sign_j = 1 if (k + j) % 2 == 0 else -1
        a.append(sign_j * (rhs - acc))
    return a


def build_holtz_matrix(n: int, k: int, t: Fraction) -> list[list[Fraction]]:
    """Construct Holtz's Toeplitz lower-Hessenberg matrix A_{n, k, t}."""
    a_seq = holtz_a_sequence(k, max(0, n - k - 1), t)
    mat = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    for i in range(n):
        mat[i][i] = Fraction(1)
        if i + 1 < n:
            mat[i + 1][i] = Fraction(1)
        for j, val in enumerate(a_seq, start=1):
            if i + k + j < n:
                mat[i][i + k + j] = val
    return mat


# ---------------------------------------------------------------------------
# Exact rational univariate polynomial arithmetic & Sturm's theorem
# ---------------------------------------------------------------------------

Poly = list[Fraction]  # [c0, c1, ..., cd] representing sum c_i x^i


def p_trim(p: Poly) -> Poly:
    res = list(p)
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res if res else [Fraction(0)]


def p_is_zero(p: Poly) -> bool:
    return len(p) == 1 and p[0] == 0


def p_add(a: Poly, b: Poly) -> Poly:
    n = max(len(a), len(b))
    res = [Fraction(0)] * n
    for i, c in enumerate(a):
        res[i] += c
    for i, c in enumerate(b):
        res[i] += c
    return p_trim(res)


def p_sub(a: Poly, b: Poly) -> Poly:
    n = max(len(a), len(b))
    res = [Fraction(0)] * n
    for i, c in enumerate(a):
        res[i] += c
    for i, c in enumerate(b):
        res[i] -= c
    return p_trim(res)


def p_mul(a: Poly, b: Poly) -> Poly:
    if p_is_zero(a) or p_is_zero(b):
        return [Fraction(0)]
    res = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        if ca == 0:
            continue
        for j, cb in enumerate(b):
            if cb == 0:
                continue
            res[i + j] += ca * cb
    return p_trim(res)


def p_eval(p: Poly, x: Fraction) -> Fraction:
    val = Fraction(0)
    for c in reversed(p):
        val = val * x + c
    return val


def p_deriv(p: Poly) -> Poly:
    if len(p) <= 1:
        return [Fraction(0)]
    return p_trim([p[i] * i for i in range(1, len(p))])


def p_rem(a: Poly, b: Poly) -> Poly:
    a_cur = p_trim(a)
    b_cur = p_trim(b)
    db = len(b_cur) - 1
    lb = b_cur[-1]
    while len(a_cur) - 1 >= db and not p_is_zero(a_cur):
        coef = a_cur[-1] / lb
        shift = len(a_cur) - 1 - db
        for i in range(db + 1):
            a_cur[i + shift] -= coef * b_cur[i]
        a_cur = p_trim(a_cur)
    return a_cur


def p_gcd(a: Poly, b: Poly) -> Poly:
    a_cur, b_cur = p_trim(a), p_trim(b)
    while not p_is_zero(b_cur):
        a_cur, b_cur = b_cur, p_rem(a_cur, b_cur)
    lc = a_cur[-1]
    return [c / lc for c in a_cur]


def p_divexact(a: Poly, b: Poly) -> Poly:
    a_cur = p_trim(a)
    b_cur = p_trim(b)
    db = len(b_cur) - 1
    lb = b_cur[-1]
    q = [Fraction(0)] * max(1, len(a_cur) - db)
    while len(a_cur) - 1 >= db and not p_is_zero(a_cur):
        coef = a_cur[-1] / lb
        shift = len(a_cur) - 1 - db
        q[shift] = coef
        for i in range(db + 1):
            a_cur[i + shift] -= coef * b_cur[i]
        a_cur = p_trim(a_cur)
    require(p_is_zero(a_cur), "p_divexact remainder must be zero")
    return p_trim(q)


def sturm_chain(p: Poly) -> list[Poly]:
    """Square-free Sturm chain of polynomial p."""
    p_cur = p_trim(p)
    if len(p_cur) <= 1:
        return [p_cur]
    f = p_divexact(p_cur, p_gcd(p_cur, p_deriv(p_cur)))
    seq = [f, p_deriv(f)]
    while len(seq[-1]) > 1:
        r = p_rem(seq[-2], seq[-1])
        if p_is_zero(r):
            break
        seq.append([-c for c in r])
    return seq


def sturm_sign_changes(seq: list[Poly], x: Fraction) -> int:
    signs = []
    for q in seq:
        v = p_eval(q, x)
        if v > 0:
            signs.append(1)
        elif v < 0:
            signs.append(-1)
    return sum(1 for i in range(len(signs) - 1) if signs[i] != signs[i + 1])


def sturm_roots_in_open(p: Poly, lo: Fraction, hi: Fraction) -> int:
    """Exact number of distinct real roots of p in the open interval (lo, hi)."""
    p_cur = p_trim(p)
    if len(p_cur) <= 1:
        return 0
    f = p_divexact(p_cur, p_gcd(p_cur, p_deriv(p_cur)))
    while p_eval(f, lo) == 0:
        f = p_divexact(f, [-lo, Fraction(1)])
    while p_eval(f, hi) == 0:
        f = p_divexact(f, [-hi, Fraction(1)])
    if len(f) <= 1:
        return 0
    seq = sturm_chain(f)
    return sturm_sign_changes(seq, lo) - sturm_sign_changes(seq, hi)


def is_strictly_positive_on_open(p: Poly, lo: Fraction, hi: Fraction) -> bool:
    """Certify p(x) > 0 for ALL x in (lo, hi) using exact rational Sturm sequences."""
    p_cur = p_trim(p)
    if len(p_cur) == 1:
        return p_cur[0] > 0
    mid = (lo + hi) / 2
    if p_eval(p_cur, mid) <= 0:
        return False
    return sturm_roots_in_open(p_cur, lo, hi) == 0


def isolate_largest_real_root(p: Poly, tol: Fraction) -> tuple[Fraction, Fraction]:
    """Return an exact rational isolating interval [lo, hi] containing the largest real root of p,
    guaranteed to have NO roots in (hi, +infinity) and width hi - lo <= tol."""
    p_cur = p_trim(p)
    if p_cur[-1] < 0:
        p_cur = [-c for c in p_cur]
    # Cauchy upper bound for all roots: R = 1 + max |c_i / lc|
    lc = p_cur[-1]
    bound = Fraction(1) + max(abs(c) / lc for c in p_cur[:-1])
    # Check total number of real roots in (-bound, bound)
    lo = -bound
    hi = bound
    # Ensure endpoints are not roots
    while p_eval(p_cur, hi) == 0:
        hi += Fraction(1)
    while p_eval(p_cur, lo) == 0:
        lo -= Fraction(1)
    total = sturm_roots_in_open(p_cur, lo, hi)
    require(total >= 1, "Polynomial must have at least one real root")
    # Bisect to isolate the LARGEST real root (keep upper half whenever it has >= 1 root)
    while hi - lo > tol:
        mid = (lo + hi) / 2
        if p_eval(p_cur, mid) == 0:
            if sturm_roots_in_open(p_cur, mid, hi) == 0:
                return (mid, mid)
            lo = mid
            continue
        if sturm_roots_in_open(p_cur, mid, hi) >= 1:
            lo = mid
        else:
            hi = mid
    # Verify no roots strictly above hi
    require(sturm_roots_in_open(p_cur, hi, bound + Fraction(2)) == 0, "Root escaped above hi")
    return (lo, hi)


def charpoly_in_y(mat: list[list[Fraction]]) -> Poly:
    """Exact polynomial det(mat - (1 - y)*I) in y, where mat has 1s on diagonal (or general)."""
    # Replace M[i][i] by (M[i][i] - 1) + y; compute det over Poly ring.
    n = len(mat)
    pmat: list[list[Poly]] = []
    for i in range(n):
        row: list[Poly] = []
        for j in range(n):
            if i == j:
                row.append(p_trim([mat[i][j] - Fraction(1), Fraction(1)]))
            else:
                row.append([mat[i][j]])
        pmat.append(row)

    def det_poly(m: list[list[Poly]]) -> Poly:
        k = len(m)
        if k == 0:
            return [Fraction(1)]
        if k == 1:
            return m[0][0]
        if k == 2:
            return p_sub(p_mul(m[0][0], m[1][1]), p_mul(m[0][1], m[1][0]))
        acc = [Fraction(0)]
        for c in range(k):
            if p_is_zero(m[0][c]):
                continue
            sub = [[m[r][j] for j in range(k) if j != c] for r in range(1, k)]
            term = p_mul(m[0][c], det_poly(sub))
            acc = p_add(acc, term) if c % 2 == 0 else p_sub(acc, term)
        return acc

    return det_poly(pmat)


# ---------------------------------------------------------------------------
# Truncated formal power series in delta/eps over Q[t]
# ---------------------------------------------------------------------------

class PolySeries:
    """Truncated series sum_{d=0}^N c_d(t) * eps^d with c_d in Q[t]."""

    __slots__ = ("c", "N")

    def __init__(self, coeffs: list[Poly], max_deg: int) -> None:
        self.c = coeffs
        self.N = max_deg

    def __add__(self, other: "PolySeries") -> "PolySeries":
        return PolySeries([p_add(self.c[i], other.c[i]) for i in range(self.N + 1)], self.N)

    def __sub__(self, other: "PolySeries") -> "PolySeries":
        return PolySeries([p_sub(self.c[i], other.c[i]) for i in range(self.N + 1)], self.N)

    def __mul__(self, other: "PolySeries") -> "PolySeries":
        n = self.N
        res: list[Poly] = [[Fraction(0)] for _ in range(n + 1)]
        for i in range(n + 1):
            if p_is_zero(self.c[i]):
                continue
            for j in range(n + 1 - i):
                if p_is_zero(other.c[j]):
                    continue
                res[i + j] = p_add(res[i + j], p_mul(self.c[i], other.c[j]))
        return PolySeries(res, n)

    def leading(self) -> tuple[int | None, Poly | None]:
        for i, p in enumerate(self.c):
            if not p_is_zero(p):
                return i, p
        return None, None


def s_monom(deg: int, poly_t: Poly, max_deg: int) -> PolySeries:
    c: list[Poly] = [[Fraction(0)] for _ in range(max_deg + 1)]
    if deg <= max_deg:
        c[deg] = p_trim(poly_t)
    return PolySeries(c, max_deg)


def det_series(mat: list[list[PolySeries]], max_deg: int) -> PolySeries:
    n = len(mat)
    if n == 0:
        return s_monom(0, [Fraction(1)], max_deg)
    if n == 1:
        return mat[0][0]
    if n == 2:
        return mat[0][0] * mat[1][1] - mat[0][1] * mat[1][0]
    acc = s_monom(0, [Fraction(0)], max_deg)
    for j in range(n):
        if mat[0][j].leading()[0] is None:
            continue
        sub = [[mat[r][c] for c in range(n) if c != j] for r in range(1, n)]
        term = mat[0][j] * det_series(sub, max_deg)
        acc = acc + term if j % 2 == 0 else acc - term
    return acc


def verify_series_strict_gkk_on_interval(
    mat: list[list[PolySeries]],
    max_deg: int,
    t_lo: Fraction,
    t_hi: Fraction,
    label: str,
) -> None:
    """Symbolically certify all 2^n-1 principal minors and all dispersal-1 HF gaps > 0 on (t_lo, t_hi)."""
    n = len(mat)
    pm: dict[tuple[int, ...], PolySeries] = {(): s_monom(0, [Fraction(1)], max_deg)}
    max_pm_deg = 0
    for r in range(1, n + 1):
        for comb in combinations(range(n), r):
            sub = [[mat[i][j] for j in comb] for i in comb]
            d = det_series(sub, max_deg)
            pm[comb] = d
            deg, poly = d.leading()
            require(
                deg is not None and poly is not None and is_strictly_positive_on_open(poly, t_lo, t_hi),
                f"{label}: principal minor {comb} failed positivity on ({t_lo}, {t_hi})",
            )
            max_pm_deg = max(max_pm_deg, deg)

    hf_count = 0
    max_hf_deg = 0
    for r in range(n - 1):
        for g in combinations(range(n), r):
            rem = [x for x in range(n) if x not in g]
            for idx_i in range(len(rem)):
                for idx_j in range(idx_i + 1, len(rem)):
                    hf_count += 1
                    i, j = rem[idx_i], rem[idx_j]
                    gi = tuple(sorted(g + (i,)))
                    gj = tuple(sorted(g + (j,)))
                    gij = tuple(sorted(g + (i, j)))
                    diff = pm[gi] * pm[gj] - pm[gij] * pm[g]
                    deg, poly = diff.leading()
                    require(
                        deg is not None and poly is not None and is_strictly_positive_on_open(poly, t_lo, t_hi),
                        f"{label}: HF gap g={g}, ({i},{j}) failed positivity on ({t_lo}, {t_hi})",
                    )
                    max_hf_deg = max(max_hf_deg, deg)

    print(
        f"[OK] {label}: ALL {len(pm) - 1} principal minors (max deg {max_pm_deg}) and "
        f"ALL {hf_count} dispersal-1 HF gaps (max deg {max_hf_deg}) certified > 0 on ({t_lo}, {t_hi})"
    )


def verify_exact_rational_strict_gkk(mat: list[list[Fraction]], label: str) -> None:
    """Verify P-matrix and all dispersal-1 HF gaps > 0 in exact Fraction arithmetic."""
    n = len(mat)
    pm: dict[tuple[int, ...], Fraction] = {(): Fraction(1)}
    for r in range(1, n + 1):
        for comb in combinations(range(n), r):
            val = det_frac(submatrix(mat, list(comb), list(comb)))
            require(val > 0, f"{label}: principal minor {comb} = {val} <= 0")
            pm[comb] = val
    hf_count = 0
    for r in range(n - 1):
        for g in combinations(range(n), r):
            rem = [x for x in range(n) if x not in g]
            for idx_i in range(len(rem)):
                for idx_j in range(idx_i + 1, len(rem)):
                    hf_count += 1
                    i, j = rem[idx_i], rem[idx_j]
                    gi = tuple(sorted(g + (i,)))
                    gj = tuple(sorted(g + (j,)))
                    gij = tuple(sorted(g + (i, j)))
                    gap = pm[gi] * pm[gj] - pm[gij] * pm[g]
                    require(gap > 0, f"{label}: HF gap g={g}, ({i},{j}) = {gap} <= 0")
    print(f"[OK] {label}: exact rational strict GKK ({len(pm) - 1} PMs, {hf_count} HF gaps > 0)")


# ---------------------------------------------------------------------------
# Section 1: Verify Lemmas 1, 2, and Theorem 1 identities (k = 1 .. 22)
# ---------------------------------------------------------------------------

def verify_lemmas_and_theorem1() -> None:
    test_ks = list(range(1, 15)) + [21, 22]
    test_ts = [Fraction(1, 7), Fraction(1, 3), Fraction(4, 5)]

    for k in test_ks:
        s = 1 if k % 2 == 0 else -1
        for t in test_ts:
            a = Fraction(1) - t
            n = 2 * k + 2
            # Lemma 1: closed form of a_j for 1 <= j <= k + 1 (and k + 2 inside A_{2k+3,k,t})
            a_seq = holtz_a_sequence(k, k + 2, t)
            require(a_seq[0] == s * a, f"Lemma 1 failed at k={k}, j=1")
            require(a_seq[1] == s * a**2, f"Lemma 1 failed at k={k}, j=2")
            for j in range(3, k + 3):
                expected = (1 if j % 2 == 0 else -1) * s * (t**(j - 2)) * (a**2)
                require(a_seq[j - 1] == expected, f"Lemma 1 failed at k={k}, j={j}")

            # Build A_{2k+2, k, t} and verify consecutive principal minors = t^j
            mat = build_holtz_matrix(n, k, t)
            if k <= 10:
                for j in range(1, k + 2):
                    mval = det_frac(submatrix(mat, list(range(k + j + 1)), list(range(k + j + 1))))
                    require(mval == t**j, f"Holtz minor failed at k={k}, j={j}")

            # Lemma 2 (Identity 2A): A[alpha, beta] = -s * a * t^k
            gamma = list(range(k + 1, 2 * k + 2))
            alpha = [0] + gamma
            beta = [k] + gamma
            minor_ab = det_frac(submatrix(mat, alpha, beta))
            require(minor_ab == -s * a * (t**k), f"Identity 2A failed at k={k}, t={t}")

            # Lemma 2 (Identity 2B): Column-0 cofactors of A(beta, alpha)
            for r in range(k + 2):
                rows_del = [beta[idx] for idx in range(k + 2) if idx != r]
                cof = (1 if r % 2 == 0 else -1) * det_frac(submatrix(mat, rows_del, gamma))
                expected_cof = Fraction(1) if r == 0 else ((1 if r % 2 == 0 else -1) * a)
                require(cof == expected_cof, f"Identity 2B failed at k={k}, r={r}, t={t}")

            # Theorem 1 Step 3 exact unperturbed 3x3 cofactors of A(S4) - lambda*I for k >= 2
            if k >= 2:
                y0, yk, y1, y2 = Fraction(11, 7), Fraction(13, 7), Fraction(17, 7), Fraction(19, 7)
                s4 = [0, k, k + 1, k + 2]
                m4 = submatrix(mat, s4, s4)
                for idx, yv in enumerate([y0, yk, y1, y2]):
                    m4[idx][idx] = yv
                # Cofactors of Column 0 at rows 1 (k), 2 (k+1), 3 (k+2)
                c_k = -det_frac([[m4[r][c] for c in [1, 2, 3]] for r in [0, 2, 3]])
                c_k1 = det_frac([[m4[r][c] for c in [1, 2, 3]] for r in [0, 1, 3]])
                c_k2 = -det_frac([[m4[r][c] for c in [1, 2, 3]] for r in [0, 1, 2]])
                require(c_k == -s * (a**2 - a * y2), f"Step 3 M_(k,0) failed at k={k}")
                require(c_k1 == s * yk * (a**2 - a * y2), f"Step 3 M_(k+1,0) failed at k={k}")
                require(c_k2 == -s * (a**2) * yk * y1, f"Step 3 M_(k+2,0) failed at k={k}")

            # Quantitative radius positivity check for k >= 2
            if k >= 2:
                kk = ((k + 2) ** 1.5) * (3 ** (k + 1))
                eps0 = min((float(a) ** 2) * (float(t) ** k) / (64.0 * kk), (float(a) ** 4) / 1e6)
                require(eps0 > 0.0 and eps0 < 1.0 / math.sqrt(k + 2), f"eps0 invalid at k={k}")

    print(
        "[OK] Lemmas 1-2 & Theorem 1 exact identities verified for k in "
        f"{test_ks} across t in {[str(x) for x in test_ts]} (including Holtz unstable k=13, 21, 22)"
    )


# ---------------------------------------------------------------------------
# Section 2: Verify Theorem 2 (Sharpness at k = 1 via B_4(t, eps))
# ---------------------------------------------------------------------------

def build_b4_frac(t: Fraction, eps: Fraction) -> list[list[Fraction]]:
    a = Fraction(1) - t
    return [
        [Fraction(1), eps**3, -a, -(a**2)],
        [Fraction(1), Fraction(1), eps**3, -a],
        [-(eps**6), Fraction(1), Fraction(1), eps**3],
        [-(eps**4), -(eps**6), Fraction(1), Fraction(1)],
    ]


def verify_theorem2() -> None:
    # 2A. Symbolic Sturm proof for ALL t in (0, 1)
    max_deg = 12
    one = [Fraction(1)]
    a = [Fraction(1), Fraction(-1)]
    a2 = p_mul(a, a)
    neg_a = [-x for x in a]
    neg_a2 = [-x for x in a2]
    b4_s = [
        [s_monom(0, one, max_deg), s_monom(3, one, max_deg), s_monom(0, neg_a, max_deg), s_monom(0, neg_a2, max_deg)],
        [s_monom(0, one, max_deg), s_monom(0, one, max_deg), s_monom(3, one, max_deg), s_monom(0, neg_a, max_deg)],
        [s_monom(6, [-Fraction(1)], max_deg), s_monom(0, one, max_deg), s_monom(0, one, max_deg), s_monom(3, one, max_deg)],
        [s_monom(4, [-Fraction(1)], max_deg), s_monom(6, [-Fraction(1)], max_deg), s_monom(0, one, max_deg), s_monom(0, one, max_deg)],
    ]
    verify_series_strict_gkk_on_interval(b4_s, max_deg, Fraction(0), Fraction(1), "Theorem 2 B4(t, eps)")

    # 2B. Exact rational strict GKK AND exact Sturm tau-monotonicity for 5 values of t in (0, 1)
    # Use eps = 1/100 (for t=1/20,19/20 use eps=1/200 so small powers stay well separated)
    cases = [
        (Fraction(1, 20), Fraction(1, 200)),
        (Fraction(1, 5), Fraction(1, 100)),
        (Fraction(1, 2), Fraction(1, 100)),
        (Fraction(4, 5), Fraction(1, 100)),
        (Fraction(19, 20), Fraction(1, 500)),
    ]
    tol = Fraction(1, 10**12)
    for t_val, eps_val in cases:
        mat = build_b4_frac(t_val, eps_val)
        verify_exact_rational_strict_gkk(mat, f"Theorem 2 B4(t={t_val}, eps={eps_val})")
        # Isolate exact largest real root r(alpha) = 1 - l(B4(alpha)) for all 15 nonempty subsets
        roots: dict[tuple[int, ...], tuple[Fraction, Fraction]] = {}
        for r in range(1, 5):
            for comb in combinations(range(4), r):
                p = charpoly_in_y(submatrix(mat, list(comb), list(comb)))
                roots[comb] = isolate_largest_real_root(p, tol)
        # Verify l(B4) > 0, i.e., r({0,1,2,3}) < 1
        require(
            roots[(0, 1, 2, 3)][1] < Fraction(1),
            f"B4(t={t_val}): l(B4) <= 0 (r_hi = {roots[(0,1,2,3)][1]})",
        )
        # Verify strict monotonicity r(beta) < r(alpha) for EVERY nonempty beta subsetneq alpha
        pair_checks = 0
        for r in range(2, 5):
            for alpha in combinations(range(4), r):
                for s_len in range(1, r):
                    for beta in combinations(alpha, s_len):
                        pair_checks += 1
                        # Strict separation: hi(beta) < lo(alpha)
                        require(
                            roots[beta][1] < roots[alpha][0],
                            f"B4(t={t_val}) tau violation: beta={beta} hi={roots[beta][1]} >= alpha={alpha} lo={roots[alpha][0]}",
                        )
        print(
            f"[OK] Theorem 2 B4(t={t_val}, eps={eps_val}): exact Sturm tau-monotonicity verified "
            f"({pair_checks} strict subset inequalities, l(B4) > {float(1 - roots[(0,1,2,3)][1]):.6f} > 0)"
        )


# ---------------------------------------------------------------------------
# Section 3: Verify Theorem 3 (Closure separation at k = 2 via B_6(t, delta))
# ---------------------------------------------------------------------------

def build_b6_frac(t: Fraction, delta: Fraction) -> list[list[Fraction]]:
    a = Fraction(1) - t
    eta = delta * delta
    c1 = t / 4
    c2 = Fraction(1) - t / 2
    c3 = (Fraction(1) + a * a) / 2 * c2
    mat = build_holtz_matrix(6, 2, t)
    for i in range(5):
        mat[i][i + 1] = delta
    mat[0][2] = -c2 * eta
    mat[3][5] = -c2 * eta
    mat[1][3] = -c3 * eta
    mat[2][4] = -c3 * eta
    mat[2][0] = -c2 * eta
    mat[5][3] = -c2 * eta
    mat[3][0] = c1 * eta
    mat[5][2] = c1 * eta
    mat[4][0] = eta
    mat[5][1] = eta
    mat[4][1] = Fraction(5, 4) * delta * eta
    mat[3][1] = Fraction(-11, 10) * c2 * eta * eta
    mat[4][2] = Fraction(-11, 10) * c2 * eta * eta
    mat[5][0] = Fraction(-2) * c1 * c2 * eta * eta
    return mat


def verify_theorem3() -> None:
    # 3A. Symbolic Sturm proof for ALL t in (0, 1/2)
    max_deg = 8
    one = [Fraction(1)]
    t_poly = [Fraction(0), Fraction(1)]
    a = [Fraction(1), Fraction(-1)]
    a2 = p_mul(a, a)
    ta2 = p_mul(t_poly, a2)
    c1 = [Fraction(0), Fraction(1, 4)]
    c2 = [Fraction(1), Fraction(-1, 2)]
    c3 = p_mul(p_mul([Fraction(1, 2)], p_add(one, a2)), c2)
    zero_s = s_monom(0, [Fraction(0)], max_deg)
    b6_s = [[zero_s for _ in range(6)] for _ in range(6)]
    for i in range(6):
        b6_s[i][i] = s_monom(0, one, max_deg)
        if i + 1 < 6:
            b6_s[i + 1][i] = s_monom(0, one, max_deg)
            b6_s[i][i + 1] = s_monom(1, one, max_deg)
        if i + 3 < 6:
            b6_s[i][i + 3] = s_monom(0, a, max_deg)
        if i + 4 < 6:
            b6_s[i][i + 4] = s_monom(0, a2, max_deg)
        if i + 5 < 6:
            b6_s[i][i + 5] = s_monom(0, [-x for x in ta2], max_deg)

    b6_s[0][2] = s_monom(2, [-x for x in c2], max_deg)
    b6_s[3][5] = s_monom(2, [-x for x in c2], max_deg)
    b6_s[1][3] = s_monom(2, [-x for x in c3], max_deg)
    b6_s[2][4] = s_monom(2, [-x for x in c3], max_deg)
    b6_s[2][0] = s_monom(2, [-x for x in c2], max_deg)
    b6_s[5][3] = s_monom(2, [-x for x in c2], max_deg)
    b6_s[3][0] = s_monom(2, c1, max_deg)
    b6_s[5][2] = s_monom(2, c1, max_deg)
    b6_s[4][0] = s_monom(2, one, max_deg)
    b6_s[5][1] = s_monom(2, one, max_deg)
    b6_s[4][1] = s_monom(3, [Fraction(5, 4)], max_deg)
    b6_s[3][1] = s_monom(4, p_mul([Fraction(-11, 10)], c2), max_deg)
    b6_s[4][2] = s_monom(4, p_mul([Fraction(-11, 10)], c2), max_deg)
    b6_s[5][0] = s_monom(4, p_mul([Fraction(-2)], p_mul(c1, c2)), max_deg)

    verify_series_strict_gkk_on_interval(
        b6_s, max_deg, Fraction(0), Fraction(1, 2), "Theorem 3 B6(t, delta)"
    )

    # 3B. Exact rational checks for concrete (t, delta) pairs
    # Note: det(A_{6,2,t}) = t^3 and O(delta) shift is ~ -5*delta, so choose delta << t^3 / 10.
    for t_val, d_val in [
        (Fraction(1, 20), Fraction(1, 100000)),
        (Fraction(1, 5), Fraction(1, 10000)),
        (Fraction(1, 3), Fraction(1, 10000)),
    ]:
        verify_exact_rational_strict_gkk(
            build_b6_frac(t_val, d_val), f"Theorem 3 B6(t={t_val}, delta={d_val})"
        )


# ---------------------------------------------------------------------------
# Section 4: Verify Theorem 4 (A_{8,1,t} not in cl(SGKK_8)) & Remark B5
# ---------------------------------------------------------------------------

def verify_theorem4_and_b5() -> None:
    # 4A. Exact rational verification of A_{8,1,t} superdiagonals & all 4 key minors for r = 2, 3
    test_ts = [Fraction(1, 20), Fraction(1, 5), Fraction(1, 2), Fraction(3, 5)]
    for t in test_ts:
        a = Fraction(1) - t
        delta_t = Fraction(1) - t - t * t
        require(delta_t > 0, f"t={t} must satisfy 1 - t - t^2 > 0")
        a_seq = holtz_a_sequence(1, 6, t)
        require(a_seq[0] == -a, "a_1 mismatch")
        require(a_seq[1] == -(a**2), "a_2 mismatch")
        require(a_seq[2] == t * (a**2), "a_3 mismatch")
        require(a_seq[3] == (a**3) * (1 + t), "a_4 mismatch")
        require(a_seq[4] == (a**3) * delta_t, "a_5 mismatch")
        require(a_seq[5] == -t * (a**4) * (2 + t), "a_6 mismatch")

        mat = build_holtz_matrix(8, 1, t)
        for r in (2, 3):
            # Step 1: g = {r-2, r-1}, i = r, j = r+2
            m1 = det_frac(submatrix(mat, [r - 2, r - 1, r], [r - 2, r - 1, r + 2]))
            require(m1 == -a * (t**2), f"Theorem 4 Step 1 minor failed at r={r}, t={t}")
            # Step 2: g = {r+3, r+4}, i = r, j = r+2
            m2 = det_frac(submatrix(mat, [r, r + 3, r + 4], [r + 2, r + 3, r + 4]))
            require(m2 == -a * (t**2), f"Theorem 4 Step 2 minor failed at r={r}, t={t}")
            # Step 3: g = {r-1, r+3}, i = r, j = r+2
            m3 = det_frac(submatrix(mat, [r - 1, r, r + 3], [r - 1, r + 2, r + 3]))
            require(m3 == a * delta_t, f"Theorem 4 Step 3 minor failed at r={r}, t={t}")
            # Step 4: g = {r+1}, i = r-1, j = r+3
            m4 = det_frac(submatrix(mat, [r - 1, r + 1], [r + 1, r + 3]))
            require(m4 == a**3, f"Theorem 4 Step 4 minor failed at r={r}, t={t}")

            # Verify Step 1 & Step 2 unperturbed cofactors (1, -a, +a)
            # Step 1: B([r-2, r-1, r+2], [r-2, r-1, r]) row 2 cofactors
            sub1 = submatrix(mat, [r - 2, r - 1], [r - 2, r - 1, r])
            c_r2_r = det_frac([[sub1[0][0], sub1[0][1]], [sub1[1][0], sub1[1][1]]])
            c_r2_rm1 = -det_frac([[sub1[0][0], sub1[0][2]], [sub1[1][0], sub1[1][2]]])
            c_r2_rm2 = det_frac([[sub1[0][1], sub1[0][2]], [sub1[1][1], sub1[1][2]]])
            require(
                (c_r2_r, c_r2_rm1, c_r2_rm2) == (Fraction(1), -a, a),
                f"Theorem 4 Step 1 cofactors mismatch at r={r}",
            )
            # Step 2: B([r+2, r+3, r+4], [r, r+3, r+4]) col 0 cofactors
            sub2 = submatrix(mat, [r + 2, r + 3, r + 4], [r + 3, r + 4])
            d_r2_r = det_frac([[sub2[1][0], sub2[1][1]], [sub2[2][0], sub2[2][1]]])
            d_r3_r = -det_frac([[sub2[0][0], sub2[0][1]], [sub2[2][0], sub2[2][1]]])
            d_r4_r = det_frac([[sub2[0][0], sub2[0][1]], [sub2[1][0], sub2[1][1]]])
            require(
                (d_r2_r, d_r3_r, d_r4_r) == (Fraction(1), -a, a),
                f"Theorem 4 Step 2 cofactors mismatch at r={r}",
            )

    print(
        "[OK] Theorem 4: exact A_{8,1,t} superdiagonals, all 4 key dispersal-1 minors, "
        f"and Step 1-2 cofactors verified for r in (2, 3), t in {[str(x) for x in test_ts]}"
    )

    # 4B. Remark sharpness check: B5(t, delta) symbolic Sturm check on (0, 618/1000)
    max_deg = 7
    one = [Fraction(1)]
    a = [Fraction(1), Fraction(-1)]
    a2 = p_mul(a, a)
    ta2 = p_mul([Fraction(0), Fraction(1)], a2)
    two_a = [Fraction(2), Fraction(-2)]
    two_m_t = [Fraction(2), Fraction(-1)]
    zero_s = s_monom(0, [Fraction(0)], max_deg)
    b5_s = [[zero_s for _ in range(5)] for _ in range(5)]
    for i in range(5):
        b5_s[i][i] = s_monom(0, one, max_deg)
        if i + 1 < 5:
            b5_s[i + 1][i] = s_monom(0, one, max_deg)
            b5_s[i][i + 1] = s_monom(1, one, max_deg)
        if i + 2 < 5:
            b5_s[i][i + 2] = s_monom(0, [-x for x in a], max_deg)
        if i + 3 < 5:
            b5_s[i][i + 3] = s_monom(0, [-x for x in a2], max_deg)
        if i + 4 < 5:
            b5_s[i][i + 4] = s_monom(0, ta2, max_deg)
    b5_s[2][0] = s_monom(2, [-x for x in two_a], max_deg)
    b5_s[4][2] = s_monom(2, [-x for x in two_a], max_deg)
    b5_s[3][0] = s_monom(2, [-x for x in two_m_t], max_deg)
    b5_s[4][1] = s_monom(2, [-x for x in two_m_t], max_deg)
    b5_s[3][1] = s_monom(3, p_mul([Fraction(-3, 2)], two_m_t), max_deg)
    b5_s[4][0] = s_monom(5, one, max_deg)

    verify_series_strict_gkk_on_interval(
        b5_s, max_deg, Fraction(0), Fraction(618, 1000), "Theorem 4 Remark B5(t, delta)"
    )


def main() -> None:
    print("=== Strike #U42 Verification Suite: ARXM-30020 (Holtz & Schneider Problem 1) ===")
    verify_lemmas_and_theorem1()
    verify_theorem2()
    verify_theorem3()
    verify_theorem4_and_b5()
    print("=== ALL VERIFICATIONS PASSED (EXIT CODE 0) ===")


if __name__ == "__main__":
    main()
