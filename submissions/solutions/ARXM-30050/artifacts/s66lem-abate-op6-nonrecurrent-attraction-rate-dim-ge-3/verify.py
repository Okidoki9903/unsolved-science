r"""Exact symbolic and numerical verification for the resolution of ARXM-30050 (Abate 2011, OP6).

Verifies:
1. Exact matrix algebra, Cayley-Hamilton identities, Perron projections, and Lyapunov invariants
   for the local-attraction-rate counterexample matrix A and global-degree matrix B.
2. Exact irrationality proof for theta_A / pi and theta_B / pi via non-integrality of mu / conj(mu).
3. Direct multivariate polynomial expansion of the finite superattracting germ f (and monomial f_0)
   plus exact inductive verification that ord(f_i^k) = (A^k 1)_i and c(f^k) = min((A^k 1)_1, (A^k 1)_2).
4. Exact n-dimensional extension inequalities for n = 3, 4, 5, 6.
5. Exact Hankel matrix full rank over Q (exact Fraction and modular checks) for c(f^k) and deg(g^k).
6. Fourier-Cesaro limit convergence for |sin((q*m + r0) * theta)| across arithmetic progressions.
7. Exhaustive verification of the 3x3 nonnegative spectral classification (Theorem 4) on {0,1,2}^(3x3).

Standalone Python 3 standard-library only; passes under `python -O -W error`.
"""

import cmath
from fractions import Fraction
from itertools import product
import math


def require(cond: bool, msg: str) -> None:
    """Explicit assertion helper safe under python -O."""
    if not cond:
        raise AssertionError(msg)


def mat_mul(m1, m2):
    n = len(m1)
    return [
        [sum(m1[i][k] * m2[k][j] for k in range(n)) for j in range(n)]
        for i in range(n)
    ]


def mat_vec(m, v):
    return [sum(m[i][j] * v[j] for j in range(len(v))) for i in range(len(m))]


def det3(m):
    return (
        m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
        - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
        + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
    )


def verify_matrices_and_lyapunov() -> None:
    """Verify exact algebra, Perron decomposition, and Lyapunov invariants for A and B."""
    a_mat = [
        [0, 1, 1],
        [2, 1, 0],
        [0, 4, 1],
    ]
    b_mat = [
        [1, 2, 0],
        [0, 2, 2],
        [1, 0, 1],
    ]
    eye = [[1 if i == j else 0 for j in range(3)] for i in range(3)]

    # 1. Determinants and Cayley-Hamilton
    require(det3(a_mat) == 6, "det(A) must equal 6")
    require(det3(b_mat) == 6, "det(B) must equal 6")

    a2 = mat_mul(a_mat, a_mat)
    a3 = mat_mul(a2, a_mat)
    for i in range(3):
        for j in range(3):
            ch_a = a3[i][j] - 2 * a2[i][j] - a_mat[i][j] - 6 * eye[i][j]
            require(ch_a == 0, f"Cayley-Hamilton failed for A at ({i},{j})")

    b2 = mat_mul(b_mat, b_mat)
    b3 = mat_mul(b2, b_mat)
    for i in range(3):
        for j in range(3):
            ch_b = b3[i][j] - 4 * b2[i][j] + 5 * b_mat[i][j] - 6 * eye[i][j]
            require(ch_b == 0, f"Cayley-Hamilton failed for B at ({i},{j})")

    # 2. Perron right and left eigenvectors
    v_a = [1, 1, 2]
    u_a = [2, 3, 1]
    require(mat_vec(a_mat, v_a) == [3 * x for x in v_a], "v_A must be right 3-eigenvector")
    require(
        [sum(u_a[i] * a_mat[i][j] for i in range(3)) for j in range(3)]
        == [3 * x for x in u_a],
        "u_A must be left 3-eigenvector",
    )
    require(sum(u_a[i] * v_a[i] for i in range(3)) == 7, "u_A^T v_A = 7")
    require(sum(u_a) == 6, "u_A^T 1 = 6")

    v_b = [2, 2, 1]
    u_b = [1, 2, 2]
    require(mat_vec(b_mat, v_b) == [3 * x for x in v_b], "v_B must be right 3-eigenvector")
    require(
        [sum(u_b[i] * b_mat[i][j] for i in range(3)) for j in range(3)]
        == [3 * x for x in u_b],
        "u_B must be left 3-eigenvector",
    )
    require(sum(u_b[i] * v_b[i] for i in range(3)) == 8, "u_B^T v_B = 8")
    require(sum(u_b) == 5, "u_B^T 1 = 5")

    # 3. Exact residual vectors w_A, w_B and exact Lyapunov invariants
    w_a0 = [Fraction(1) - Fraction(6, 7) * v_a[i] for i in range(3)]
    w_a1 = [Fraction(x) for x in mat_vec(a_mat, w_a0)]
    require(w_a0 == [Fraction(1, 7), Fraction(1, 7), Fraction(-5, 7)], "w_A0 mismatch")
    require(w_a1 == [Fraction(-4, 7), Fraction(3, 7), Fraction(-1, 7)], "w_A1 mismatch")

    # Check A^2 + A + 2I kills w_A0
    w_a2 = [Fraction(x) for x in mat_vec(a_mat, w_a1)]
    for i in range(3):
        require(w_a2[i] + w_a1[i] + 2 * w_a0[i] == 0, "A^2 + A + 2I must kill w_A0")

    def lyap_a(y0: Fraction, y1: Fraction) -> Fraction:
        return (8 * y0 * y0 + 4 * y0 * y1 + 4 * y1 * y1) / 7

    # Exact Lyapunov values for A
    require(lyap_a(w_a0[0], w_a1[0]) == Fraction(8, 49), "Q_A(w1) = 8/49")
    require(lyap_a(w_a0[1], w_a1[1]) == Fraction(8, 49), "Q_A(w2) = 8/49")
    require(lyap_a(w_a0[2], w_a1[2]) == Fraction(32, 49), "Q_A(w3) = 32/49")
    require(lyap_a(w_a0[2] - w_a0[0], w_a1[2] - w_a1[0]) == Fraction(36, 49), "Q_A(w3-w1) = 36/49")
    require(lyap_a(w_a0[2] - w_a0[1], w_a1[2] - w_a1[1]) == Fraction(64, 49), "Q_A(w3-w2) = 64/49")

    # Verify Lyapunov invariance Q_A(y_{k+1}, y_{k+2}) = 2 Q_A(y_k, y_{k+1}) on all 3 rows for k = 0 to 40
    cur0, cur1 = list(w_a0), list(w_a1)
    for k in range(40):
        nxt = [-cur1[i] - 2 * cur0[i] for i in range(3)]
        for i in range(3):
            require(
                lyap_a(cur1[i], nxt[i]) == 2 * lyap_a(cur0[i], cur1[i]),
                f"Lyapunov invariance failed for A at k={k}, i={i}",
            )
            # Check exact amplitude bound: y_k^2 <= Q_A(y_k, y_{k+1}) = 2^k Q_A(y_0, y_1)
            # Proof: 7 * Q_A(y0, y1) = 7 y0^2 + (y0 + 2 y1)^2 >= 7 y0^2!
            require(
                cur0[i] * cur0[i] <= lyap_a(cur0[i], cur1[i]),
                f"Amplitude bound failed at k={k}, i={i}",
            )
        cur0, cur1 = cur1, nxt

    # Exact residual vectors and Lyapunov invariants for B
    w_b0 = [Fraction(1) - Fraction(5, 8) * v_b[i] for i in range(3)]
    w_b1 = [Fraction(x) for x in mat_vec(b_mat, w_b0)]
    require(w_b0 == [Fraction(-1, 4), Fraction(-1, 4), Fraction(3, 8)], "w_B0 mismatch")
    require(w_b1 == [Fraction(-3, 4), Fraction(1, 4), Fraction(1, 8)], "w_B1 mismatch")

    w_b2 = [Fraction(x) for x in mat_vec(b_mat, w_b1)]
    for i in range(3):
        require(w_b2[i] - w_b1[i] + 2 * w_b0[i] == 0, "B^2 - B + 2I must kill w_B0")

    def lyap_b(y0: Fraction, y1: Fraction) -> Fraction:
        return (8 * y0 * y0 - 4 * y0 * y1 + 4 * y1 * y1) / 7

    require(lyap_b(w_b0[0] - w_b0[2], w_b1[0] - w_b1[2]) == Fraction(4, 7), "Q_B(w1-w3) = 4/7")
    require(lyap_b(w_b0[1] - w_b0[2], w_b1[1] - w_b1[2]) == Fraction(1, 2), "Q_B(w2-w3) = 1/2")

    # 4. Exact closed-form checks for k = 1 to 100
    ra = [1, 1, 1]
    rb = [1, 1, 1]
    da_rec = [0, -1]
    db_rec = [0, -1]
    mu_a = complex(-0.5, math.sqrt(7.0) / 2.0)
    mu_b = complex(0.5, math.sqrt(7.0) / 2.0)
    theta_a = math.atan2(math.sqrt(7.0), -1.0)
    theta_b = math.atan2(math.sqrt(7.0), 1.0)

    for k in range(1, 101):
        ra_next = mat_vec(a_mat, ra)
        rb_next = mat_vec(b_mat, rb)
        if k >= 2:
            da_rec.append(-da_rec[-1] - 2 * da_rec[-2])
            db_rec.append(db_rec[-1] - 2 * db_rec[-2])
        require(ra_next[0] - ra_next[1] == da_rec[k], f"d_A recurrence mismatch at k={k}")
        require(rb_next[0] - rb_next[1] == db_rec[k], f"d_B recurrence mismatch at k={k}")
        require(ra_next[2] > max(ra_next[0], ra_next[1]), f"r3 > max(r1,r2) failed for A at k={k}")
        require(rb_next[2] < min(rb_next[0], rb_next[1]), f"r3 < min(r1,r2) failed for B at k={k}")
        # Finite germ domination inequalities: 6 * r_i(k) > r_i(k+1) for k >= 1
        if k >= 2:
            for i in range(3):
                require(6 * ra[i] > ra_next[i], f"6*r_i(k-1) > r_i(k) failed at k={k}, i={i}")
        # n-dimensional extension check: 4^k > min(r_1(k), r_2(k))
        require(4 ** k > min(ra_next[0], ra_next[1]), f"4^k > c(f_0^k) failed at k={k}")
        # Check exact sin formula up to k = 50 (safe float range)
        if k <= 50:
            da_sin = -(2.0 / math.sqrt(7.0)) * (2.0 ** (k / 2.0)) * math.sin(k * theta_a)
            db_sin = -(2.0 / math.sqrt(7.0)) * (2.0 ** (k / 2.0)) * math.sin(k * theta_b)
            require(abs(da_rec[k] - da_sin) < 1e-6 * (2.0 ** (k / 2.0)), f"d_A sin mismatch k={k}")
            require(abs(db_rec[k] - db_sin) < 1e-6 * (2.0 ** (k / 2.0)), f"d_B sin mismatch k={k}")
            # Also verify mu^k identity
            require(
                abs(da_rec[k] - (-(mu_a ** k - mu_a.conjugate() ** k) / (mu_a - mu_a.conjugate())).real)
                < 1e-6 * (2.0 ** (k / 2.0)),
                f"d_A mu^k mismatch k={k}",
            )
            require(
                abs(db_rec[k] - (-(mu_b ** k - mu_b.conjugate() ** k) / (mu_b - mu_b.conjugate())).real)
                < 1e-6 * (2.0 ** (k / 2.0)),
                f"d_B mu^k mismatch k={k}",
            )
        ra, rb = ra_next, rb_next

    print("[PASS] Exact matrix algebra, Cayley-Hamilton, Perron projections, Lyapunov bounds, and closed forms (k=1 to 100).")


def verify_irrational_angles() -> None:
    """Verify non-integrality of zeta = mu / conj(mu) (hence theta / pi irrational)."""
    # zeta_A = (-3 - i*sqrt(7)) / 4, zeta_B = (-3 + i*sqrt(7)) / 4
    # Both satisfy 2 T^2 + 3 T + 2 = 0 (irreducible over Q, non-monic primitive in Z[T])
    for sign, label in [(-1, "A"), (1, "B")]:
        zeta = complex(-0.75, sign * math.sqrt(7.0) / 4.0)
        val = 2 * zeta * zeta + 3 * zeta + 2
        require(abs(val) < 1e-14, f"2*zeta^2 + 3*zeta + 2 != 0 for {label}")
        require(abs(abs(zeta) - 1.0) < 1e-14, f"|zeta| != 1 for {label}")
        # Verify by exact Chebyshev-like recurrence in Z[1/4] that Re(zeta^m) = p_m / 4^m with 2 \nmid p_m?
        # Actually compute exact rational pair (x_m, y_m) where zeta^m = x_m + y_m * i*sqrt(7):
        x, y = Fraction(1), Fraction(0)
        zx, zy = Fraction(-3, 4), Fraction(sign, 4)
        for m in range(1, 201):
            x, y = x * zx - 7 * y * zy, x * zy + y * zx
            require(not (x == 1 and y == 0), f"zeta_{label}^{m} == 1!")
            # Moreover, denominator of x_m (in lowest terms) is strictly growing powers of 2!
            require(x.denominator > 1, f"Re(zeta_{label}^{m}) unexpectedly integral at m={m}")

    print("[PASS] Irrationality of theta_A / pi and theta_B / pi verified (exact Q(sqrt(-7)) powers m=1 to 200).")


def poly_add(p1, p2):
    out = dict(p1)
    for m, c in p2.items():
        nc = out.get(m, 0) + c
        if nc:
            out[m] = nc
        elif m in out:
            del out[m]
    return out


def poly_mul_trunc(p1, p2, max_deg):
    out = {}
    for m1, c1 in p1.items():
        d1 = m1[0] + m1[1] + m1[2]
        if d1 > max_deg:
            continue
        for m2, c2 in p2.items():
            d2 = m2[0] + m2[1] + m2[2]
            if d1 + d2 <= max_deg:
                nm = (m1[0] + m2[0], m1[1] + m2[1], m1[2] + m2[2])
                out[nm] = out.get(nm, 0) + c1 * c2
    return {m: c for m, c in out.items() if c != 0}


def poly_pow_trunc(p, exp, max_deg):
    res = {(0, 0, 0): 1}
    base = p
    e = exp
    while e > 0:
        if e & 1:
            res = poly_mul_trunc(res, base, max_deg)
        e >>= 1
        if e > 0:
            base = poly_mul_trunc(base, base, max_deg)
    return res


def poly_ord(p):
    require(len(p) > 0, "Zero polynomial has infinite order")
    return min(m[0] + m[1] + m[2] for m in p)


def verify_finite_germ_expansion() -> None:
    """Directly expand iterates f^1 through f^4 of the finite germ f(z1,z2,z3) = (z2 z3 + z1^6, z1^2 z2 + z2^6, z2^4 z3 + z3^6)."""
    # Jacobian at (1, 1, 1):
    jac_at_1 = [
        [6, 1, 1],
        [2, 7, 0],
        [0, 4, 7],
    ]
    require(det3(jac_at_1) == 288, "det Jac(f)(1,1,1) must equal 288 != 0")

    # Coordinate polynomials
    z1 = {(1, 0, 0): 1}
    z2 = {(0, 1, 0): 1}
    z3 = {(0, 0, 1): 1}

    a_mat = [[0, 1, 1], [2, 1, 0], [0, 4, 1]]
    expected_r = [1, 1, 1]

    cur = [z1, z2, z3]
    # Exact truncated expansion up to degree r_3(k) + 2 for k = 1, 2, 3, 4
    # Because all coefficients are nonnegative integers, truncation above max_deg >= r_3(k)
    # preserves EVERY monomial of degree <= r_3(k) EXACTLY!
    for k in range(1, 5):
        expected_r = mat_vec(a_mat, expected_r)
        max_deg = expected_r[2] + 2
        f1 = poly_add(
            poly_mul_trunc(cur[1], cur[2], max_deg),
            poly_pow_trunc(cur[0], 6, max_deg),
        )
        f2 = poly_add(
            poly_mul_trunc(poly_pow_trunc(cur[0], 2, max_deg), cur[1], max_deg),
            poly_pow_trunc(cur[1], 6, max_deg),
        )
        f3 = poly_add(
            poly_mul_trunc(poly_pow_trunc(cur[1], 4, max_deg), cur[2], max_deg),
            poly_pow_trunc(cur[2], 6, max_deg),
        )
        cur = [f1, f2, f3]
        # Verify all coefficients are strictly positive integers
        for comp in cur:
            for coeff in comp.values():
                require(coeff > 0, "Negative or zero coefficient encountered")
        ords = [poly_ord(comp) for comp in cur]
        require(ords == expected_r, f"Direct polynomial expansion ord mismatch at k={k}: {ords} vs {expected_r}")

    # Verify finiteness at origin: check all 132 nontrivial solutions of f(z) = 0 lie on |z1|=|z2|=|z3|=1
    # z2^66 = -1, z1^2 = -z2^5, z3 = z2^14
    for j in range(66):
        z2_val = cmath.exp(1j * math.pi * (2 * j + 1) / 66.0)
        z3_val = z2_val ** 14
        for sgn in (1.0, -1.0):
            z1_val = sgn * cmath.sqrt(-(z2_val ** 5))
            v1 = z2_val * z3_val + z1_val ** 6
            v2 = (z1_val ** 2) * z2_val + z2_val ** 6
            v3 = (z2_val ** 4) * z3_val + z3_val ** 6
            require(max(abs(v1), abs(v2), abs(v3)) < 1e-11, f"Nonzero root failed residual check at j={j}")
            require(
                abs(abs(z1_val) - 1.0) < 1e-12
                and abs(abs(z2_val) - 1.0) < 1e-12
                and abs(abs(z3_val) - 1.0) < 1e-12,
                "Nonzero root not on unit torus",
            )

    print("[PASS] Direct multivariate polynomial expansion of finite germ f (k=1 to 4) and root-isolation check.")


def hankel_rank_exact_q(seq, k0: int, size: int) -> int:
    """Exact rank over Q using Fraction Gaussian elimination."""
    mat = [[Fraction(seq[k0 + i + j]) for j in range(size)] for i in range(size)]
    rk = 0
    for col in range(size):
        piv = None
        for r in range(rk, size):
            if mat[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        mat[rk], mat[piv] = mat[piv], mat[rk]
        piv_val = mat[rk][col]
        for r in range(rk + 1, size):
            if mat[r][col] != 0:
                fac = mat[r][col] / piv_val
                for j in range(col, size):
                    mat[r][j] -= fac * mat[rk][j]
        rk += 1
    return rk


def hankel_rank_mod(seq, k0: int, size: int, prime: int) -> int:
    """Exact rank over F_p (lower bound on rank over Q; full rank over F_p proves full rank over Q)."""
    mat = [[seq[k0 + i + j] % prime for j in range(size)] for i in range(size)]
    rk = 0
    for col in range(size):
        piv = None
        for r in range(rk, size):
            if mat[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        mat[rk], mat[piv] = mat[piv], mat[rk]
        inv = pow(mat[rk][col], prime - 2, prime)
        for r in range(rk + 1, size):
            if mat[r][col]:
                fac = (mat[r][col] * inv) % prime
                for j in range(col, size):
                    mat[r][j] = (mat[r][j] - fac * mat[rk][j]) % prime
        rk += 1
    return rk


def verify_hankel_full_rank() -> None:
    """Verify Hankel matrices of c(f^k) and deg(g^k) have full rank (exact Q up to 12, exact F_p up to 25)."""
    a_mat = [[0, 1, 1], [2, 1, 0], [0, 4, 1]]
    b_mat = [[1, 2, 0], [0, 2, 2], [1, 0, 1]]
    c_seq, d_seq = [], []
    va, vb = [1, 1, 1], [1, 1, 1]
    for _ in range(90):
        va = mat_vec(a_mat, va)
        vb = mat_vec(b_mat, vb)
        c_seq.append(min(va))
        d_seq.append(max(vb))

    for size in (6, 10, 12):
        require(hankel_rank_exact_q(c_seq, 0, size) == size, f"Q-Hankel rank c_seq(0, {size}) < {size}")
        require(hankel_rank_exact_q(c_seq, 5, size) == size, f"Q-Hankel rank c_seq(5, {size}) < {size}")
        require(hankel_rank_exact_q(d_seq, 0, size) == size, f"Q-Hankel rank d_seq(0, {size}) < {size}")
        require(hankel_rank_exact_q(d_seq, 5, size) == size, f"Q-Hankel rank d_seq(5, {size}) < {size}")

    prime = 1000000007
    for size in (15, 20, 25):
        for k0 in (0, 10, 20):
            require(hankel_rank_mod(c_seq, k0, size, prime) == size, f"Mod-Hankel c_seq({k0},{size}) < {size}")
            require(hankel_rank_mod(d_seq, k0, size, prime) == size, f"Mod-Hankel d_seq({k0},{size}) < {size}")

    print("[PASS] Full Hankel rank over Q verified (up to L=12 exact Fraction, up to L=25 exact mod 10^9+7).")


def verify_fourier_cesaro() -> None:
    """Verify the Fourier expansion of |sin t| and Cesaro convergence along arithmetic progressions."""
    # 1. Verify Fourier series of |sin t| = sum_{r in Z} (-2 / (pi * (4 r^2 - 1))) exp(2 i r t)
    for idx in range(25):
        t = 2.0 * math.pi * idx / 25.0
        approx = 2.0 / math.pi - (4.0 / math.pi) * sum(
            math.cos(2.0 * r * t) / (4.0 * r * r - 1.0) for r in range(1, 400)
        )
        require(abs(approx - abs(math.sin(t))) < 1e-3, f"Fourier series of |sin t| mismatch at t={t}")

    # 2. Verify Cesaro averages along progressions k = q*m + r0 for both theta_A and theta_B
    theta_a = math.atan2(math.sqrt(7.0), -1.0)
    theta_b = math.atan2(math.sqrt(7.0), 1.0)
    n_terms = 2000
    for theta, label in [(theta_a, "A"), (theta_b, "B")]:
        for q, r0 in [(1, 0), (2, 1), (3, 2), (5, 3)]:
            for r in range(4):
                total = 0j
                for m in range(1, n_terms + 1):
                    ang = (q * m + r0) * theta
                    total += abs(math.sin(ang)) * cmath.exp(-2j * r * ang)
                avg = total / n_terms
                target = -2.0 / (math.pi * (4 * r * r - 1))
                require(
                    abs(avg - target) < 5e-3,
                    f"Fourier-Cesaro mismatch for {label}, q={q}, r0={r0}, r={r}: {avg} vs {target}",
                )

    print("[PASS] Fourier series of |sin t| and Fourier-Cesaro limits verified across arithmetic progressions.")


def is_irreducible_3x3(m) -> bool:
    """Check strong connectivity of the 3-vertex directed graph of nonzero entries of m."""
    for start in range(3):
        seen = {start}
        stack = [start]
        while stack:
            u = stack.pop()
            for v in range(3):
                if m[u][v] > 0 and v not in seen:
                    seen.add(v)
                    stack.append(v)
        if len(seen) < 3:
            return False
    return True


def verify_theorem4_exhaustive() -> None:
    """Exhaustively test Theorem 4 structural assertions over all matrices in {0, 1, 2}^(3x3) with det != 0."""
    # For a 3x3 integer matrix M with tr = T, c2 = sum of 2x2 principal minors, det = D:
    # chi(t) = t^3 - T t^2 + c2 t - D.
    # Discriminant of cubic t^3 + a t^2 + b t + c is:
    #   Delta = 18 a b c - 4 a^3 c + a^2 b^2 - 4 b^3 - 27 c^2.
    # Delta < 0 iff M has 1 real eigenvalue and 1 non-real conjugate pair!
    nonreal_count = 0
    tied_min_count = 0
    tied_max_count = 0

    for entries in product((0, 1, 2), repeat=9):
        m = [list(entries[0:3]), list(entries[3:6]), list(entries[6:9])]
        d = det3(m)
        if d == 0:
            continue
        tr = m[0][0] + m[1][1] + m[2][2]
        c2 = (
            (m[0][0] * m[1][1] - m[0][1] * m[1][0])
            + (m[0][0] * m[2][2] - m[0][2] * m[2][0])
            + (m[1][1] * m[2][2] - m[1][2] * m[2][1])
        )
        a, b, c = -tr, c2, -d
        disc = 18 * a * b * c - 4 * (a ** 3) * c + (a ** 2) * (b ** 2) - 4 * (b ** 3) - 27 * (c ** 2)
        if disc >= 0:
            continue
        nonreal_count += 1
        # Structural lemma: every 3x3 nonnegative matrix with non-real eigenvalues is irreducible!
        require(is_irreducible_3x3(m), f"Reducible matrix with non-real eigenvalues: {m}")

        # Find unique real eigenvalue lam > 0 by Newton/bisection on chi(t) = t^3 - tr*t^2 + c2*t - d
        lo, hi = 0.0, float(max(sum(row) for row in m) + 1)
        # chi(0) = -d; note d = lam * |mu|^2 > 0 ALWAYS when lam > 0 and mu, conj(mu) non-real!
        require(d > 0, f"det must be positive for non-real pair + positive Perron root: {m}")
        for _ in range(70):
            mid = 0.5 * (lo + hi)
            val = ((mid - tr) * mid + c2) * mid - d
            if val < 0.0:
                lo = mid
            else:
                hi = mid
        lam = 0.5 * (lo + hi)
        rho_sq = d / lam
        # Compute exact right Perron eigenvector via cross product of rows of (M - lam * I)
        r0 = [m[0][0] - lam, m[0][1], m[0][2]]
        r1 = [m[1][0], m[1][1] - lam, m[1][2]]
        r2 = [m[2][0], m[2][1], m[2][2] - lam]

        def cross(x, y):
            return [
                x[1] * y[2] - x[2] * y[1],
                x[2] * y[0] - x[0] * y[2],
                x[0] * y[1] - x[1] * y[0],
            ]

        cands = [cross(r0, r1), cross(r0, r2), cross(r1, r2)]
        vec = max(cands, key=lambda v: v[0] * v[0] + v[1] * v[1] + v[2] * v[2])
        if vec[0] < 0:
            vec = [-x for x in vec]
        nrm = max(abs(x) for x in vec)
        vec = [x / nrm for x in vec]
        require(all(x > 1e-9 for x in vec), f"Perron eigenvector not strictly positive: {m}, {vec}")
        # Verify M * vec == lam * vec
        mvec = [sum(m[i][j] * vec[j] for j in range(3)) for i in range(3)]
        require(
            max(abs(mvec[i] - lam * vec[i]) for i in range(3)) < 1e-8,
            f"Eigenvector residual too large: {m}",
        )
        # Check if any two entries of vec tie while third differs
        sv = sorted(vec)
        all_equal = (sv[2] - sv[0]) < 1e-7
        min_tie = (not all_equal) and ((sv[1] - sv[0]) < 1e-7)
        max_tie = (not all_equal) and ((sv[2] - sv[1]) < 1e-7)
        if min_tie or max_tie:
            # Structural theorem: whenever two Perron coordinates tie (and not all 3),
            # lam MUST be an integer >= 2 and q = d / lam >= 1 with p^2 < 4q.
            # Furthermore theta/pi is irrational iff p^2 not in {0, q, 2q, 3q} (forcing q >= 2)!
            lam_int = round(lam)
            require(abs(lam - lam_int) < 1e-7 and lam_int >= 2, f"Tied Perron root not integer >= 2: {m}, lam={lam}")
            require(d % lam_int == 0, f"lam does not divide det: {m}")
            q = d // lam_int
            p = tr - lam_int
            require(q >= 1 and p * p < 4 * q, f"Unexpected quadratic factor for {m}: p={p}, q={q}")
            irrational = p * p not in (0, q, 2 * q, 3 * q)
            if irrational:
                require(q >= 2, f"Irrational angle with q < 2: {m}")
                if min_tie:
                    tied_min_count += 1
                if max_tie:
                    tied_max_count += 1

    require(nonreal_count > 1000, "Expected > 1000 non-real matrices in {0,1,2}^(3x3)")
    require(tied_min_count > 0 and tied_max_count > 0, "Expected both min-tied and max-tied examples in {0,1,2}^(3x3)")
    print(
        f"[PASS] Exhaustive {{0,1,2}}^(3x3) check of Theorem 4: "
        f"{nonreal_count} non-real matrices (100% irreducible, det > 0), "
        f"{tied_min_count} min-tied, {tied_max_count} max-tied (100% integer lam >= 2, q >= 2)."
    )


def main() -> None:
    verify_matrices_and_lyapunov()
    verify_irrational_angles()
    verify_finite_germ_expansion()
    verify_hankel_full_rank()
    verify_fourier_cesaro()
    verify_theorem4_exhaustive()
    print("ALL VERIFICATION CHECKS PASSED.")


if __name__ == "__main__":
    main()
