r"""Independent replication of ARXM-30178 (s66lem, PR #2925): Ruzhansky's
conjecture / dimension questions on essential singularities of complex
affine fibrations (arXiv:0711.0605v1).

Written ONLY from SOLUTION.md (sections 4.5.1-4.5.3, Theorem B, and the
7D-example audit). Uses SymPy as the symbolic engine -- a genuinely
different engine from the author's hand-rolled Fraction polynomial class
in verify.py. No author code is imported or copied.

Notation (SOLUTION.md 4.5.1): n = 2m + r + 2, coordinates
xi = (x, y_1..y_m, z, w_1..w_m, s_1..s_r),
u(xi) = z - sum_j y_j w_j + sum_l s_l^2,
psi_{m,r}(xi) = x * sum_j y_j^2 + u(xi)^2.
Kernel vector v(xi) = (u, 0^m, sum_j y_j^2, y_1..y_m, 0^r).
Claimed: det(H_{-x,-x}) = (-1)^m * 2^(2m+2r+1) * u^(2m+r);
Omega_{n-1} = {u != 0}; Omega_sing = {y = 0, z + sum s_l^2 = 0},
dim Omega_sing = m + r + 1.
"""

from __future__ import annotations

import cmath
import math
import random
from fractions import Fraction

import sympy as sp

CHECKS = []


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


def record(section, detail):
    CHECKS.append((section, detail))


# ---------------------------------------------------------------------------
# Build psi_{m,r} symbolically with SymPy
# ---------------------------------------------------------------------------

def build_psi(m, r):
    n = 2 * m + r + 2
    xs = sp.symbols("x0:%d" % n)
    x = xs[0]
    ys = xs[1:1 + m]
    z = xs[1 + m]
    ws = xs[2 + m:2 + 2 * m]
    ss = xs[2 + 2 * m:2 + 2 * m + r]
    u = z - sum(y * w for y, w in zip(ys, ws)) + sum(s ** 2 for s in ss)
    psi = x * sum(y ** 2 for y in ys) + u ** 2
    y_sq = sum(y ** 2 for y in ys)
    v = [u] + [sp.Integer(0)] * m + [y_sq] + list(ys) + [sp.Integer(0)] * r
    return xs, psi, u, v


def hessian(psi, xs):
    n = len(xs)
    return sp.Matrix([[sp.diff(sp.diff(psi, xs[i]), xs[j]) for j in range(n)]
                      for i in range(n)])


def rand_point(n, rng, lo=-4, hi=4):
    return [Fraction(rng.randint(lo, hi)) for _ in range(n)]


def eval_poly_sympy(expr, xs, pt):
    return sp.Rational(expr.subs(dict(zip(xs, [sp.Rational(p) for p in pt]))))


# ---------------------------------------------------------------------------
# A1: kernel identity H.v = 0 (symbolic) + cofactor determinant formula
#     (exact evaluation at random rational points), NEW (m,r) values
# ---------------------------------------------------------------------------

def check_a1(m, r, rng):
    xs, psi, u, v = build_psi(m, r)
    n = len(xs)
    H = hessian(psi, xs)
    hv = H * sp.Matrix(v)
    require(all(sp.expand(e) == 0 for e in hv),
            f"A1: H*v != 0 symbolically for (m,r)=({m},{r})")
    record("A1", f"({m},{r}) H*v==0 symbolic, n={n}")
    # Cofactor determinant: delete row/col x (index 0); compare against the
    # claimed formula at random rational points with u != 0.
    Hsub = H[1:, 1:]
    for trial in range(3):
        pt = rand_point(n, rng)
        uval = eval_poly_sympy(u, xs, pt)
        if uval == 0:
            continue
        det_val = Hsub.subs(dict(zip(xs, [sp.Rational(p) for p in pt]))).det()
        expected = ((-1) ** m) * (2 ** (2 * m + 2 * r + 1)) * (uval ** (2 * m + r))
        require(det_val == expected,
                f"A1: det formula mismatch ({m},{r}) trial {trial}: "
                f"{det_val} != {expected}")
        record("A1", f"({m},{r}) det formula exact at rational point, "
                     f"u={uval}, det={det_val}")
    # det(H) == 0 follows from H.v = 0 with v a nonzero polynomial vector:
    # check v is not identically zero (evaluate at a point with u != 0).
    pt0 = rand_point(n, rng)
    if eval_poly_sympy(u, xs, pt0) == 0:
        pt0[1 + m] = pt0[1 + m] + 1
    v_pt0 = [eval_poly_sympy(e, xs, pt0) for e in v]
    require(any(val != 0 for val in v_pt0),
            f"A1: kernel vector identically zero for ({m},{r})")
    record("A1", f"({m},{r}) det(H)==0 follows from H*v==0 with v != 0")


# ---------------------------------------------------------------------------
# A2: rank = n-1 on {u != 0}, rank <= n-(m+r) on {u = 0}
# ---------------------------------------------------------------------------

def check_a2(m, r, rng):
    xs, psi, u, v = build_psi(m, r)
    n = len(xs)
    H = hessian(psi, xs)
    # Generic point with u != 0 (fresh random values, not the author's)
    for trial in range(3):
        pt = rand_point(n, rng)
        if eval_poly_sympy(u, xs, pt) == 0:
            continue
        mat = sp.Matrix([[sp.Rational(e.subs(dict(zip(xs, [sp.Rational(p) for p in pt]))))
                          for e in row] for row in H.tolist()])
        require(mat.rank() == n - 1,
                f"A2: rank {mat.rank()} != n-1 at u!=0 point for ({m},{r})")
        record("A2", f"({m},{r}) rank n-1 at u!=0 rational point")
        break
    # Point on {u = 0}: force z = sum y_j w_j - sum s_l^2
    pt = rand_point(n, rng)
    ys = pt[1:1 + m]
    ws = pt[2 + m:2 + 2 * m]
    ss = pt[2 + 2 * m:]
    pt[1 + m] = sum(y * w for y, w in zip(ys, ws)) - sum(s ** 2 for s in ss)
    require(eval_poly_sympy(u, xs, pt) == 0, "A2: constructed point not on u=0")
    mat = sp.Matrix([[sp.Rational(e.subs(dict(zip(xs, [sp.Rational(p) for p in pt]))))
                      for e in row] for row in H.tolist()])
    rk = mat.rank()
    if m + r >= 2:
        # Theorem C1 assumes m+r >= 2 for the rank drop.
        require(rk <= n - (m + r) and rk < n - 1,
                f"A2: rank at u=0 is {rk}, expected <= {n-(m+r)} for ({m},{r})")
        record("A2", f"({m},{r}) rank {rk} <= n-(m+r)={n-(m+r)} at u=0 point")
    else:
        # (1,0): m+r = 1, so the bound is just rk <= n-1 (det(H) = 0).
        require(rk <= n - 1,
                f"A2: rank at u=0 is {rk}, expected <= n-1 for ({m},{r})")
        record("A2", f"({m},{r}) rank {rk} <= n-1 at u=0 point (m+r=1)")


# ---------------------------------------------------------------------------
# A3: global (A2) fiber recovery -- level set is exactly xi + t*v(xi)
# ---------------------------------------------------------------------------

def check_a3(m, r, rng):
    xs, psi, u, v = build_psi(m, r)
    n = len(xs)
    grad = [sp.diff(psi, xi) for xi in xs]
    pt = rand_point(n, rng)
    uval = eval_poly_sympy(u, xs, pt)
    if uval == 0:
        pt[1 + m] = pt[1 + m] + 1  # move off {u = 0}
        uval = eval_poly_sympy(u, xs, pt)
    require(uval != 0, "A3: could not find u!=0 point")
    c = [eval_poly_sympy(g, xs, pt) for g in grad]
    # Recover (Y, S, W, Z) for a fresh X value, following SOLUTION.md proof:
    # U = c_z/2; Y_j = -c_{w_j}/(2u); S_l = c_{s_l}/(4u);
    # W_j = w_j + y_j (X-x)/u; Z = z + (sum y_j^2)(X-x)/u.
    X = pt[0] + Fraction(7, 5) * uval
    t = (X - pt[0]) / uval
    y_rec = [-c[2 + m + j] / (2 * uval) for j in range(m)]
    s_rec = [c[2 + 2 * m + l] / (4 * uval) for l in range(r)]
    w_rec = [pt[2 + m + j] + pt[1 + j] * (X - pt[0]) / uval for j in range(m)]
    y_sq = sum(y * y for y in pt[1:1 + m])
    z_rec = pt[1 + m] + y_sq * (X - pt[0]) / uval
    eta = [X] + y_rec + [z_rec] + w_rec + s_rec
    v_pt = [eval_poly_sympy(e, xs, pt) for e in v]
    eta_line = [pt[i] + t * v_pt[i] for i in range(n)]
    require(eta == eta_line, f"A3: recovered point not on xi + t*v for ({m},{r})")
    grad_eta = [eval_poly_sympy(g, xs, eta) for g in grad]
    require(grad_eta == c, f"A3: grad(eta) != grad(xi) for ({m},{r})")
    record("A3", f"({m},{r}) global (A2): level set = xi + t*v, "
                 f"t={t}, u={uval}")


# ---------------------------------------------------------------------------
# A4: Omega_sing locus + two distinct projective limits (fresh parameters)
# ---------------------------------------------------------------------------

def check_a4(m, r, rng):
    xs, psi, u, v = build_psi(m, r)
    n = len(xs)
    # v(xi) = 0 iff y = 0 and z + sum s^2 = 0: check at fresh points.
    # (a) a point on the locus: v must vanish.
    pt = rand_point(n, rng)
    pt[1:1 + m] = [Fraction(0)] * m
    ss = pt[2 + 2 * m:]
    pt[1 + m] = -sum(s ** 2 for s in ss)
    v_pt = [eval_poly_sympy(e, xs, pt) for e in v]
    require(all(val == 0 for val in v_pt),
            f"A4: v(xi) != 0 on the singular locus for ({m},{r})")
    # (b) a point off the locus (y != 0): v must be nonzero.
    pt2 = rand_point(n, rng)
    pt2[1] = Fraction(3)
    v_pt2 = [eval_poly_sympy(e, xs, pt2) for e in v]
    require(any(val != 0 for val in v_pt2),
            f"A4: v(xi) == 0 off the locus for ({m},{r})")
    record("A4", f"({m},{r}) Omega_sing locus = {{y=0, z+sum s^2=0}}")
    # Two approaches with fresh direction parameters a, c (different from
    # the author's (1,0..) with c = w1+1 / w1+2): use a = (2,1,0..), c1, c2.
    s0 = [Fraction(rng.randint(-3, 3)) for _ in range(r)]
    z0 = -sum(s * s for s in s0)
    w0 = [Fraction(rng.randint(1, 4)) for _ in range(m)]
    x0 = Fraction(rng.randint(1, 5))
    a = [Fraction(2)] + [Fraction(1)] + [Fraction(0)] * (m - 2) if m >= 2 else [Fraction(2)]
    c1 = sum(a[j] * w0[j] for j in range(m)) + Fraction(3)
    c2 = sum(a[j] * w0[j] for j in range(m)) + Fraction(5)
    # Limit of v/eps along approach (a, c): [c - sum a_j w_j, 0, 0, a_1..a_m, 0]
    lim1 = [c1 - sum(a[j] * w0[j] for j in range(m))] + [Fraction(0)] * m + \
           [Fraction(0)] + list(a) + [Fraction(0)] * r
    lim2 = [c2 - sum(a[j] * w0[j] for j in range(m))] + [Fraction(0)] * m + \
           [Fraction(0)] + list(a) + [Fraction(0)] * r
    # Verify by exact 1-variable polynomial substitution (eps variable).
    eps = sp.Symbol("eps")
    for c, lim in ((c1, lim1), (c2, lim2)):
        subs = [sp.Rational(x0)] + [a[j] * eps for j in range(m)] + \
               [sp.Rational(z0) + c * eps] + [sp.Rational(w) for w in w0] + \
               [sp.Rational(s) for s in s0]
        u_eps = sp.expand(u.subs(dict(zip(xs, subs))))
        require(u_eps == eps * (c - sum(a[j] * w0[j] for j in range(m))),
                "A4: u(eps) wrong along approach")
        for i in range(n):
            vi_eps = sp.expand(v[i].subs(dict(zip(xs, subs))))
            require(vi_eps.subs(eps, 0) == 0, "A4: v(eps) constant term nonzero")
            require(sp.diff(vi_eps, eps).subs(eps, 0) == lim[i],
                    f"A4: limit coeff mismatch at coord {i}")
    # Distinct in P^{n-1}: 2x2 minor on coords (0, 1+m+1) nonzero.
    minor = lim1[0] * lim2[2 + m] - lim1[2 + m] * lim2[0]
    require(minor != 0, "A4: two approaches give the same projective limit")
    record("A4", f"({m},{r}) two approaches give distinct limits in P^n-1 "
                 f"(minor {minor}), so kappa not extendible")


# ---------------------------------------------------------------------------
# A5: Theorem B bound, Corollary 1, n=4 rigidity, sharpness construction
# ---------------------------------------------------------------------------

def check_a5():
    # Bound: ceil(n - k + (k-1)/(n-k+1)) <= d <= n-2, for all 2<=n<=60, 1<=k<n.
    for n in range(2, 61):
        for k in range(1, n):
            f = n - k
            lb = Fraction(f) + Fraction(k - 1, f + 1)
            lb_ceil = -(-lb.numerator // lb.denominator)
            if n <= 3 or k <= 2:
                require(lb_ceil > n - 2,
                        f"A5: Corollary 1 fails at n={n}, k={k}")
            else:
                require(lb_ceil <= n - 2,
                        f"A5: bound empty at n={n}, k={k}")
            if n == 4 and k == 3:
                require(lb == Fraction(2) and lb_ceil == 2,
                        "A5: n=4 rigidity fails")
            if k == n - 1 and n >= 4:
                require(lb == Fraction(n, 2), f"A5: k=n-1 formula at n={n}")
                # Sharpness: every d in [ceil(n/2), n-2] realized by
                # psi_{m,0} + a quadratic terms, m = n-1-d, a = 2d-n.
                for d in range(lb_ceil, n - 1):
                    mm = n - 1 - d
                    a = 2 * d - n
                    require(mm >= 1 and a >= 0, f"A5: sharpness params n={n}, d={d}")
                    require(2 * mm + 2 + a == n, "A5: dimension sum")
                    require(2 * mm + 1 + a == k, "A5: rank sum")
                    require(mm + 1 + a == d, "A5: singular dimension sum")
    record("A5", "Theorem B bound + Corollary 1 + n=4 rigidity + k=n-1 "
                 "sharpness for n<=60, all k")
    # Grassmannian inequality derivation: n-1-d <= (n-k)(d-(n-k))
    # iff d >= (n-k) + (k-1)/(n-k+1), checked symbolically over rationals.
    n, k, d = sp.symbols("n k d")
    lhs = n - 1 - d
    rhs = (n - k) * (d - (n - k))
    diff = sp.expand(rhs - lhs)
    # diff = (n-k+1)*d - ((n-k)^2 + n - 1); check the factorization.
    require(sp.expand(diff - ((n - k + 1) * d - ((n - k) ** 2 + n - 1))) == 0,
            "A5: Grassmannian inequality algebra mismatch")
    record("A5", "Grassmannian dimension inequality rearrangement verified "
                 "symbolically")


# ---------------------------------------------------------------------------
# A6: parabolic cylinder obstruction for psi_{1,1} (n=5): no 3D affine space
# ---------------------------------------------------------------------------

def check_a6():
    xs, psi, u, v = build_psi(1, 1)
    # Omega_sing = {x2=0, x3 + x5^2 = 0} (indices 1 and 2,4 in 0-based).
    # Take a general affine line xi0 + t*w inside Omega_sing; coefficients
    # of t^2 and t in (x3 + x5^2) must vanish -> w5 = 0 then w3 = 0, so the
    # direction lies in span(e1, e4): max affine dim <= 2 < 3.
    t = sp.Symbol("t")
    x1, x2, x3, x4, x5 = sp.symbols("a1 a2 a3 a4 a5")
    w1, w2, w3, w4, w5 = sp.symbols("w1 w2 w3 w4 w5")
    expr = (x3 + t * w3) + (x5 + t * w5) ** 2
    c2 = sp.expand(expr).coeff(t, 2)
    require(c2 == w5 ** 2, "A6: t^2 coefficient is not w5^2")
    expr_w5_0 = expr.subs(w5, 0)
    c1 = sp.expand(expr_w5_0).coeff(t, 1)
    require(c1 == w3, "A6: t coefficient with w5=0 is not w3")
    # Hence any affine subspace direction has w2 = 0 (from x2 = 0), w5 = 0,
    # w3 = 0: at most coordinates (x1, x4) free -> dim <= 2.
    record("A6", "psi_{1,1}: Omega_sing={x2=0, x3+x5^2=0} contains no "
                 "3D affine space; every affine subspace has dim <= 2")


# ---------------------------------------------------------------------------
# A7: exponential family psi_{m,r}^exp -- numeric complex checks at fresh points
# ---------------------------------------------------------------------------

def check_a7(m, r, rng):
    n = 2 * m + r + 2
    x = complex(rng.uniform(-2, 2), rng.uniform(-2, 2))
    ys = [complex(rng.uniform(-1, 1), rng.uniform(-1, 1)) for _ in range(m)]
    z = complex(rng.uniform(-2, 2), rng.uniform(-2, 2))
    ws = [complex(rng.uniform(-1, 1), rng.uniform(-1, 1)) for _ in range(m)]
    ss = [complex(rng.uniform(-0.5, 0.5), rng.uniform(-1.2, 1.2)) for _ in range(r)]
    for s in ss:
        require(abs(s.imag) < math.pi / 2, "A7: s outside strip")
        require(cmath.exp(s).real > 0, "A7: Re(exp(s)) <= 0")
    es = [cmath.exp(s) for s in ss]
    u = z - sum(y * w for y, w in zip(ys, ws)) + sum(es)
    require(abs(u) > 0.1, "A7: test point u too close to 0")
    # Hessian of psi^exp = x*sum y^2 + u^2, with du/ds_l = e^{s_l},
    # d^2u/ds_l^2 = e^{s_l}; other second derivatives as in the polynomial case.
    H = [[0j] * n for _ in range(n)]
    du = [0j] * n
    for j in range(m):
        du[1 + j] = -ws[j]
        du[2 + m + j] = -ys[j]
    du[1 + m] = 1.0 + 0j
    for l in range(r):
        du[2 + 2 * m + l] = es[l]
    for i in range(n):
        for j in range(n):
            H[i][j] += 2.0 * du[i] * du[j]
    for j in range(m):
        H[0][1 + j] += 2.0 * ys[j]
        H[1 + j][0] += 2.0 * ys[j]
        H[1 + j][1 + j] += 2.0 * x
        H[1 + j][2 + m + j] += -2.0 * u
        H[2 + m + j][1 + j] += -2.0 * u
    for l in range(r):
        H[2 + 2 * m + l][2 + 2 * m + l] += 2.0 * u * es[l]
    y_sq = sum(y * y for y in ys)
    vv = [u] + [0j] * m + [y_sq] + list(ys) + [0j] * r
    for i in range(n):
        res = sum(H[i][j] * vv[j] for j in range(n))
        require(abs(res) < 1e-9, f"A7: H*v[{i}] = {res} != 0 for ({m},{r})")
    # Cofactor determinant formula: (-1)^m 2^(2m+r+1) u^(2m+r) prod e^{s_l}
    def cdet(mat):
        sz = len(mat)
        a = [list(row) for row in mat]
        det = 1.0 + 0j
        for col in range(sz):
            piv = max(range(col, sz), key=lambda q: abs(a[q][col]))
            if abs(a[piv][col]) < 1e-14:
                return 0j
            if piv != col:
                a[col], a[piv] = a[piv], a[col]
                det = -det
            pv = a[col][col]
            det *= pv
            for q in range(col + 1, sz):
                fac = a[q][col] / pv
                for c in range(col, sz):
                    a[q][c] -= fac * a[col][c]
        return det
    Hsub = [[H[i][j] for j in range(1, n)] for i in range(1, n)]
    det_sub = cdet(Hsub)
    prod_e = 1.0 + 0j
    for e in es:
        prod_e *= e
    expected = ((-1) ** m) * (2 ** (2 * m + r + 1)) * (u ** (2 * m + r)) * prod_e
    rel = abs(det_sub - expected) / max(1.0, abs(expected))
    require(rel < 1e-8, f"A7: exp cofactor det mismatch rel={rel} for ({m},{r})")
    record("A7", f"({m},{r})^exp H*v==0 and det formula (rel err {rel:.2e}) "
                 f"at fresh complex point")


# ---------------------------------------------------------------------------
# A8: Ruzhansky 7D example audit (fresh rational point, SymPy)
# ---------------------------------------------------------------------------

def check_a8(rng):
    # psi7(x,y,z,v,w,s,t) = x*y^2 + s*v^2 + (z - y*w - v*t)^2
    x, y, z, vv, w, s, t = sp.symbols("x y z v w s t")
    xs = [x, y, z, vv, w, s, t]
    u = z - y * w - vv * t
    psi7 = x * y ** 2 + s * vv ** 2 + u ** 2
    grad7 = [sp.diff(psi7, xi) for xi in xs]
    H7 = sp.Matrix([[sp.diff(g, xj) for xj in xs] for g in grad7])
    # Printed vectors (L432-433) must NOT lie in the kernel.
    p1 = [u, 0, 0, y ** 2, y, 0, 0]
    p2 = [0, 0, 0, vv ** 2, 0, u, vv]
    hv1 = H7 * sp.Matrix(p1)
    hv2 = H7 * sp.Matrix(p2)
    require(any(sp.expand(e) != 0 for e in hv1),
            "A8: printed vector 1 unexpectedly in kernel")
    require(any(sp.expand(e) != 0 for e in hv2),
            "A8: printed vector 2 unexpectedly in kernel")
    # Corrected vectors (swap coords 2 and 3, i.e. z and v) ARE in the kernel.
    c1 = [u, 0, y ** 2, 0, y, 0, 0]
    c2 = [0, 0, vv ** 2, 0, 0, u, vv]
    require(all(sp.expand(e) == 0 for e in H7 * sp.Matrix(c1)),
            "A8: corrected vector 1 not in kernel")
    require(all(sp.expand(e) == 0 for e in H7 * sp.Matrix(c2)),
            "A8: corrected vector 2 not in kernel")
    # grad constant on the affine 2-plane xi + a*c1 + b*c2 (symbolic).
    # NOTE: subs must be simultaneous (like the author's Poly.compose);
    # sequential subs would re-substitute inside the direction vectors.
    a, b = sp.symbols("a b")
    plane = [xs[i] + a * c1[i] + b * c2[i] for i in range(7)]
    for i in range(7):
        diff = sp.expand(grad7[i].subs(dict(zip(xs, plane)), simultaneous=True)
                          - grad7[i])
        require(diff == 0, f"A8: grad7[{i}] not constant on 2-plane")
    # Rank 5 at a fresh random rational point.
    pt = [sp.Rational(rng.randint(-5, 5)) for _ in range(7)]
    mat = sp.Matrix([[sp.Rational(e.subs(dict(zip(xs, pt)))) for e in row]
                     for row in H7.tolist()])
    require(mat.rank() == 5, f"A8: rank at fresh point is {mat.rank()}, not 5")
    record("A8", "7D example: printed vectors NOT in kernel (typo confirmed), "
                 "corrected vectors in kernel, grad constant on 2-plane, "
                 f"rank 5 at fresh point {pt}")


# ---------------------------------------------------------------------------
# A9: sharpness for general k via dummy variables (Corollary C2.3)
# ---------------------------------------------------------------------------

def check_a9():
    # Appending b = n-k-1 unused variables raises n and dim Omega_sing by b
    # while k is fixed: realized d range for general k.
    for n in range(5, 41):
        for k in range(5, n):
            b = n - k - 1
            require(b >= 0, "A9: b negative")
            # Base case k = n'-1 with n' = k+1: d in [ceil((k+1)/2), k-1];
            # after b dummies, d in [ceil((k+1)/2)+b, k-1+b] = subset of the
            # Theorem B interval for (n,k).
            f = n - k
            lb = Fraction(f) + Fraction(k - 1, f + 1)
            lb_ceil = -(-lb.numerator // lb.denominator)
            d_min = (k + 1 + 1) // 2 + b
            d_max = k - 1 + b
            require(d_min >= lb_ceil and d_max <= n - 2,
                    f"A9: dummy-variable range outside Theorem B at n={n}, k={k}")
    record("A9", "dummy-variable construction stays inside Theorem B bounds "
                 "for 5<=n<=40, 5<=k<n")


def main():
    rng = random.Random(20261201)
    # New (m,r) values the author's script does not cover, plus overlap cases.
    new_pairs = [(3, 1), (2, 2), (4, 0), (1, 3), (3, 2), (2, 3)]
    overlap_pairs = [(1, 0), (2, 0), (1, 1)]
    for m, r in new_pairs + overlap_pairs:
        check_a1(m, r, rng)
        print(f"[PASS] A1 psi_({m},{r}) kernel + cofactor det + det(H)=0")
    for m, r in new_pairs + overlap_pairs:
        check_a2(m, r, rng)
        print(f"[PASS] A2 psi_({m},{r}) rank n-1 on u!=0, rank drop on u=0")
    for m, r in new_pairs + overlap_pairs:
        check_a3(m, r, rng)
        print(f"[PASS] A3 psi_({m},{r}) global (A2) fiber recovery")
    for m, r in new_pairs + overlap_pairs:
        check_a4(m, r, rng)
        print(f"[PASS] A4 psi_({m},{r}) singular locus + distinct limits")
    check_a5()
    print("[PASS] A5 Theorem B bounds, Corollary 1, n=4 rigidity, sharpness")
    check_a6()
    print("[PASS] A6 parabolic cylinder: no 3D affine space in Omega_sing")
    for m, r in [(1, 1), (2, 1), (1, 2), (2, 3), (3, 1)]:
        check_a7(m, r, rng)
        print(f"[PASS] A7 psi_({m},{r})^exp kernel + det at fresh complex point")
    check_a8(rng)
    print("[PASS] A8 Ruzhansky 7D example audit")
    check_a9()
    print("[PASS] A9 dummy-variable sharpness range")
    print(f"ALL INDEPENDENT CHECKS PASS: {len(CHECKS)} checks "
          f"(A1-A9, SymPy engine, fresh points and new (m,r) values)")


if __name__ == "__main__":
    main()
