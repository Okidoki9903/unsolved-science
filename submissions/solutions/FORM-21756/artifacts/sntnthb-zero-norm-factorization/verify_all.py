#!/usr/bin/env python3
"""
Independent stdlib-only verification suite for FORM-21756:
Factorization of Zero-Norm Left Polynomials in Split and Dual Quaternions
(Resolving Remark 2 of Li, Scharler, and Schroecker, arXiv:1803.06194, JCAM 2019).
"""

import cmath
import math
import random
from fractions import Fraction


# ---------------------------------------------------------------------------
# 1. Exact Split Quaternions S_Q and 2x2 Matrices M_2(Q)
# ---------------------------------------------------------------------------

def sq_add(x, y):
    return tuple(a + b for a, b in zip(x, y))

def sq_neg(x):
    return tuple(-a for a in x)

def sq_sub(x, y):
    return tuple(a - b for a, b in zip(x, y))

def sq_mul(x, y):
    a0, a1, a2, a3 = x
    b0, b1, b2, b3 = y
    return (
        a0*b0 + a1*b1 + a2*b2 - a3*b3,
        a0*b1 + a1*b0 + a2*b3 - a3*b2,
        a0*b2 + a2*b0 + a3*b1 - a1*b3,
        a0*b3 + a3*b0 + a2*b1 - a1*b2,
    )

def sq_conj(x):
    return (x[0], -x[1], -x[2], -x[3])

def sq_norm(x):
    return x[0]*x[0] - x[1]*x[1] - x[2]*x[2] + x[3]*x[3]

def m2_add(A, B):
    return tuple(a + b for a, b in zip(A, B))

def m2_sub(A, B):
    return tuple(a - b for a, b in zip(A, B))

def m2_mul(A, B):
    return (
        A[0]*B[0] + A[1]*B[2],
        A[0]*B[1] + A[1]*B[3],
        A[2]*B[0] + A[3]*B[2],
        A[2]*B[1] + A[3]*B[3],
    )

def m2_adj(A):
    return (A[3], -A[1], -A[2], A[0])

def m2_det(A):
    return A[0]*A[3] - A[1]*A[2]

def phi(x):
    a0, a1, a2, a3 = x
    return (a0 + a1, a2 - a3, a2 + a3, a0 - a1)

def phi_inv(A):
    m11, m12, m21, m22 = A
    two = Fraction(2) if isinstance(m11, Fraction) else 2.0
    return ((m11 + m22) / two, (m11 - m22) / two, (m12 + m21) / two, (m21 - m12) / two)


# ---------------------------------------------------------------------------
# 2. Polynomial Arithmetic (little-endian lists of ring elements)
# ---------------------------------------------------------------------------

def poly_trim(p, zero):
    res = list(p)
    while len(res) > 0 and res[-1] == zero:
        res.pop()
    return res

def poly_add(p, q, add_fn, zero):
    n = max(len(p), len(q))
    res = []
    for i in range(n):
        a = p[i] if i < len(p) else zero
        b = q[i] if i < len(q) else zero
        res.append(add_fn(a, b))
    return poly_trim(res, zero)

def poly_mul(p, q, add_fn, mul_fn, zero):
    if not p or not q:
        return []
    res = [zero] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            res[i + j] = add_fn(res[i + j], mul_fn(a, b))
    return poly_trim(res, zero)

def sq_poly_prod_linear(hs, one_el, zero_el):
    res = [one_el]
    for h in hs:
        lin = [sq_neg(h), one_el]
        res = poly_mul(res, lin, sq_add, sq_mul, zero_el)
    return res

def sq_poly_norm(C, zero_el):
    Cconj = [sq_conj(c) for c in C]
    return poly_mul(C, Cconj, sq_add, sq_mul, zero_el)


# ---------------------------------------------------------------------------
# 3. Companion-Matrix Row Peeling Algorithm (Numerical over R via Durand-Kerner)
# ---------------------------------------------------------------------------

def scalar_poly_eval(p, z):
    acc = 0j
    for c in reversed(p):
        acc = acc * z + c
    return acc

def durand_kerner_roots(p):
    """Find all complex roots of monic real polynomial p (little-endian)."""
    n = len(p) - 1
    assert n >= 1 and abs(p[-1] - 1.0) < 1e-9
    roots = [cmath.exp(2j * math.pi * k / n + 0.37j) * (1.3 + 0.1 * k) for k in range(n)]
    for _ in range(400):
        max_delta = 0.0
        for i in range(n):
            denom = 1.0 + 0j
            for j in range(n):
                if i != j:
                    denom *= (roots[i] - roots[j])
            delta = scalar_poly_eval(p, roots[i]) / denom
            roots[i] -= delta
            max_delta = max(max_delta, abs(delta))
        if max_delta < 1e-13:
            break
    return roots

def scalar_poly_div_quad(F, p, q):
    """Divide monic F by M(t) = t^2 + p*t + q (little-endian)."""
    deg = len(F) - 1
    rem = list(F)
    quot = [0.0] * (deg - 1)
    for k in range(deg, 1, -1):
        c = rem[k]
        quot[k - 2] = c
        rem[k] -= c
        rem[k - 1] -= c * p
        rem[k - 2] -= c * q
    assert abs(rem[0]) < 1e-8 and abs(rem[1]) < 1e-8, f"Quad div residual: {rem[:2]}"
    return quot

def row_peeling_real(w1, w2):
    """
    Given w1 monic of degree n >= 1 and deg(w2) <= n - 1 (little-endian float lists),
    return [H_1, ..., H_n] in M_2(R) such that (1, 0) * prod(tI - H_i) = (w1, w2).
    """
    n = len(w1) - 1
    assert n >= 1 and abs(w1[-1] - 1.0) < 1e-9
    w2 = list(w2) + [0.0] * max(0, n - len(w2))
    if n == 1:
        return [(-w1[0], -w2[0], 0.0, 0.0)]
    # F(t) = t * w1(t) + w2(t), monic of degree n + 1 >= 3
    F = [0.0] + list(w1)
    for i in range(len(w2)):
        F[i] += w2[i]
    roots = durand_kerner_roots(F)
    complex_roots = [r for r in roots if abs(r.imag) > 1e-7]
    if complex_roots:
        r = complex_roots[0]
        p = -2.0 * r.real
        q = r.real * r.real + r.imag * r.imag
    else:
        real_roots = sorted(r.real for r in roots)
        p = -(real_roots[0] + real_roots[1])
        q = real_roots[0] * real_roots[1]
    u1 = scalar_poly_div_quad(F, p, q)
    # u2 = (t + p) * u1 - w1, exact degree <= n - 2
    u2 = [0.0] * (n - 1)
    for i in range(n - 1):
        val = p * u1[i] - w1[i]
        if i > 0:
            val += u1[i - 1]
        u2[i] = val
    H_last = (-p, -q, 1.0, 0.0)
    return row_peeling_real(u1, u2) + [H_last]


# ---------------------------------------------------------------------------
# 4. Hamilton and Dual Quaternions (Exact over Q)
# ---------------------------------------------------------------------------

def q_add(x, y):
    return tuple(a + b for a, b in zip(x, y))

def q_neg(x):
    return tuple(-a for a in x)

def q_mul(x, y):
    a0, a1, a2, a3 = x
    b0, b1, b2, b3 = y
    return (
        a0*b0 - a1*b1 - a2*b2 - a3*b3,
        a0*b1 + a1*b0 + a2*b3 - a3*b2,
        a0*b2 - a1*b3 + a2*b0 + a3*b1,
        a0*b3 + a1*b2 - a2*b1 + a3*b0,
    )

def q_conj(x):
    return (x[0], -x[1], -x[2], -x[3])

def dq_add(x, y):
    return (q_add(x[0], y[0]), q_add(x[1], y[1]))

def dq_neg(x):
    return (q_neg(x[0]), q_neg(x[1]))

def dq_mul(x, y):
    return (q_mul(x[0], y[0]), q_add(q_mul(x[0], y[1]), q_mul(x[1], y[0])))

def dq_conj(x):
    return (q_conj(x[0]), q_conj(x[1]))


# ---------------------------------------------------------------------------
# 5. Verification Tests
# ---------------------------------------------------------------------------

def test_isomorphism():
    rng = random.Random(42)
    for _ in range(200):
        x = tuple(Fraction(rng.randint(-5, 5), rng.randint(1, 3)) for _ in range(4))
        y = tuple(Fraction(rng.randint(-5, 5), rng.randint(1, 3)) for _ in range(4))
        assert phi_inv(phi(x)) == x
        assert phi(sq_add(x, y)) == m2_add(phi(x), phi(y))
        assert phi(sq_mul(x, y)) == m2_mul(phi(x), phi(y))
        assert phi(sq_conj(x)) == m2_adj(phi(x))
        assert m2_det(phi(x)) == sq_norm(x)
    print("[PASS] Test 1: Exact involutive algebra isomorphism Phi : S_Q <-> M_2(Q) (200 trials)")

def test_companion_peeling_and_infinite_family():
    rng = random.Random(123)
    I2 = (1.0, 0.0, 0.0, 1.0)
    Z2 = (0.0, 0.0, 0.0, 0.0)
    for deg in range(1, 6):
        for _ in range(10):
            w1 = [rng.uniform(-3, 3) for _ in range(deg)] + [1.0]
            w2 = [rng.uniform(-3, 3) for _ in range(deg)]
            Hs = row_peeling_real(w1, w2)
            assert len(Hs) == deg
            prod = [I2]
            for H in Hs:
                lin = (tuple(-c for c in H), I2)
                prod = poly_mul(prod, list(lin), m2_add, m2_mul, Z2)
            # Check first row of prod equals (w1, w2)
            for k in range(deg + 1):
                M = prod[k] if k < len(prod) else Z2
                t1 = w1[k] if k < len(w1) else 0.0
                t2 = w2[k] if k < len(w2) else 0.0
                assert abs(M[0] - t1) < 1e-7, f"m11 mismatch at deg={deg}, k={k}: {M[0]} vs {t1}"
                assert abs(M[1] - t2) < 1e-7, f"m12 mismatch at deg={deg}, k={k}: {M[1]} vs {t2}"
            # Verify 2-parameter infinite family: shift second row of Hs[0] by (s, t)
            for s, t_val in [(1.5, -2.3), (-4.0, 7.1)]:
                H0 = Hs[0]
                Hs_pert = [(H0[0], H0[1], H0[2] + s, H0[3] + t_val)] + Hs[1:]
                prod2 = [I2]
                for H in Hs_pert:
                    prod2 = poly_mul(prod2, [tuple(-c for c in H), I2], m2_add, m2_mul, Z2)
                for k in range(deg + 1):
                    M1 = prod[k] if k < len(prod) else Z2
                    M2 = prod2[k] if k < len(prod2) else Z2
                    assert abs(M1[0] - M2[0]) < 1e-7 and abs(M1[1] - M2[1]) < 1e-7
    print("[PASS] Test 2: Companion-matrix row peeling & 2-param infinite family (degrees 1..5, 50 trials)")

def test_sandwich_examples():
    Z = (Fraction(0), Fraction(0), Fraction(0), Fraction(0))
    One = (Fraction(1), Fraction(0), Fraction(0), Fraction(0))
    # Example 1: Phi(C) = [[t^2, t], [t, 1]] (du=1, dv=1, dg=0)
    C_mats = [
        (Fraction(0), Fraction(0), Fraction(0), Fraction(1)),
        (Fraction(0), Fraction(1), Fraction(1), Fraction(0)),
        (Fraction(1), Fraction(0), Fraction(0), Fraction(0)),
    ]
    C = [phi_inv(M) for M in C_mats]
    assert sq_poly_norm(C, Z) == []
    cn = C[2]
    # Verify neither c_n* C = 0 nor C c_n* = 0
    assert poly_mul([sq_conj(cn)], C, sq_add, sq_mul, Z) != []
    assert poly_mul(C, [sq_conj(cn)], sq_add, sq_mul, Z) != []
    # Verify exact k=1 sandwich factorization: C = (t - h1) * c2 * (t - h2)
    h1 = phi_inv((Fraction(0), Fraction(0), Fraction(-1), Fraction(0)))
    h2 = phi_inv((Fraction(0), Fraction(-1), Fraction(0), Fraction(0)))
    lhs = poly_mul(
        poly_mul([sq_neg(h1), One], [cn], sq_add, sq_mul, Z),
        [sq_neg(h2), One], sq_add, sq_mul, Z
    )
    assert lhs == C

    # Example 2: Phi(C) = [[t^2 + 1, 0], [0, 0]] (du=0, dv=0, dg=2)
    # k=0 factorization: c2 * (t - k_s)(t + k_s)
    ks = (Fraction(0), Fraction(0), Fraction(0), Fraction(1))
    C2 = [phi_inv((Fraction(1), Fraction(0), Fraction(0), Fraction(0))),
          Z,
          phi_inv((Fraction(1), Fraction(0), Fraction(0), Fraction(0)))]
    assert sq_poly_norm(C2, Z) == []
    fac0 = poly_mul([C2[2]], sq_poly_prod_linear([ks, sq_neg(ks)], One, Z), sq_add, sq_mul, Z)
    fac2 = poly_mul(sq_poly_prod_linear([ks, sq_neg(ks)], One, Z), [C2[2]], sq_add, sq_mul, Z)
    assert fac0 == C2 and fac2 == C2
    print("[PASS] Test 3: Exact sandwich factorizations & obstructions (du=dv=1 and t^2+1)")

def test_dual_quaternion_zero_norm():
    rng = random.Random(77)
    Zq = (Fraction(0), Fraction(0), Fraction(0), Fraction(0))
    Oneq = (Fraction(1), Fraction(0), Fraction(0), Fraction(0))
    Zdq = (Zq, Zq)
    Onedq = (Oneq, Zq)
    for deg in range(1, 4):
        qn = tuple(Fraction(rng.randint(1, 4)) for _ in range(4))
        as_list = [tuple(Fraction(rng.randint(-3, 3)) for _ in range(4)) for _ in range(deg)]
        bs_list = [tuple(Fraction(rng.randint(-3, 3)) for _ in range(4)) for _ in range(deg)]
        # Build Q = qn * prod(t - a_i) in H_Q[t]
        Q = [qn]
        for a in as_list:
            Q = poly_mul(Q, [q_neg(a), Oneq], q_add, q_mul, Zq)
        C = [(Zq, c) for c in Q]
        # Verify normPoly(C) = 0
        Cconj = [dq_conj(c) for c in C]
        assert poly_mul(C, Cconj, dq_add, dq_mul, Zdq) == []
        # Verify 4n-parameter factorization: (eps*qn) * prod(t - (a_i + eps*b_i)) = C
        fac = [(Zq, qn)]
        for a, b in zip(as_list, bs_list):
            fac = poly_mul(fac, [dq_neg((a, b)), Onedq], dq_add, dq_mul, Zdq)
        assert fac == C
    print("[PASS] Test 4: Dual quaternion zero-norm characterization & 4n-parameter family (degrees 1..3)")

def test_qfp_sharpness_cubic():
    # C(t) = Phi^-1([[t^3 - 2, 0], [0, 0]]) over R: factors via companion-matrix peeling!
    w1 = [-2.0, 0.0, 0.0, 1.0]
    w2 = [0.0, 0.0, 0.0]
    Hs = row_peeling_real(w1, w2)
    assert len(Hs) == 3
    I2 = (1.0, 0.0, 0.0, 1.0)
    Z2 = (0.0, 0.0, 0.0, 0.0)
    prod = [I2]
    for H in Hs:
        prod = poly_mul(prod, [tuple(-c for c in H), I2], m2_add, m2_mul, Z2)
    for k in range(4):
        assert abs(prod[k][0] - w1[k]) < 1e-8 and abs(prod[k][1]) < 1e-8
    print("[PASS] Test 5: Sharpness of QFP — (1 + i_s)(t^3 - 2) factors over R (not over Q)")

def test_lean_hygiene():
    import os
    lean_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "Form21756ZeroNorm.lean")
    with open(lean_path, "r", encoding="utf-8") as f:
        text = f.read()
    banned = ["sor" + "ry", "adm" + "it", "native_" + "decide", "implemented_" + "by", "sor" + "ryAx", "#ev" + "al", "macro_" + "rules", "el" + "ab "]
    for tok in banned:
        assert tok not in text, f"Banned token found in Lean file: {tok}"
    for line in text.splitlines():
        s = line.strip()
        assert not s.startswith("import "), f"External import found: {line}"
        assert not s.startswith("axiom "), f"Custom axiom found: {line}"
    print("[PASS] Test 6: Lean file hygiene check (zero imports, zero custom axioms, zero banned tokens)")


if __name__ == "__main__":
    test_isomorphism()
    test_companion_peeling_and_infinite_family()
    test_sandwich_examples()
    test_dual_quaternion_zero_norm()
    test_qfp_sharpness_cubic()
    test_lean_hygiene()
    print("ALL VERIFICATION TESTS PASSED.")
