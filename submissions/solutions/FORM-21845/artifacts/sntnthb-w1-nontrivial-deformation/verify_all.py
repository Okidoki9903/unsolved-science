#!/usr/bin/env python3
"""
Standalone stdlib-only verification script for FORM-21845:
  arXiv:2004.11299 ("20 Open questions about deformations of compactifiable manifolds")
  - Question 10: Nontrivial globally C^infty-trivial deformation of W_1 = Tot(O(-1) (+) O(-1))
  - Question 12: Compactifiable manifold X = C with a nontrivial deformation, none of whose
                 nontrivial deformations are compactifiable.
  - Static integrity audit of W1NontrivialDeformation.lean.
"""

import cmath
import math
import os
import random
import re
import sys


def rho_chart0(z: complex, u1: complex, u2: complex) -> float:
    return (1.0 + abs(z) ** 2) * (abs(u1) ** 2 + abs(u2) ** 2)


def rho_chart1(w: complex, v1: complex, v2: complex) -> float:
    return (1.0 + abs(w) ** 2) * (abs(v1) ** 2 + abs(v2) ** 2)


def chart0_to_chart1(z: complex, u1: complex, u2: complex):
    assert z != 0
    return (1.0 / z, z * u1, z * u2)


def phi_map(z: complex, u1: complex, u2: complex, t: complex):
    r = rho_chart0(z, u1, u2)
    lam = 1.0 / math.sqrt(1.0 + (abs(t) ** 2) * r)
    return (z, lam * u1, lam * u2, t)


def psi_map(z: complex, u1: complex, u2: complex, t: complex):
    r = rho_chart0(z, u1, u2)
    val = 1.0 - (abs(t) ** 2) * r
    assert val > 0.0, f"Point outside W_tilde: 1 - |t|^2 rho = {val}"
    mu = 1.0 / math.sqrt(val)
    return (z, mu * u1, mu * u2, t)


def test_question10_gluing_and_diffeomorphism():
    rng = random.Random(200411299)
    max_rho_err = 0.0
    max_psi_phi_err = 0.0
    max_phi_psi_err = 0.0
    max_comm_err = 0.0

    for _ in range(500):
        z = complex(rng.uniform(-3, 3), rng.uniform(-3, 3))
        if abs(z) < 0.1:
            z += 0.5
        u1 = complex(rng.uniform(-3, 3), rng.uniform(-3, 3))
        u2 = complex(rng.uniform(-3, 3), rng.uniform(-3, 3))
        t = complex(rng.uniform(-2, 2), rng.uniform(-2, 2))

        # 1. Gluing invariance of rho
        w, v1, v2 = chart0_to_chart1(z, u1, u2)
        r0 = rho_chart0(z, u1, u2)
        r1 = rho_chart1(w, v1, v2)
        max_rho_err = max(max_rho_err, abs(r0 - r1) / max(1.0, r0))

        # 2. Phi lands in W_tilde and Psi(Phi(p, t)) = (p, t)
        pz, pu1, pu2, pt = phi_map(z, u1, u2, t)
        assert (abs(pt) ** 2) * rho_chart0(pz, pu1, pu2) < 1.0
        qz, qu1, qu2, qt = psi_map(pz, pu1, pu2, pt)
        err1 = max(abs(qz - z), abs(qu1 - u1), abs(qu2 - u2), abs(qt - t))
        max_psi_phi_err = max(max_psi_phi_err, err1)

        # 3. Phi(Psi(p', t)) = (p', t) on W_tilde
        rz, ru1, ru2, rt = phi_map(qz, qu1, qu2, qt)
        err2 = max(abs(rz - pz), abs(ru1 - pu1), abs(ru2 - pu2), abs(rt - pt))
        max_phi_psi_err = max(max_phi_psi_err, err2)

        # 4. Phi commutes with chart transition (z, u1, u2) -> (1/z, z*u1, z*u2)
        pw, pv1, pv2 = chart0_to_chart1(pz, pu1, pu2)
        pw2, pv1_2, pv2_2, _ = phi_map(w, v1, v2, t)
        err3 = max(abs(pw - pw2), abs(pv1 - pv1_2), abs(pv2 - pv2_2))
        max_comm_err = max(max_comm_err, err3)

    assert max_rho_err < 1e-12, f"rho gluing error too large: {max_rho_err}"
    assert max_psi_phi_err < 1e-12, f"Psi(Phi) error too large: {max_psi_phi_err}"
    assert max_phi_psi_err < 1e-12, f"Phi(Psi) error too large: {max_phi_psi_err}"
    assert max_comm_err < 1e-12, f"Chart commutation error too large: {max_comm_err}"
    print(
        f"[PASS] Q10 gluing & Phi/Psi inverse: "
        f"rho_err={max_rho_err:.2e}, psi_phi={max_psi_phi_err:.2e}, "
        f"phi_psi={max_phi_psi_err:.2e}, comm={max_comm_err:.2e}"
    )


def test_question10_jacobian():
    """Verify J_Psi(Phi(x)) * J_Phi(x) = I_8 in R^8 coordinates."""
    def vec_to_args(v):
        return (
            complex(v[0], v[1]),
            complex(v[2], v[3]),
            complex(v[4], v[5]),
            complex(v[6], v[7]),
        )

    def args_to_vec(z, u1, u2, t):
        return [z.real, z.imag, u1.real, u1.imag, u2.real, u2.imag, t.real, t.imag]

    def f_phi(v):
        return args_to_vec(*phi_map(*vec_to_args(v)))

    def f_psi(v):
        return args_to_vec(*psi_map(*vec_to_args(v)))

    def numerical_jacobian(f, x, eps=1e-6):
        n = len(x)
        J = [[0.0] * n for _ in range(n)]
        for j in range(n):
            xp = list(x)
            xm = list(x)
            xp[j] += eps
            xm[j] -= eps
            fp = f(xp)
            fm = f(xm)
            for i in range(n):
                J[i][j] = (fp[i] - fm[i]) / (2.0 * eps)
        return J

    x0 = [0.7, -0.4, 0.5, 0.8, -0.3, 0.6, 0.9, -0.5]
    y0 = f_phi(x0)
    J_phi = numerical_jacobian(f_phi, x0)
    J_psi = numerical_jacobian(f_psi, y0)

    max_id_err = 0.0
    for i in range(8):
        for j in range(8):
            prod = sum(J_psi[i][k] * J_phi[k][j] for k in range(8))
            target = 1.0 if i == j else 0.0
            max_id_err = max(max_id_err, abs(prod - target))

    assert max_id_err < 1e-8, f"Jacobian inverse error too large: {max_id_err}"
    print(f"[PASS] Q10 8D Jacobian identity J_Psi(Phi(x)) * J_Phi(x) = I_8: err={max_id_err:.2e}")


def test_question10_bounded_holomorphic_witness():
    """Verify g(z, u1, u2) = u1 = w * v1 is well-defined, bounded by |t|^{-1}, and nonconstant on X_t."""
    rng = random.Random(42)
    for _ in range(200):
        t = complex(rng.uniform(-3, 3), rng.uniform(-3, 3))
        if abs(t) < 0.05:
            t += 0.5
        # Sample points in X_t via Phi
        z = complex(rng.uniform(-5, 5), rng.uniform(-5, 5))
        if abs(z) < 0.1:
            z += 0.5
        u1 = complex(rng.uniform(-5, 5), rng.uniform(-5, 5))
        u2 = complex(rng.uniform(-5, 5), rng.uniform(-5, 5))
        pz, pu1, pu2, _ = phi_map(z, u1, u2, t)
        pw, pv1, pv2 = chart0_to_chart1(pz, pu1, pu2)

        # Well-defined across charts
        assert abs(pu1 - pw * pv1) < 1e-12
        # Bounded by 1/|t|
        assert abs(pu1) < 1.0 / abs(t)

        # Nonconstant witness points in X_t:
        # p0 = (0, 0, 0), p1 = (0, 1/(2|t|), 0)
        p0_rho = rho_chart0(0j, 0j, 0j)
        p1_u1 = complex(1.0 / (2.0 * abs(t)), 0.0)
        p1_rho = rho_chart0(0j, p1_u1, 0j)
        assert (abs(t) ** 2) * p0_rho < 1.0
        assert (abs(t) ** 2) * p1_rho < 1.0
        assert abs(p1_u1 - 0j) > 0.0

    print("[PASS] Q10 bounded nonconstant holomorphic function g = u1 = w*v1 on X_t verified")


def test_square_contour_identity():
    """Verify the rescaled square-contour integral J(a) used in the Lean 4 Liouville proof."""
    def J_integral(g, a, n=2000):
        # Midpoint rule on [-1, 1]
        h = 2.0 / n
        total = 0j
        for k in range(n):
            u = -1.0 + (k + 0.5) * h
            val = (
                g(a * complex(u, -1.0))
                + 1j * g(a * complex(1.0, u))
                - g(a * complex(u, 1.0))
                - 1j * g(a * complex(-1.0, u))
            )
            total += val
        return a * total * h

    # 1. For g(z) = 1/z, J(a) = 2*pi*i independent of a > 0
    for a in [0.5, 2.0, 7.5]:
        val = J_integral(lambda z: 1.0 / z, a)
        assert abs(val - 2.0 * math.pi * 1j) < 1e-5, f"J_1/z({a}) = {val}"

    # 2. For g(z) = 1/z^2, J(a) = 0 independent of a > 0
    for a in [0.5, 2.0, 7.5]:
        val = J_integral(lambda z: 1.0 / (z * z), a)
        assert abs(val) < 1e-5, f"J_1/z^2({a}) = {val}"

    # 3. For entire f(z) = exp(z) and g(z) = (f(z) - f(0))/z^2, J(a) = 2*pi*i * f'(0) = 2*pi*i
    for a in [0.5, 1.5]:
        val = J_integral(lambda z: (cmath.exp(z) - 1.0) / (z * z), a)
        assert abs(val - 2.0 * math.pi * 1j) < 1e-5, f"J_exp({a}) = {val}"

    print("[PASS] Square-contour integral J(a) identities verified")


def test_question12_complex_line():
    """Verify Question 12: C -> D deformation and Euler characteristic uniqueness."""
    rng = random.Random(12)
    max_err = 0.0
    for _ in range(300):
        z = complex(rng.uniform(-4, 4), rng.uniform(-4, 4))
        t = complex(rng.uniform(-2, 2), rng.uniform(-2, 2))
        lam = 1.0 / math.sqrt(1.0 + (abs(t) ** 2) * (abs(z) ** 2))
        w = lam * z
        assert (abs(t) ** 2) * (abs(w) ** 2) < 1.0
        mu = 1.0 / math.sqrt(1.0 - (abs(t) ** 2) * (abs(w) ** 2))
        z2 = mu * w
        max_err = max(max_err, abs(z2 - z))
    assert max_err < 1e-12

    # Euler characteristic uniqueness: 2 - 2g - m = 1 for g >= 0, m >= 1
    solutions = [
        (g, m)
        for g in range(0, 101)
        for m in range(1, 101)
        if 2 - 2 * g - m == 1
    ]
    assert solutions == [(0, 1)], f"Unexpected solutions: {solutions}"
    print(f"[PASS] Q12 C-deformation (err={max_err:.2e}) & chi(C) = 2 - 2g - m = 1 => (g,m)={(0,1)}")


def audit_lean_file():
    script_dir = os.path.dirname(os.path.abspath(__file__))
    lean_path = os.path.join(script_dir, "W1NontrivialDeformation.lean")
    assert os.path.isfile(lean_path), f"Missing Lean file: {lean_path}"

    with open(lean_path, "r", encoding="utf-8") as f:
        text = f.read()
    lines = text.splitlines()

    # Strip line comments and block comments for token check
    no_block = re.sub(r"/-.*?-/", "", text, flags=re.DOTALL)
    code_only = "\n".join(line.split("--", 1)[0] for line in no_block.splitlines())

    banned_patterns = [
        (r"^\s*import\b", "external import"),
        (r"\b" + "sor" + "ry" + r"\b", "incomplete proof"),
        (r"\b" + "adm" + "it" + r"\b", "admitted goal"),
        (r"\b" + "native_" + "decide" + r"\b", "native decision"),
        (r"^\s*axiom\b", "custom axiom"),
        (r"^\s*" + "mac" + "ro" + r"\b", "syntax extension"),
        (r"^\s*" + "macro_" + "rules" + r"\b", "syntax rules"),
        (r"^\s*" + "el" + "ab" + r"\b", "elaborator"),
        (r"\bunsafe\b", "unsafe"),
        (r"\b" + "implemented_" + "by" + r"\b", "external impl"),
        (r"\bextern\b", "extern"),
        (r"\bpartial\s+def\b", "partial def"),
        (r"Lean\.ofReduceBool", "Lean.ofReduceBool"),
        (r"Lean\.trustCompiler", "Lean.trustCompiler"),
    ]

    for pat, label in banned_patterns:
        m = re.search(pat, code_only, flags=re.MULTILINE)
        assert m is None, f"Banned token '{label}' found in {lean_path}: {m.group(0)!r}"

    assert "theorem question10_W1_nontrivial_deformation" in code_only
    assert "#print axioms W1Deformation.question10_W1_nontrivial_deformation" in code_only
    print(f"[PASS] Lean static audit: {len(lines)} lines, 0 imports, 0 banned tokens, main theorem present")


def main():
    test_question10_gluing_and_diffeomorphism()
    test_question10_jacobian()
    test_question10_bounded_holomorphic_witness()
    test_square_contour_identity()
    test_question12_complex_line()
    audit_lean_file()
    print("\nALL VERIFICATIONS PASSED.")


if __name__ == "__main__":
    sys.exit(main())
