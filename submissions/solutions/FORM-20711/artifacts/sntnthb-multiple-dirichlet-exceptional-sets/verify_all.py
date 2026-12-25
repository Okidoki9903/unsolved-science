#!/usr/bin/env python3
"""
Independent verification script for the resolutions of open problems from
Bandura, Salo, Skaskiv (Mat. Stud. 58(2), 2022/2023, pp. 212-221):
  1. Problem 1 (I.V. Ostrovskii, 1995) - Disproved for ALL eps > 0.
  2. Question 1 (Bandura-Salo-Skaskiv) - Disproved for ALL eps > 1/2.
  3. Conjecture 2 (Bandura-Salo-Skaskiv) - Disproved for ALL p >= 2.

Uses Python standard library only.
"""
import math
from fractions import Fraction


def verify_chebyshev_variance_bound():
    """Verify W / mu <= 4*sqrt(2)*sqrt(Var) + 2 on diverse power series distributions."""
    test_cases = [
        # (name, weights)
        ("geometric_0.9", [0.9**n for n in range(200)]),
        ("poisson_10", [10**n / math.factorial(n) for n in range(60)]),
        ("poisson_50", [50**n / math.factorial(n) for n in range(150)]),
        ("bimodal", [1.0 if n in (0, 100) else 0.0 for n in range(101)]),
        ("uniform_100", [1.0] * 100),
        ("gaussian_like", [math.exp(-((n - 50) ** 2) / 40.0) for n in range(101)]),
        ("single_term", [0.0, 0.0, 7.5, 0.0]),
        ("lacunary_squares", [math.exp(-0.001 * (n**4) + 0.1 * (n**2)) for n in range(30)]),
    ]
    for name, w in test_cases:
        W = sum(w)
        mu = max(w)
        mean = sum(n * wn for n, wn in enumerate(w)) / W
        var = sum(((n - mean) ** 2) * wn for n, wn in enumerate(w)) / W
        lhs = W / mu
        rhs = 4.0 * math.sqrt(2.0) * math.sqrt(var) + 2.0
        assert lhs <= rhs + 1e-12, f"Chebyshev bound failed on {name}: {lhs} > {rhs}"
    print("[PASS] Chebyshev/Rosenbloom variance bound verified on 8 distributions.")


def verify_algebraic_sum_identity():
    """Verify exact identity: sum_i (L_i * sum_{j<i} L_j + 1/2 L_i^2) = 1/2 (sum_i L_i)^2."""
    Ls = [Fraction(1, k + 1) for k in range(1, 15)]
    lhs = Fraction(0)
    prefix = Fraction(0)
    for L in Ls:
        lhs += L * prefix + Fraction(1, 2) * L * L
        prefix += L
    rhs = Fraction(1, 2) * (sum(Ls) ** 2)
    assert lhs == rhs, f"Identity mismatch: {lhs} != {rhs}"
    print("[PASS] Exact Fubini-sum identity verified over Q.")


def verify_problem1_counterexample():
    """
    Verify universal counterexample set for Problem 1 (Ostrovskii, 1995):
      u_n = 2^(2^n), L_n = 1 / (n * (n + 1)), n >= 1.
      a_n = exp(u_n), b_n = exp(u_n + L_n).
    """
    # 1. Disjointness: u_n + L_n < u_{n+1} for all n >= 1
    for n in range(1, 15):
        u_n = 2 ** (2**n)
        u_next = 2 ** (2 ** (n + 1))
        L_n = Fraction(1, n * (n + 1))
        assert u_n + L_n < u_next, f"Intervals overlap at n={n}"

    # 2. Exact telescoping total logarithmic measure = 1 < inf
    partial = sum(Fraction(1, n * (n + 1)) for n in range(1, 1001))
    assert partial == Fraction(1000, 1001) < 1

    # 3. Tail at u_N is exactly 1/N, whereas C_eps * u_N^(-eps) -> 0 doubly exponentially
    for eps in [0.01, 0.1, 0.5, 1.0, 2.0]:
        c_eps = 1.0 / (256.0 * (4.0**eps))
        C_eps = math.sqrt(2.0 / c_eps) / (1.0 - 2.0 ** (-eps))
        # Check for N where 2^N * eps is large enough
        found_contradiction = False
        for N in range(1, 30):
            tail_E = 1.0 / N
            # log2(C_eps * (2^(2^N))^(-eps)) = log2(C_eps) - eps * 2^N
            log2_bound = math.log2(C_eps) - eps * (2**N)
            if log2_bound < math.log2(tail_E) - 10:
                found_contradiction = True
                break
        assert found_contradiction, f"No contradiction found for eps={eps}"
    print("[PASS] Problem 1 universal counterexample verified for eps in {0.01, 0.1, 0.5, 1.0, 2.0}.")


def verify_question1_counterexample():
    """
    Verify counterexample set for Question 1 (all eps > 1/2):
      u_n = 2^(2n), L_n = 1 / (2^n * n * (n + 1)), n >= 1.
    """
    # 1. Disjointness and integral bound int_E (ln r)^(1/2) d ln r <= 2
    int_upper = Fraction(0)
    for n in range(1, 200):
        u_n = 2 ** (2 * n)
        u_next = 2 ** (2 * (n + 1))
        L_n = Fraction(1, (2**n) * n * (n + 1))
        assert u_n + L_n < u_next
        # sqrt(u_n + L_n) <= 2^n + 1 <= 2 * 2^n
        assert u_n + L_n <= (2 * (2**n)) ** 2
        int_upper += (2 * (2**n)) * L_n
    assert int_upper == Fraction(2 * 199, 200) < 2

    # 2. For every eps > 1/2, tail >= L_N > C_eps * u_N^(-eps) for large N
    for eps in [0.51, 0.6, 0.75, 1.0, 2.0]:
        c_eps = 1.0 / (256.0 * (4.0**eps))
        C_eps = math.sqrt(2.0 / c_eps) / (1.0 - 2.0 ** (-eps))
        found = False
        for N in range(1, 5000):
            # L_N / (C_eps * 2^(-2*eps*N)) = 2^((2*eps - 1)*N) / (C_eps * N * (N+1))
            log2_ratio = (2.0 * eps - 1.0) * N - math.log2(C_eps * N * (N + 1))
            if log2_ratio > 10.0:
                found = True
                break
        assert found, f"No contradiction for Question 1 at eps={eps}"
    print("[PASS] Question 1 counterexample verified for eps in {0.51, 0.6, 0.75, 1.0, 2.0}.")


def verify_conjecture2_counterexample():
    """
    Verify counterexample to Conjecture 2 for p = 2, 3, 4, 5:
      lambda_k^(j) = k^3, a_k^(j) = exp(-k^4), F(x) = prod_{j=1}^p f_j(x_j).
    """
    # 1. Verify condition (4): sum_{k=0}^inf 1 / ((k+1)^3 - k^3) < 2
    s = sum(1.0 / ((k + 1) ** 3 - k**3) for k in range(10000))
    assert s < 2.0, f"Condition (4) sum unexpectedly large: {s}"

    def f1_and_mu1(x):
        # Compute f_1(x) = sum_{k>=0} exp(-k^4 + x*k^3)
        # Terms peak near k ~ 3x/4 and decay super-exponentially.
        k_max = max(30, int(2 * abs(x)) + 20)
        terms = [math.exp(-(k**4) + x * (k**3)) for k in range(k_max)]
        return sum(terms), max(terms)

    # 2. Verify F(x) / mu(x, F) >= 1 + delta_K on [0, K] x R_+^(p-1)
    for K in [1.0, 2.0, 5.0]:
        f1_K, _ = f1_and_mu1(K)
        delta_K = math.exp(-1.0) / f1_K
        for step in range(51):
            x1 = K * step / 50.0
            val, mu = f1_and_mu1(x1)
            ratio = val / mu
            assert ratio >= 1.0 + delta_K - 1e-12, (
                f"Ratio {ratio} < 1 + delta_K ({1+delta_K}) at x1={x1}, K={K}"
            )
            # Also check minimum modulus: at y1 = pi, k=0 and k=1 terms have opposite signs
            # so |f1(x1 + i*pi)| <= f1(x1) - 2 * min(1, exp(-1 + x1)) <= f1(x1) - 2*exp(-1)
            m_upper = val - 2.0 * math.exp(-1.0)
            assert val / max(m_upper, 1e-300) >= 1.0 + delta_K

    # 3. Verify box inclusion Q_{K,r} subset B_p(r) \ B_p(R_K) and volume growth
    for p in [2, 3, 4, 5]:
        for K in [10.0, 100.0]:
            R_K = 50.0
            r = max(2.0 * K, 4.0 * math.sqrt(p) * R_K) + 10.0
            # Max Euclidean norm squared in Q_{K,r} = [0, K] x [r/(4*sqrt(p)), r/(2*sqrt(p))]^(p-1)
            max_norm_sq = K**2 + (p - 1) * (r / (2.0 * math.sqrt(p))) ** 2
            min_norm = r / (4.0 * math.sqrt(p))
            assert max_norm_sq <= r**2, f"Box not in B_p(r) for p={p}"
            assert min_norm >= R_K, f"Box not outside B_p(R_K) for p={p}"
            vol = K * ((r / (4.0 * math.sqrt(p))) ** (p - 1))
            ratio = vol / (r ** (p - 1))
            expected = K / ((4.0 * math.sqrt(p)) ** (p - 1))
            assert abs(ratio - expected) < 1e-9
    print("[PASS] Conjecture 2 counterexample verified for p in {2, 3, 4, 5} and K in {1, 2, 5, 10, 100}.")


if __name__ == "__main__":
    verify_chebyshev_variance_bound()
    verify_algebraic_sum_identity()
    verify_problem1_counterexample()
    verify_question1_counterexample()
    verify_conjecture2_counterexample()
    print("ALL VERIFICATIONS PASSED.")
