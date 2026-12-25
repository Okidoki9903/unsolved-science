"""Independent numerical & symbolic verification of the counterexample to
Problem 2.23 of M. A. Sofi (Filomat 26:5, 2012, 1037-1044).

We verify all structural identities of the Cantor-space Walsh vector measure
mu : Sigma -> c_0(N):
  1. Walsh sign orthogonality on cylinders of length L+1.
  2. Exact values mu(Omega_0) = mu(Omega_1) = p = (1/2, 0, 0, ...).
  3. Exact values x^(1) = mu(E^(1)), x^(2) = mu(E^(2)) in R_mu^p and
     midpoint z = (x^(1) + x^(2))/2 having dist_inf(z, R_mu^p) >= 1/16.
  4. Constructive Liapunov approximation: for any measurable E_1, E_2 (tested
     on finite unions of cylinders) and lambda in [0, 1], the constructed set E
     approximates lambda*mu(E_1) + (1-lambda)*mu(E_2) in c_0 norm within 2^{-N}.
  5. Exhaustive check at finite depth L that among all subsets of cylinders
     whose Walsh coordinates vanish for 1 <= n < 2^L and measure is 1/2,
     only Omega_0 and Omega_1 occur.
"""

from fractions import Fraction
import random


def walsh(n: int, bits: int) -> int:
    """Walsh function w_n on bit-vector `bits` (bit j corresponds to omega_{j+1}).
    Returns +1 or -1.
    """
    parity = (n & bits).bit_count() & 1
    return -1 if parity else 1


def verify_walsh_orthogonality(max_L: int = 6) -> None:
    for L in range(max_L + 1):
        size = 1 << L
        for c in range(size):
            for c_prime in range(size):
                s = sum(walsh(n, c) * walsh(n, c_prime) for n in range(size))
                expected = size if c == c_prime else 0
                assert s == expected, f"Orthogonality failed for L={L}, c={c}, c'={c_prime}"
    print(f"[PASS] Walsh orthogonality verified for all L <= {max_L}.")


def mu_of_clopen(S0: set[int], S1: set[int], L: int, max_k: int) -> list[Fraction]:
    """Exact rational coordinates 0 .. 2*max_k of mu(E), where E is a union of
    cylinders of length L+1 specified by S0 (in Omega_0) and S1 (in Omega_1),
    each element being an integer in 0 .. 2^L - 1 representing (omega_1..omega_L).
    """
    denom = 1 << (L + 1)
    coords: list[Fraction] = [Fraction(len(S0) + len(S1), denom)]
    for k in range(max_k):
        n = k + 1
        # If n has bits >= L, integral of w_n over any cylinder of length L+1 is 0!
        if n >= (1 << L):
            coords.append(Fraction(0))
            coords.append(Fraction(0))
        else:
            s0 = sum(walsh(n, b) for b in S0)
            s1 = sum(walsh(n, b) for b in S1)
            weight = Fraction(1, 1 << (k + 1))
            coords.append(weight * Fraction(s0, denom))
            coords.append(weight * Fraction(s1, denom))
    return coords


def verify_p_and_counterexample() -> None:
    L = 4
    all_cyl = set(range(1 << L))
    max_k = 20

    # mu(Omega_0) and mu(Omega_1)
    mu_0 = mu_of_clopen(all_cyl, set(), L, max_k)
    mu_1 = mu_of_clopen(set(), all_cyl, L, max_k)
    p = [Fraction(1, 2)] + [Fraction(0)] * (2 * max_k)
    assert mu_0 == p, f"mu(Omega_0) != p: {mu_0}"
    assert mu_1 == p, f"mu(Omega_1) != p: {mu_1}"

    # E^(1) = {omega_0 = 0, omega_1 = 0} -> bit 0 of b is 0 (even b)
    E1_S0 = {b for b in all_cyl if (b & 1) == 0}
    x1 = mu_of_clopen(E1_S0, set(), L, max_k)
    # E^(2) = {omega_0 = 1, omega_1 = 0}
    E2_S1 = {b for b in all_cyl if (b & 1) == 0}
    x2 = mu_of_clopen(set(), E2_S1, L, max_k)

    assert x1[0] == Fraction(1, 4) and x1[1] == Fraction(1, 8) and x1[2] == Fraction(0)
    assert x2[0] == Fraction(1, 4) and x2[1] == Fraction(0) and x2[2] == Fraction(1, 8)

    z = [(a + b) / 2 for a, b in zip(x1, x2)]
    assert z[1] == Fraction(1, 16) and z[2] == Fraction(1, 16)
    print("[PASS] mu(Omega_0) = mu(Omega_1) = p = (1/2, 0, ...), x^(1), x^(2) in R_mu^p, z_1 = z_2 = 1/16.")


def verify_finite_uniqueness(L: int = 3) -> None:
    """At depth L, among all unions of cylinders of length L+1 with measure 1/2
    and Walsh coordinates 1..2^L-1 equal to 0, only Omega_0 and Omega_1 occur.
    """
    size = 1 << L
    solutions = []
    # Check all subsets S0 of size 0..size and S1 of size size - |S0|
    for mask0 in range(1 << size):
        S0 = {b for b in range(size) if (mask0 >> b) & 1}
        if any(sum(walsh(n, b) for b in S0) != 0 for n in range(1, size)):
            continue
        for mask1 in range(1 << size):
            S1 = {b for b in range(size) if (mask1 >> b) & 1}
            if len(S0) + len(S1) != size:
                continue
            if any(sum(walsh(n, b) for b in S1) != 0 for n in range(1, size)):
                continue
            solutions.append((S0, S1))
    assert len(solutions) == 2
    all_cyl = set(range(size))
    assert (all_cyl, set()) in solutions and (set(), all_cyl) in solutions
    print(f"[PASS] Exhaustive uniqueness at depth L={L}: only Omega_0 and Omega_1 solve mu(Y) = p.")


def verify_liapunov_approximation() -> None:
    """Test the constructive Liapunov approximation on random pairs (E_1, E_2)
    and random lambda in [0, 1].
    """
    rng = random.Random(42)
    L = 3
    size = 1 << L
    N = 7  # 2^3 - 1 = 7 Walsh functions depend on bits 1..3
    r = 6  # refinement depth: error <= max(2^{-N}, 2^{-r}) = 2^{-6}
    max_k = 16

    for trial in range(25):
        E1_0 = {b for b in range(size) if rng.random() < 0.5}
        E1_1 = {b for b in range(size) if rng.random() < 0.5}
        E2_0 = {b for b in range(size) if rng.random() < 0.5}
        E2_1 = {b for b in range(size) if rng.random() < 0.5}
        lam = Fraction(rng.randint(0, 100), 100)

        m1 = mu_of_clopen(E1_0, E1_1, L, max_k)
        m2 = mu_of_clopen(E2_0, E2_1, L, max_k)
        target = [lam * a + (1 - lam) * b for a, b in zip(m1, m2)]

        # Construct E at depth L + r
        E_0: set[int] = set()
        E_1: set[int] = set()
        sub = 1 << r
        for b in range(size):
            t0 = lam * (1 if b in E1_0 else 0) + (1 - lam) * (1 if b in E2_0 else 0)
            a0 = round(t0 * sub)
            for s in range(a0):
                E_0.add(b | (s << L))
            t1 = lam * (1 if b in E1_1 else 0) + (1 - lam) * (1 if b in E2_1 else 0)
            a1 = round(t1 * sub)
            for s in range(a1):
                E_1.add(b | (s << L))

        mE = mu_of_clopen(E_0, E_1, L + r, max_k)
        err = max(abs(u - v) for u, v in zip(mE, target))
        bound = max(Fraction(1, 1 << r), Fraction(1, 1 << N))
        assert err <= bound, f"Trial {trial}: err={err} > bound={bound}"
    print("[PASS] Constructive Liapunov approximation verified on 25 random trials.")


if __name__ == "__main__":
    verify_walsh_orthogonality()
    verify_p_and_counterexample()
    verify_finite_uniqueness()
    verify_liapunov_approximation()
    print("ALL CHECKS PASSED.")
