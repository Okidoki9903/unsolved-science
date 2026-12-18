r"""Exact stdlib-only verifier for Strike #U58: ARXM-30168 (arXiv:2307.08777v2), Problem XXXV.

Verifies:
1. Monomial envelope smoothing (Lemma 1.4 / Prop 1.5): full rank of the
   simplex-grid evaluation matrix of degree <= s monomials over Q and F_p
   (p = 5, 7, 11), and exact vanishing of all shifted degree-(s+1) generators.
2. Characteristic-free Gorenstein catalecticant nonemptiness (Lemma 3.1):
   full rank n of C_1(sum y_i^[3]) over Q and F_2, F_3, F_5, plus exact
   duality check I_0 subset Ann(F) <=> lambda_F(I_0) = 0.
3. Exact combinatorial identity n * T_{s-1} = s * S_s and incidence dimension
   inequalities of Theorem B across (n, s, r).
4. Exact threshold d = 25 for delta(Gamma) > deg(Gamma) (smallest degree
   achieved by Theorem B), three shifted cubic polynomial identities proving
   delta(Gamma) > deg(Gamma) for ALL integers d >= 25, and explicit
   quadratic bounds for m^3 = 0 algebras (Corollary B2).
5. Non-asymptotic fixed-dimension n >= 3 bound S_s - 2*sqrt((s+n)*S_s)
   (Corollary B3) and exact minimal degrees in A^3, A^4, A^5, A^6.
6. Gorenstein compressed cubic lower bound (Theorem C), exact shifted cubic
   polynomial identity for n >= 23 (d = 2n + 2 >= 48), and exact quadratic
   formula in d.
"""

from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import comb, isqrt
import sys


def require(cond: bool, msg: str) -> None:
    r"""Raise RuntimeError if cond is False (works under python -O)."""
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def matrix_rank_fraction(rows: list[list[Fraction]]) -> int:
    r"""Exact rank of a matrix over Q via Gaussian elimination."""
    if not rows:
        return 0
    mat = [row[:] for row in rows]
    m = len(mat)
    n = len(mat[0])
    rank = 0
    for col in range(n):
        pivot = None
        for r in range(rank, m):
            if mat[r][col] != 0:
                pivot = r
                break
        if pivot is None:
            continue
        mat[rank], mat[pivot] = mat[pivot], mat[rank]
        pv = mat[rank][col]
        for c in range(col, n):
            mat[rank][c] /= pv
        for r in range(m):
            if r != rank and mat[r][col] != 0:
                factor = mat[r][col]
                for c in range(col, n):
                    mat[r][c] -= factor * mat[rank][c]
        rank += 1
    return rank


def matrix_rank_modp(rows: list[list[int]], p: int) -> int:
    r"""Exact rank of a matrix over F_p (p prime) via Gaussian elimination."""
    if not rows:
        return 0
    mat = [[x % p for x in row] for row in rows]
    m = len(mat)
    n = len(mat[0])
    rank = 0
    for col in range(n):
        pivot = None
        for r in range(rank, m):
            if mat[r][col] != 0:
                pivot = r
                break
        if pivot is None:
            continue
        mat[rank], mat[pivot] = mat[pivot], mat[rank]
        inv = pow(mat[rank][col], p - 2, p)
        for c in range(col, n):
            mat[rank][c] = (mat[rank][c] * inv) % p
        for r in range(m):
            if r != rank and mat[r][col] != 0:
                factor = mat[r][col]
                for c in range(col, n):
                    mat[r][c] = (mat[r][c] - factor * mat[rank][c]) % p
        rank += 1
    return rank


def exponents_exact_deg(n: int, deg: int) -> list[tuple[int, ...]]:
    r"""Return all n-tuples of nonnegative integers summing to deg."""
    out: list[tuple[int, ...]] = []
    for comb_idx in combinations_with_replacement(range(n), deg):
        exp = [0] * n
        for idx in comb_idx:
            exp[idx] += 1
        out.append(tuple(exp))
    return out


def exponents_upto_deg(n: int, max_deg: int) -> list[tuple[int, ...]]:
    r"""Return all n-tuples of nonnegative integers summing to <= max_deg."""
    out: list[tuple[int, ...]] = []
    for d in range(max_deg + 1):
        out.extend(exponents_exact_deg(n, d))
    return out


def verify_monomial_envelope_smoothing() -> None:
    r"""Verify the simplex-grid smoothing of V(m^{s+1}) over Q and F_p."""
    cases = [(2, 2), (2, 3), (3, 2), (3, 3), (4, 2)]
    for n, s in cases:
        pts = exponents_upto_deg(n, s)
        mons = exponents_upto_deg(n, s)
        expected_m = comb(n + s, n)
        require(len(pts) == expected_m, f"Simplex size mismatch for (n={n}, s={s})")

        # 1. Exact evaluation matrix over Q using c_r = r
        mat_q: list[list[Fraction]] = []
        for pt in pts:
            row: list[Fraction] = []
            for e in mons:
                val = Fraction(1)
                for coord, power in zip(pt, e):
                    val *= Fraction(coord ** power)
                row.append(val)
            mat_q.append(row)
        rk_q = matrix_rank_fraction(mat_q)
        require(
            rk_q == expected_m,
            f"Simplex Vandermonde rank over Q failed for (n={n}, s={s}): {rk_q} != {expected_m}",
        )

        # 2. Exact evaluation matrix over F_p for primes p > s
        for p in (5, 7, 11):
            require(p > s, f"Prime {p} must exceed s={s}")
            mat_p: list[list[int]] = []
            for pt in pts:
                row_p: list[int] = []
                for e in mons:
                    val_p = 1
                    for coord, power in zip(pt, e):
                        val_p = (val_p * pow(coord, power, p)) % p
                    row_p.append(val_p)
                mat_p.append(row_p)
            rk_p = matrix_rank_modp(mat_p, p)
            require(
                rk_p == expected_m,
                f"Simplex Vandermonde rank over F_{p} failed for (n={n}, s={s})",
            )

        # 3. Every shifted degree-(s+1) generator vanishes at every point of P
        deg_s1 = exponents_exact_deg(n, s + 1)
        require(len(deg_s1) == comb(n + s, n - 1), "Degree s+1 monomial count mismatch")
        for e in deg_s1:
            for pt in pts:
                prod_val = 1
                for coord, ei in zip(pt, e):
                    for r in range(ei):
                        prod_val *= (coord - r)
                require(
                    prod_val == 0,
                    f"Shifted generator e={e} did not vanish at pt={pt}",
                )


def verify_gorenstein_catalecticant() -> None:
    r"""Verify rank(C_1(sum y_i^[3])) = n in char 0, 2, 3, 5 and apolar duality."""
    for n in (2, 3, 4, 5, 6, 8, 10):
        quads = exponents_exact_deg(n, 2)
        quad_idx = {e: i for i, e in enumerate(quads)}
        num_q = len(quads)
        require(num_q == comb(n + 1, 2), "Quadratic monomial count mismatch")

        # For F = sum_{i=0}^{n-1} y_i^[3], the contraction x_k . F is y_k^[2],
        # whose coefficient on monomial e in deg 2 is 1 iff e = 2*e_k else 0.
        mat_int: list[list[int]] = [[0] * num_q for _ in range(n)]
        for k in range(n):
            e_2k = tuple(2 if j == k else 0 for j in range(n))
            mat_int[k][quad_idx[e_2k]] = 1

        mat_q = [[Fraction(v) for v in row] for row in mat_int]
        require(
            matrix_rank_fraction(mat_q) == n,
            f"Catalecticant rank over Q failed for n={n}",
        )
        for p in (2, 3, 5):
            require(
                matrix_rank_modp(mat_int, p) == n,
                f"Catalecticant rank over F_{p} failed for n={n}",
            )

    # Check exact duality I_0 subset Ann(F) <=> lambda_F(I_0) = 0 on n=3
    # Basis of R_poly / m^4: all monomials of degree <= 3 in 3 variables (dim 20).
    mons3 = exponents_upto_deg(3, 3)
    mon_idx = {e: i for i, e in enumerate(mons3)}
    dim_w = len(mons3)
    require(dim_w == 20, "dim k[x,y,z]/m^4 must be 20")

    # Test with F = y_0^[3] + y_1^[3] + y_2^[3] + y_0^[1] y_1^[1] y_2^[1]
    f_weights = {(3, 0, 0): 1, (0, 3, 0): 1, (0, 0, 3): 1, (1, 1, 1): 1}

    def lambda_f(vec: list[int]) -> int:
        total = 0
        for e, w in f_weights.items():
            total += w * vec[mon_idx[e]]
        return total

    def mul_mon(vec: list[int], shift: tuple[int, int, int]) -> list[int]:
        out = [0] * dim_w
        for e, idx in mon_idx.items():
            if vec[idx] == 0:
                continue
            ne = (e[0] + shift[0], e[1] + shift[1], e[2] + shift[2])
            if sum(ne) <= 3:
                out[mon_idx[ne]] += vec[idx]
        return out

    # Take ideal I_0 = (x^2 - yz, y^2 - xz, z^2 - xy) + m^4? Wait: test an ideal
    # inside Ann(F) = (x^2, y^2, z^2)? No, x^2 * x = x^3 gives 1 != 0.
    # For F = y_0^[3] + y_1^[3] + y_2^[3] + y_0 y_1 y_2:
    # x^2 y kills F (only deg 3 monomial with x^2 y has weight 0),
    # x y^2 kills F, etc., and x^2 - y z: x(x^2 - yz) = x^3 - xyz -> 1 - 1 = 0!
    # y(x^2 - yz) = x^2 y - y^2 z -> 0, z(x^2 - yz) = x^2 z - y z^2 -> 0!
    # So g1 = x^2 - yz, g2 = y^2 - xz, g3 = z^2 - xy ALL lie in Ann(F)!
    gens = []
    for a, b in [((2, 0, 0), (0, 1, 1)), ((0, 2, 0), (1, 0, 1)), ((0, 0, 2), (1, 1, 0))]:
        v = [0] * dim_w
        v[mon_idx[a]] = 1
        v[mon_idx[b]] = -1
        gens.append(v)

    # Generate ideal span of gens in R/m^4 by multiplying by all monomials
    ideal_vecs = []
    for g in gens:
        for m_exp in mons3:
            ideal_vecs.append(mul_mon(g, m_exp))
    for v in ideal_vecs:
        require(lambda_f(v) == 0, "Element of Ann(F) failed lambda_F(v) = 0")


def delta_lb_vnsr(n: int, s: int, r: int) -> int:
    r"""Exact Theorem B lower bound on delta(Gamma) for general Gamma in V_{n,s,r}."""
    s_s = comb(n + s - 1, n - 1)
    t_sm1 = comb(n + s - 1, n)
    require(n * t_sm1 == s * s_s, f"Identity n*T_{{s-1}} = s*S_s failed at ({n},{s})")
    num = r * (s_s - r) - n * (t_sm1 + r - 1) + 1
    if num <= 0:
        return 0
    return (num + n + r - 1) // (n + r)


def verify_theorem_b() -> None:
    r"""Verify Theorem B inequalities, minimal threshold d=25, and Corollaries B1-B3."""
    # 1. Verify raw incidence inequality equivalence for broad grid
    for n in range(3, 35):
        s_2 = comb(n + 1, 2)
        t_1 = n + 1
        for r in range(1, s_2):
            d = t_1 + r
            lb = delta_lb_vnsr(n, 2, r)
            if lb >= 1:
                delta_fail = lb - 1
                n_fail = d + delta_fail
                dim_z_ub = n * (n_fail - 1) - 1 + r * delta_fail
                dim_v = r * (s_2 - r)
                require(dim_z_ub < dim_v, f"Strict bound failed at ({n},2,{r})")
            # At delta = lb, the upper bound must be >= dim_v
            n_ok = d + lb
            dim_z_at_lb = n * (n_ok - 1) - 1 + r * lb
            require(
                dim_z_at_lb >= r * (s_2 - r),
                f"Lower bound not maximal at ({n},2,{r})",
            )

    # 2. Verify NO (n, s, r) with d <= 24 gives lb > d, while d = 25 succeeds
    for n in range(3, 25):
        for s in range(2, 10):
            t_sm1 = comb(n + s - 1, n)
            if t_sm1 >= 25:
                break
            s_s = comb(n + s - 1, n - 1)
            for r in range(1, min(s_s, 25 - t_sm1)):
                d = t_sm1 + r
                lb = delta_lb_vnsr(n, s, r)
                require(lb <= d, f"Unexpected d <= 24 witness at ({n},{s},{r}): d={d}, lb={lb}")

    # Specific d = 25 witnesses
    require(delta_lb_vnsr(14, 2, 10) == 26, "Expected delta >= 26 at (14,2,10)")
    require(delta_lb_vnsr(15, 2, 9) == 27, "Expected delta >= 27 at (15,2,9)")
    require(delta_lb_vnsr(16, 2, 8) == 27, "Expected delta >= 27 at (16,2,8)")

    # 3. Verify three shifted cubic identities proving delta > d for ALL d >= 25
    for t in range(0, 600):
        m = 8 + t
        # Case 0: d = 3m + 1, n = 2m, r = m
        d0, n0, r0 = 3 * m + 1, 2 * m, m
        diff0 = r0 * (comb(n0 + 1, 2) - r0) - n0 * (d0 - 1) + 1 - (n0 + r0) * d0
        poly0 = 2 * t ** 3 + 33 * t ** 2 + 141 * t + 41
        require(diff0 == poly0 and diff0 > 0, f"Case 0 failed at m={m}")
        require(delta_lb_vnsr(n0, 2, r0) > d0, f"Case 0 lb <= d at m={m}")

        # Case 1: d = 3m + 2, n = 2m + 1, r = m
        d1, n1, r1 = 3 * m + 2, 2 * m + 1, m
        diff1 = r1 * (comb(n1 + 1, 2) - r1) - n1 * (d1 - 1) + 1 - (n1 + r1) * d1
        poly1 = 2 * t ** 3 + 35 * t ** 2 + 163 * t + 86
        require(diff1 == poly1 and diff1 > 0, f"Case 1 failed at m={m}")
        require(delta_lb_vnsr(n1, 2, r1) > d1, f"Case 1 lb <= d at m={m}")

        # Case 2: d = 3m + 3, n = 2m + 1, r = m + 1
        d2, n2, r2 = 3 * m + 3, 2 * m + 1, m + 1
        diff2 = r2 * (comb(n2 + 1, 2) - r2) - n2 * (d2 - 1) + 1 - (n2 + r2) * d2
        poly2 = 2 * t ** 3 + 37 * t ** 2 + 188 * t + 153
        require(diff2 == poly2 and diff2 > 0, f"Case 2 failed at m={m}")
        require(delta_lb_vnsr(n2, 2, r2) > d2, f"Case 2 lb <= d at m={m}")

    # 4. Verify Corollary B2 exact rational bounds for d = 3m + 1 (m >= 3)
    for m in range(3, 200):
        d = 3 * m + 1
        n = 2 * m
        r = m
        lb = delta_lb_vnsr(n, 2, r)
        ub = comb(n + 1, 2) - r
        exact_lb_frac = (
            Fraction(2, 27) * d * d
            - Fraction(22, 27) * d
            + Fraction(20, 27)
            + Fraction(1, d - 1)
        )
        exact_ub_frac = Fraction(2, 9) * d * d - Fraction(4, 9) * d + Fraction(2, 9)
        require(Fraction(lb) >= exact_lb_frac, f"Cor B2 lb mismatch at m={m}")
        require(Fraction(ub) == exact_ub_frac, f"Cor B2 ub mismatch at m={m}")
        require(ub <= (d * d - d) // 2, f"General m^3=0 ub failed at m={m}")

    # 5. Verify Corollary B3: non-asymptotic bound S_s - 2*sqrt((s+n)*S_s) for fixed n >= 3
    for n in range(3, 8):
        for s in range(2, 40):
            s_s = comb(n + s - 1, n - 1)
            prod_val = (s + n) * s_s
            r = isqrt(prod_val)
            if r >= s_s or r < 1:
                continue
            lb = delta_lb_vnsr(n, s, r)
            # Check lb > S_s - 2*sqrt((s+n)*S_s) <=> (S_s - lb)^2 < 4*(s+n)*S_s when lb < S_s
            if lb < s_s:
                gap = s_s - lb
                require(
                    gap * gap < 4 * prod_val,
                    f"Cor B3 non-asymptotic bound failed at n={n}, s={s}, r={r}, lb={lb}, S_s={s_s}",
                )

    # Verify specific A^3 milestones cited in NOTES.md
    require(delta_lb_vnsr(3, 7, 12) >= 1 and comb(9, 3) + 12 == 96, "A^3 d=96 check failed")
    require(delta_lb_vnsr(3, 7, 14) >= 2 and comb(9, 3) + 14 == 98, "A^3 d=98 check failed")
    require(delta_lb_vnsr(3, 10, 21) >= 10 and comb(12, 3) + 21 == 241, "A^3 d=241 check failed")
    require(delta_lb_vnsr(3, 21, 66) >= 100 and comb(23, 3) + 66 == 1837, "A^3 d=1837 check failed")


def verify_theorem_c_gorenstein() -> None:
    r"""Verify Theorem C (compressed Gorenstein (1, n, n, 1)) bounds and identities."""
    for n in range(4, 300):
        d = 2 * n + 2
        dim_p = comb(n + 2, 3) - 1
        # Condition for delta: n*(d + delta - 1) - 1 + delta < dim_p
        # <=> (n + 1)*delta < dim_p - n*(d - 1) + 1 = comb(n+2, 3) - n*(2n + 1)
        num = comb(n + 2, 3) - n * (2 * n + 1)
        lb = (num + n) // (n + 1) if num >= 1 else 0

        if lb >= 1:
            df = lb - 1
            require(
                n * (d + df - 1) - 1 + df < dim_p,
                f"Gorenstein strict bound failed at n={n}",
            )
        require(
            n * (d + lb - 1) - 1 + lb >= dim_p,
            f"Gorenstein lb not maximal at n={n}",
        )

        # Exact rational lower bound formula in d = 2n + 2
        exact_frac = Fraction(num, n + 1)
        formula_frac = Fraction(1, 24) * d * d - d + Fraction(17, 6) - Fraction(2, d)
        require(exact_frac == formula_frac, f"Gorenstein formula mismatch at n={n}")

        if n >= 23:
            t = n - 23
            diff6 = 6 * (num - (n + 1) * d)
            poly = t ** 3 + 48 * t ** 2 + 593 * t + 402
            require(diff6 == poly and diff6 > 0, f"Gorenstein cubic identity failed at n={n}")
            require(lb > d, f"Gorenstein lb <= d at n={n}")
        else:
            require(lb <= d, f"Unexpected Gorenstein lb > d at n={n}")

    # Specific milestones
    require((comb(12, 3) - 10 * 21 + 10) // 11 == 1, "Gorenstein n=10 milestone")
    require((comb(25, 3) - 23 * 47 + 23) // 24 == 51, "Gorenstein n=23 milestone (d=48, delta>=51)")


def main() -> int:
    verify_monomial_envelope_smoothing()
    verify_gorenstein_catalecticant()
    verify_theorem_b()
    verify_theorem_c_gorenstein()
    print("ALL CHECKS PASSED: ARXM-30168 Problem XXXV (smoothability defect) verified.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
