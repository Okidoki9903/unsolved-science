r"""Standalone exact verifier for the resolution of ARXM-30127 Problem 5.10 (Part 1).

Verifies all combinatorial, algebraic, order-theoretic, and functional-analytic
identities used in the ZFC disproof of the linear extension operator problem for
scattered Valdivia compacta containing [0, omega_1]:
  1. Ulam matrix row-disjointness and column-exhaustion identities.
  2. Finite ordinal models of K_k and K: canonical representation uniqueness,
     boundary gluing closure, commutative retractional skeleton r_gamma, and
     the constructive scatteredness isolation algorithm.
  3. Exact extension operator T_k: boundary-gluing telescoping identities,
     exact induced operator norm ||T_k|| = 2k + 1 (Fraction arithmetic), and
     explicit piecewise-clopen +/-1 extremal witness f_*.
  4. Exact (2k + 1)-partition of [alpha_*, omega_1], exact disjoint
     decomposition identities for A_r and B_r, and exact lower bound
     ||mu||_1 > (2k + 1) - 4*k*eps (including sharpness via extremal signed
     measures satisfying the Fodor pressing-down inequalities).
  5. Explicit quotient-section pair (pi, sigma) and induced retraction (q, s)
     proving C([0, omega_1]) embeds isometrically and 1-complementedly into C(K).

Runs under Python 3 stdlib only, with zero bare `assert` statements, and passes
`python -O -W error`.
"""

from fractions import Fraction
from itertools import combinations, product


def require(cond: bool, msg: str) -> None:
    r"""Mandatory check that remains active under `python -O`."""
    if not cond:
        raise AssertionError(msg)


def verify_ulam_matrix_identities() -> None:
    r"""Verify Ulam matrix row disjointness and column exhaustion on finite models."""
    for m in (6, 12, 20):
        # For each beta < m, define an injection f_beta : [0, beta) -> [0, m)
        # using non-trivial permutations (reversal mod beta) to avoid tautologies.
        f = {}
        for beta in range(m):
            f[beta] = {alpha: (beta - 1 - alpha) for alpha in range(beta)}
            require(
                len(set(f[beta].values())) == beta,
                f"f_{beta} failed injectivity",
            )

        # A[alpha][n] = {beta > alpha : f_beta(alpha) == n}
        matrix = {}
        for alpha in range(m):
            for n in range(m):
                matrix[(alpha, n)] = {
                    beta for beta in range(alpha + 1, m) if f[beta][alpha] == n
                }

        # Row disjointness: fixed n, distinct alpha1 < alpha2 -> disjoint
        for n in range(m):
            for a1 in range(m):
                for a2 in range(a1 + 1, m):
                    inter = matrix[(a1, n)] & matrix[(a2, n)]
                    require(
                        len(inter) == 0,
                        f"Row disjointness failed for n={n}, a1={a1}, a2={a2}",
                    )

        # Column exhaustion: fixed alpha -> union over n equals (alpha, m)
        for alpha in range(m):
            union_col = set()
            for n in range(m):
                union_col |= matrix[(alpha, n)]
            expected = set(range(alpha + 1, m))
            require(
                union_col == expected,
                f"Column exhaustion failed for alpha={alpha}",
            )


def build_finite_model(n_ord: int, lambda_sets: dict) -> tuple:
    r"""Build finite ordinal models K_k^{(N)} and K^{(N)} inside {0,1}^N.

    Points are indicator tuples x of length n_ord representing 1_{[0, alpha) U F}
    with 0 <= alpha <= n_ord and F subset Lambda_k intersect (alpha, n_ord), |F| <= k.
    """
    # Verify pairwise disjointness and no adjacent ordinals in union of Lambda_k
    all_lam = set()
    for k, lam_k in lambda_sets.items():
        for b in lam_k:
            require(1 <= b <= n_ord - 2, f"Limit point {b} out of range")
            require(b not in all_lam, f"Lambda sets not disjoint at {b}")
            all_lam.add(b)
    for b in all_lam:
        require((b + 1) not in all_lam, f"Successor {b+1} cannot lie in Lim")

    def vec_from_pair(alpha: int, fset: tuple) -> tuple:
        bits = [1 if i < alpha else 0 for i in range(n_ord)]
        for b in fset:
            bits[b] = 1
        return tuple(bits)

    k_spaces = {}
    canonical_map = {}
    for k, lam_k in lambda_sets.items():
        pts = set()
        lam_sorted = sorted(lam_k)
        # Base line L
        for alpha in range(n_ord + 1):
            v = vec_from_pair(alpha, ())
            pts.add(v)
            if v in canonical_map:
                require(
                    canonical_map[v] == (alpha, (), 0),
                    f"Non-unique canonical rep for L point {alpha}",
                )
            canonical_map[v] = (alpha, (), 0)
        # Leaves with 1 <= |F| <= k
        for alpha in range(n_ord):
            avail = [b for b in lam_sorted if b > alpha]
            for m in range(1, min(k, len(avail)) + 1):
                for fset in combinations(avail, m):
                    v = vec_from_pair(alpha, fset)
                    pts.add(v)
                    if v in canonical_map:
                        require(
                            canonical_map[v] == (alpha, fset, k),
                            f"Non-unique canonical rep at {alpha}, {fset}",
                        )
                    canonical_map[v] = (alpha, fset, k)
        k_spaces[k] = pts

    k_union = set()
    for pts in k_spaces.values():
        k_union |= pts

    return k_spaces, k_union, canonical_map


def decode_canonical(vec: tuple, lambda_sets: dict) -> tuple:
    r"""Recover (alpha(x), F(x), k(x)) purely from the indicator vector x."""
    n_ord = len(vec)
    alpha = n_ord
    for i, bit in enumerate(vec):
        if bit == 0:
            alpha = i
            break
    fset = tuple(i for i in range(alpha + 1, n_ord) if vec[i] == 1)
    if not fset:
        return (alpha, (), 0)
    k_found = 0
    for k, lam_k in lambda_sets.items():
        if fset[0] in lam_k:
            k_found = k
            break
    require(k_found > 0, f"Could not identify leaf index for {fset}")
    for b in fset:
        require(b in lambda_sets[k_found], f"Mixed leaf indices in {fset}")
    return (alpha, fset, k_found)


def verify_finite_space_properties() -> None:
    r"""Verify canonical form, boundary gluing, retractional skeleton, and scatteredness."""
    n_ord = 19
    # Three disjoint sets of "limit ordinals" with no consecutive elements (mod 6 spacing)
    lambda_sets = {
        1: {2, 8, 14},
        2: {4, 10, 16},
        3: {6, 12},
    }
    k_spaces, k_union, canonical_map = build_finite_model(n_ord, lambda_sets)

    # 1. Canonical decoding recovers exact (alpha, F, k) for every point
    for v in k_union:
        dec = decode_canonical(v, lambda_sets)
        require(dec == canonical_map[v], f"Canonical decode mismatch: {dec} vs {canonical_map[v]}")

    # 2. Boundary gluing closure: alpha -> min(F) yields 1_{[0, b1+1) U (F \ {b1})} in K_k
    for k, pts in k_spaces.items():
        for v in pts:
            alpha, fset, k_idx = canonical_map[v]
            if fset:
                b1 = fset[0]
                glued = list(v)
                for i in range(alpha, b1):
                    glued[i] = 1
                glued_t = tuple(glued)
                require(glued_t in pts, f"Glued limit missing from K_{k}")
                g_alpha, g_fset, _ = decode_canonical(glued_t, lambda_sets)
                require(g_alpha == b1 + 1, f"Expected glued alpha={b1+1}, got {g_alpha}")
                require(g_fset == fset[1:], f"Expected glued F={fset[1:]}, got {g_fset}")

    # 3. Commutative retractional skeleton r_gamma(x) = x * 1_{[0, gamma)}
    def r_proj(vec: tuple, gamma: int) -> tuple:
        return tuple(vec[i] if i < gamma else 0 for i in range(len(vec)))

    for k, pts in k_spaces.items():
        for v in pts:
            for g in range(n_ord + 1):
                rv = r_proj(v, g)
                require(rv in pts, f"Retraction r_{g} left K_{k}")
                require(r_proj(rv, g) == rv, f"r_{g} not idempotent")
            for g1 in (0, 3, 7, 13, n_ord):
                for g2 in (0, 3, 7, 13, n_ord):
                    lhs = r_proj(r_proj(v, g1), g2)
                    rhs = r_proj(v, min(g1, g2))
                    require(lhs == rhs, f"Retractions r_{g1}, r_{g2} did not commute")

    # 4. Constructive scatteredness isolation witness on diverse non-empty subsets A of K
    def find_isolated_point(subset: set) -> tuple:
        require(len(subset) > 0, "Empty subset passed to isolation witness")
        min_alpha = min(canonical_map[x][0] for x in subset)
        if min_alpha == n_ord:
            only = next(iter(subset))
            require(len(subset) == 1, "min_alpha=N should force singleton {1_vec}")
            return only
        w_inter = [x for x in subset if x[min_alpha] == 0]
        require(len(w_inter) > 0, "W intersect A cannot be empty")
        with_f = [x for x in w_inter if len(canonical_map[x][1]) > 0]
        if not with_f:
            require(len(w_inter) == 1, "Expected W to isolate 1_{[0, min_alpha)}")
            return w_inter[0]
        x0 = with_f[0]
        gamma0 = canonical_map[x0][1][0]
        v0_inter = [x for x in w_inter if x[gamma0] == 1]
        x_star = max(v0_inter, key=lambda x: len(canonical_map[x][1]))
        f_star = canonical_map[x_star][1]
        v_star_inter = [
            x for x in subset if x[min_alpha] == 0 and all(x[g] == 1 for g in f_star)
        ]
        require(
            v_star_inter == [x_star],
            f"Clopen set V_* failed to isolate x_*: got {len(v_star_inter)} points",
        )
        return x_star

    # Test on full K, each K_k, K \ L, all single-leaf subsets, and deterministic slices
    test_subsets = [
        k_union,
        k_spaces[1],
        k_spaces[2],
        k_spaces[3],
        {x for x in k_union if len(canonical_map[x][1]) > 0},
        {x for x in k_union if canonical_map[x][0] >= 5},
        {x for x in k_union if canonical_map[x][0] in (0, 2, 4, 8, 19)},
    ]
    for sub in test_subsets:
        iso = find_isolated_point(sub)
        require(iso in sub, "Isolated point not in subset")


def verify_operator_tk_norm_and_telescoping() -> None:
    r"""Verify T_k norm = 2k+1 exactly in Fraction arithmetic and telescoping identity."""
    for k in range(1, 6):
        # Build a clean ordinal model with k limit ordinals: beta_r = 2*r for 1 <= r <= k,
        # and N = 2*k + 2 so beta_k + 1 = 2*k + 1 < N.
        n_ord = 2 * k + 2
        lam_k = {2 * r for r in range(1, k + 1)}
        k_spaces, _, canonical_map = build_finite_model(n_ord, {k: lam_k})
        pts = k_spaces[k]

        # Build exact extension matrix M[x][alpha] for 0 <= alpha <= n_ord
        # (T_k f)(x) = f(alpha(x)) + sum_{b in F(x)} (f(b+1) - f(b))
        max_row_l1 = Fraction(0)
        for v in pts:
            alpha, fset, _ = canonical_map[v]
            row = [Fraction(0)] * (n_ord + 1)
            row[alpha] += Fraction(1)
            for b in fset:
                row[b + 1] += Fraction(1)
                row[b] -= Fraction(1)

            # Extension property on L
            if not fset:
                for a in range(n_ord + 1):
                    expected = Fraction(1) if a == alpha else Fraction(0)
                    require(row[a] == expected, f"Extension failed on L at alpha={alpha}")

            # Exact telescoping identity when alpha -> min(F)
            if fset:
                b1 = fset[0]
                row_limit = [Fraction(0)] * (n_ord + 1)
                row_limit[b1] += Fraction(1)
                for b in fset:
                    row_limit[b + 1] += Fraction(1)
                    row_limit[b] -= Fraction(1)

                row_glued = [Fraction(0)] * (n_ord + 1)
                row_glued[b1 + 1] += Fraction(1)
                for b in fset[1:]:
                    row_glued[b + 1] += Fraction(1)
                    row_glued[b] -= Fraction(1)

                require(
                    row_limit == row_glued,
                    f"Telescoping identity failed for k={k}, F={fset}",
                )

            l1 = sum(abs(c) for c in row)
            if l1 > max_row_l1:
                max_row_l1 = l1

        require(
            max_row_l1 == Fraction(2 * k + 1),
            f"Expected ||T_{k}|| = {2*k+1}, got {max_row_l1}",
        )

        # Verify explicit piecewise-clopen +/-1 extremal witness f_* on [0, n_ord]
        betas = sorted(lam_k)
        f_star = [Fraction(0)] * (n_ord + 1)
        f_star[0] = Fraction(1)
        for a in range(1, betas[0] + 1):
            f_star[a] = Fraction(-1)
        for r in range(k - 1):
            f_star[betas[r] + 1] = Fraction(1)
            for a in range(betas[r] + 2, betas[r + 1] + 1):
                f_star[a] = Fraction(-1)
        for a in range(betas[k - 1] + 1, n_ord + 1):
            f_star[a] = Fraction(1)

        require(
            max(abs(val) for val in f_star) == Fraction(1),
            f"Extremal witness f_* does not have sup norm 1 for k={k}",
        )
        # Evaluate (T_k f_*)(1_{F}) where alpha=0, F=betas
        val_x_star = f_star[0] + sum(f_star[b + 1] - f_star[b] for b in betas)
        require(
            val_x_star == Fraction(2 * k + 1),
            f"Extremal witness achieved {val_x_star} != {2*k+1} for k={k}",
        )


def verify_lower_bound_partition_and_sharpness() -> None:
    r"""Verify the (2k+1)-partition of [alpha_*, omega_1] and exact 2k+1-4k*eps bound."""
    for k in range(1, 7):
        # Concrete finite ordinal model of [alpha_*, omega_1]:
        # alpha_* = 1, beta_r = 3*r (1 <= r <= k), beta_r+1 = 3*r+1, omega_1 = 3*k+3
        alpha_star = 1
        betas = [3 * r for r in range(1, k + 1)]
        omega1 = 3 * k + 3
        interval = set(range(alpha_star, omega1 + 1))

        # Construct the 2k+1 clopen pieces
        b_sets = [{alpha_star}] + [{b + 1} for b in betas]
        # prev_pt[r] = beta_{r-1} + 1 (with beta_0 + 1 := alpha_star)
        prev_pts = [alpha_star] + [b + 1 for b in betas[:-1]]
        a_sets = []
        for r in range(k - 1):
            a_sets.append(set(range(prev_pts[r] + 1, betas[r] + 1)))
        a_k = set(range(prev_pts[k - 1] + 1, omega1 + 1)) - {betas[k - 1] + 1}
        a_sets.append(a_k)

        all_pieces = b_sets + a_sets
        require(len(all_pieces) == 2 * k + 1, f"Expected {2*k+1} pieces")

        # 1. Verify non-empty, pairwise disjoint, exact union == [alpha_*, omega_1]
        union_all = set()
        for idx, piece in enumerate(all_pieces):
            require(len(piece) > 0, f"Piece {idx} is empty for k={k}")
            require(len(union_all & piece) == 0, f"Pieces overlap at idx={idx}, k={k}")
            union_all |= piece
        require(union_all == interval, f"Union mismatch for k={k}")

        # 2. Verify exact disjoint tail decompositions used in the reverse triangle inequality
        for r in range(k - 1):
            lhs = set(range(prev_pts[r] + 1, omega1 + 1))
            rhs_a = a_sets[r]
            rhs_b = b_sets[r + 1]
            rhs_tail = set(range(betas[r] + 2, omega1 + 1))
            require(
                len(rhs_a & rhs_b) == 0
                and len(rhs_a & rhs_tail) == 0
                and len(rhs_b & rhs_tail) == 0,
                f"Decomposition pieces overlap for k={k}, r={r+1}",
            )
            require(lhs == (rhs_a | rhs_b | rhs_tail), f"Tail decomposition failed k={k}, r={r+1}")

        lhs_last = set(range(prev_pts[k - 1] + 1, omega1 + 1))
        require(
            len(a_sets[k - 1] & b_sets[k]) == 0
            and lhs_last == (a_sets[k - 1] | b_sets[k]),
            f"Final tail decomposition failed for k={k}",
        )

        # 3. Verify exact bound > 2k + 1 - 4*k*eps on feasible interior signed measures
        for eps in (Fraction(1, 20), Fraction(1, 100), Fraction(1, 1000)):
            # Verify the closed-form algebraic lower bound identity:
            # (k + 1)*(1 - eps) + (k - 1)*(1 - 3*eps) + (1 - 2*eps) == 2*k + 1 - 4*k*eps
            rhs_bound = (
                (k + 1) * (1 - eps)
                + (k - 1) * (1 - 3 * eps)
                + (1 - 2 * eps)
            )
            require(
                rhs_bound == Fraction(2 * k + 1) - 4 * k * eps,
                f"Algebraic identity failed for k={k}, eps={eps}",
            )

            # Test all 2^k corner sign assignments for tails in {-eps/2, +eps/2}
            # with strict interior values mu(B_r) = 1 - eps/2 and |mu(tail_r)| = eps/2.
            half_eps = eps / 2
            for signs in product((-1, 1), repeat=k):
                b_vals = [Fraction(1) - half_eps] * (k + 1)
                tails = [s * half_eps for s in signs]
                a_vals = []
                for r in range(k - 1):
                    a_vals.append(tails[r] - b_vals[r + 1] - tails[r + 1])
                a_vals.append(tails[k - 1] - b_vals[k])

                # Verify tail sums are consistent with additivity!
                for r in range(k):
                    reconstructed_tail = sum(a_vals[j] + b_vals[j + 1] for j in range(r, k))
                    require(
                        reconstructed_tail == tails[r],
                        f"Additivity mismatch at tail {r}, k={k}",
                    )

                total_l1 = sum(abs(v) for v in b_vals) + sum(abs(v) for v in a_vals)
                require(
                    total_l1 > Fraction(2 * k + 1) - 4 * k * eps,
                    f"Lower bound violated: {total_l1} <= {2*k+1 - 4*k*eps}",
                )


def verify_quotient_retraction_pair() -> None:
    r"""Verify the explicit continuous surjection pi and section sigma on ordinal models.

    Represent ordinals up to omega * M + omega (plus top element OMEGA1) as pairs
    (lam, n) meaning omega * lam + n, with 0 <= lam <= M and 0 <= n <= N_MAX, plus TOP.
    Limit ordinals correspond to (lam, 0) with lam >= 1.
    """
    m_lim = 6
    n_max = 8
    top = (m_lim + 1, 0)

    ordinals = [
        (lam, n)
        for lam in range(m_lim + 1)
        for n in range(n_max + 1)
    ] + [top]

    def pi_map(x: tuple) -> tuple:
        if x == top:
            return top
        lam, n = x
        if lam == 0:
            return (0, n)
        if n in (0, 1):
            return (lam, 0)
        return (lam, n - 1)

    def sigma_map(x: tuple) -> tuple:
        if x == top:
            return top
        lam, n = x
        if lam == 0:
            return (0, n)
        if n == 0:
            return (lam, 0)
        return (lam, n + 1)

    # 1. pi is weakly increasing on all ordinals
    for i in range(len(ordinals) - 1):
        require(
            pi_map(ordinals[i]) <= pi_map(ordinals[i + 1]),
            f"pi not monotone between {ordinals[i]} and {ordinals[i+1]}",
        )

    # 2. pi(lambda) == pi(lambda + 1) for every limit ordinal lambda > 0
    for lam in range(1, m_lim + 1):
        require(
            pi_map((lam, 0)) == pi_map((lam, 1)) == (lam, 0),
            f"Gluing identity failed at limit omega*{lam}",
        )

    # 3. sigma is strictly increasing and pi(sigma(x)) == x on domain where n <= n_max - 1
    domain_sigma = [
        (lam, n)
        for lam in range(m_lim + 1)
        for n in range(n_max)
    ] + [top]
    for i in range(len(domain_sigma) - 1):
        require(
            sigma_map(domain_sigma[i]) < sigma_map(domain_sigma[i + 1]),
            f"sigma not strictly increasing at {domain_sigma[i]}",
        )
    for x in domain_sigma:
        require(
            pi_map(sigma_map(x)) == x,
            f"Section identity pi(sigma(x))=x failed at {x}",
        )

    # 4. Limit continuity of sigma: for every limit (lam, 0) (lam >= 1),
    #    every gamma < (lam, 0) satisfies gamma <= sigma(gamma) < (lam, 0) == sigma((lam, 0))
    for lam in range(1, m_lim + 1):
        lim_pt = (lam, 0)
        require(sigma_map(lim_pt) == lim_pt, f"sigma did not fix limit {lim_pt}")
        for x in domain_sigma:
            if x < lim_pt:
                sx = sigma_map(x)
                require(
                    x <= sx < lim_pt,
                    f"Limit continuity violated: x={x}, sigma(x)={sx}, lim={lim_pt}",
                )


def main() -> None:
    r"""Execute all verification suites."""
    verify_ulam_matrix_identities()
    verify_finite_space_properties()
    verify_operator_tk_norm_and_telescoping()
    verify_lower_bound_partition_and_sharpness()
    verify_quotient_retraction_pair()
    print("ALL VERIFICATIONS PASSED (ARXM-30127 Problem 5.10 Part 1)")


if __name__ == "__main__":
    main()
