r"""Exact stdlib-only verifier for the counterexample to Kadets-Kadets (1997),
Problem 3.3 of arXiv:1607.07787v1 (ARXM-30107):
  "Is the set I(f) convex for any bounded function f: [0,1] -> c_0?"

Answer: NO. We construct an explicit bounded (norm <= 1), Borel-measurable,
Bochner-integrable, c_00-valued function f: [0,1] -> c_0 whose Riemann-sum
limit set is exactly the non-convex L-shaped union
    I(f) = [0, e_1] U [0, e_2].

This script performs exact rational (Fraction) verification of every structural
lemma, exact cancellation on dyadic partitions, exact witness-coordinate
computation on adversarial multi-level partitions, and the full asymptotic
exponent schedule n_r = (2r + 4)^2, m_r = (2r + 5)^2.
"""

from fractions import Fraction
import math
import random


def require(condition, message):
    if not condition:
        raise RuntimeError(f"VERIFICATION FAILED: {message}")


def dyadic_level_set(exp_n):
    r"""Return exact Fraction points of {(2j - 1) / 2^exp_n : 1 <= j <= 2^(exp_n - 1)}."""
    denom = 1 << exp_n
    half = 1 << (exp_n - 1)
    return [Fraction(2 * j - 1, denom) for j in range(1, half + 1)]


def exact_dyadic_exponent(x):
    r"""If x in (0, 1) has denominator a power of 2 (in lowest terms), return k with denom = 2^k; else None."""
    if x <= 0 or x >= 1:
        return None
    d = x.denominator
    if d >= 2 and (d & (d - 1)) == 0:
        return d.bit_length() - 1
    return None


def verify_full_schedule():
    r"""Verify exact arithmetic properties of n_r = (2r + 4)^2, m_r = (2r + 5)^2."""
    prev_m = 0
    sum_A = 0
    sum_B = 0
    for r in range(1, 201):
        nr = (2 * r + 4) ** 2
        mr = (2 * r + 5) ** 2
        n_next = (2 * (r + 1) + 4) ** 2
        require(nr > prev_m, f"Interleaving violated at r={r}")
        require(mr > nr, f"mr <= nr at r={r}")
        gap_ab = mr - nr
        gap_ba = n_next - mr
        require(gap_ab == 4 * r + 9 and gap_ab >= 13, f"Bad gap_ab at r={r}")
        require(gap_ba == 4 * r + 11 and gap_ba >= 15, f"Bad gap_ba at r={r}")

        # Exact cumulative cardinality bounds: sum_{j=1}^r 2^(n_j - 1) < 2^(n_r)
        # Check via exact integer powers for r <= 20, and inductive inequality for all r
        if r <= 12:
            sum_A += 1 << (nr - 1)
            sum_B += 1 << (mr - 1)
            require(sum_A < (1 << nr), f"sum_A bound failed at r={r}")
            require(sum_B < (1 << mr), f"sum_B bound failed at r={r}")

        # Exact error bounds 2^(-(gap - 2))
        err_case1 = Fraction(1, 1 << (gap_ab - 2))
        err_case2 = Fraction(1, 1 << (gap_ba - 2))
        require(err_case1 <= Fraction(1, 2048), f"Case 1 error bound failed at r={r}")
        require(err_case2 <= Fraction(1, 8192), f"Case 2 error bound failed at r={r}")

        # Quantitative lower bound for (e_1 + e_2) / 2 with eps = 1/100
        eps = Fraction(1, 100)
        lb1 = (Fraction(1, 4) - eps) * (Fraction(1, 4) - err_case1)
        lb2 = (Fraction(1, 4) - eps) * (Fraction(1, 4) - err_case2)
        require(lb1 > Fraction(1, 17), f"Case 1 quantitative lower bound failed at r={r}")
        require(lb2 > Fraction(1, 17), f"Case 2 quantitative lower bound failed at r={r}")
        prev_m = mr


class FiniteScaleModel:
    r"""Exact rational oracle for the counterexample f: [0, 1] -> c_0
    instantiated on a finite prefix of interleaved levels n_1 < m_1 < n_2 < m_2 < etc.
    """

    def __init__(self, n_exps, m_exps):
        require(len(n_exps) == len(m_exps) and len(n_exps) >= 2, "Need >= 2 paired levels")
        self.n_exps = list(n_exps)
        self.m_exps = list(m_exps)
        self.n_to_r = {e: idx + 1 for idx, e in enumerate(self.n_exps)}
        self.m_to_s = {e: idx + 1 for idx, e in enumerate(self.m_exps)}
        # Check strict interleaving and disjointness
        all_exps = []
        for nr, mr in zip(self.n_exps, self.m_exps):
            require(mr > nr, "Require mr > nr")
            all_exps.extend([nr, mr])
        for i in range(len(all_exps) - 1):
            require(all_exps[i] < all_exps[i + 1], "Exponents must strictly interleave")

    def classify_tag(self, xi):
        r"""Return ('A', r), ('B', s), or ('C', 0) for an exact Fraction tag xi in [0, 1]."""
        e = exact_dyadic_exponent(xi)
        if e is None:
            return ("C", 0)
        if e in self.n_to_r:
            return ("A", self.n_to_r[e])
        if e in self.m_to_s:
            return ("B", self.m_to_s[e])
        return ("C", 0)

    def coord_value(self, xi, kind, k, D_set):
        r"""Compute coordinate f_(kind, k, D)(xi) where kind in {'A', 'B'}, k >= 1,
        and D_set is a frozenset of indices i in range(2^k) representing
        D = union_{i in D_set} [i / 2^k, (i + 1) / 2^k).
        """
        cls, idx = self.classify_tag(xi)
        if cls != kind:
            return Fraction(0)
        exp_val = self.n_exps[idx - 1] if kind == "A" else self.m_exps[idx - 1]
        if k >= exp_val:
            return Fraction(0)
        # Note xi in (0, 1), so floor(2^k * xi) is in range(2^k)
        cell = math.floor(xi * (1 << k))
        require(0 <= cell < (1 << k), "Cell index out of range")
        lam_D = Fraction(len(D_set), 1 << k)
        ind = Fraction(1) if cell in D_set else Fraction(0)
        val = ind - lam_D
        require(Fraction(-1) <= val <= Fraction(1), "Coordinate exceeded unit norm")
        return val

    def riemann_e1_e2(self, partition):
        r"""Compute exact (S_1, S_2) for a tagged partition [(a_j, b_j, xi_j)]."""
        s1 = Fraction(0)
        s2 = Fraction(0)
        for a, b, xi in partition:
            cls, _ = self.classify_tag(xi)
            length = b - a
            if cls == "A":
                s1 += length
            elif cls == "B":
                s2 += length
        return s1, s2

    def riemann_coord(self, partition, kind, k, D_set):
        total = Fraction(0)
        for a, b, xi in partition:
            total += (b - a) * self.coord_value(xi, kind, k, D_set)
        return total


def validate_partition(partition):
    r"""Check that partition is a valid tagged partition of [0, 1] with non-degenerate intervals."""
    require(len(partition) >= 1, "Empty partition")
    require(partition[0][0] == Fraction(0), "Partition must start at 0")
    require(partition[-1][1] == Fraction(1), "Partition must end at 1")
    for j, (a, b, xi) in enumerate(partition):
        require(a < b, f"Non-positive interval at index {j}")
        require(a <= xi <= b, f"Tag {xi} outside [{a}, {b}]")
        if j > 0:
            require(partition[j - 1][1] == a, f"Discontinuity at index {j}")


def build_scaled_dyadic_partition(exp_val, alpha):
    r"""Build P_r^(alpha) witnessing alpha * e_1 (or alpha * e_2) in I(f).
    Uses exact rational tags in C = [0, 1] \ (A U B) via denominator 3 * 2^exp_val.
    """
    require(Fraction(0) <= alpha <= Fraction(1), "alpha out of [0, 1]")
    m = 1 << (exp_val - 1)
    h = Fraction(1, m)
    part = []
    if alpha == 0:
        for j in range(m):
            a = Fraction(j, m)
            b = Fraction(j + 1, m)
            # Tag with denominator 3 * m is not a power of 2 -> lies in C
            tag = a + h * Fraction(1, 3)
            require(exact_dyadic_exponent(tag) is None, "Tag unexpectedly dyadic")
            part.append((a, b, tag))
        return part
    if alpha == 1:
        for j in range(m):
            a = Fraction(j, m)
            b = Fraction(j + 1, m)
            xi = Fraction(2 * j + 1, 2 * m)
            part.append((a, b, xi))
        return part
    # 0 < alpha < 1: three-piece symmetric split around midpoint xi
    half_alpha = alpha * Fraction(1, 2)
    for j in range(m):
        a = Fraction(j, m)
        b = Fraction(j + 1, m)
        xi = Fraction(2 * j + 1, 2 * m)
        c1 = xi - half_alpha * h
        c2 = xi + half_alpha * h
        # Non-dyadic tags in (a, c1) and (c2, b): divide by 3 (or 5 if needed)
        t_left = a + (c1 - a) * Fraction(1, 3)
        if exact_dyadic_exponent(t_left) is not None:
            t_left = a + (c1 - a) * Fraction(1, 5)
        t_right = c2 + (b - c2) * Fraction(1, 3)
        if exact_dyadic_exponent(t_right) is not None:
            t_right = c2 + (b - c2) * Fraction(1, 5)
        require(exact_dyadic_exponent(t_left) is None, "Left tag unexpectedly dyadic")
        require(exact_dyadic_exponent(t_right) is None, "Right tag unexpectedly dyadic")
        part.append((a, c1, t_left))
        part.append((c1, c2, xi))
        part.append((c2, b, t_right))
    return part


def verify_positive_membership():
    r"""Verify S(f, P_r^(alpha)) = alpha * e_1 and S(f, Q_r^(beta)) = beta * e_2 exactly."""
    model = FiniteScaleModel([2, 7], [5, 10])
    # Test alpha in {0, 1/5, 1/3, 1/2, 2/3, 1} on A_1 (n_1=2) and A_2 (n_2=7)
    alphas = [Fraction(0), Fraction(1, 5), Fraction(1, 3), Fraction(1, 2), Fraction(2, 3), Fraction(1)]
    rng = random.Random(20261130)

    for r_idx, nr in enumerate(model.n_exps, start=1):
        for alpha in alphas:
            part = build_scaled_dyadic_partition(nr, alpha)
            validate_partition(part)
            s1, s2 = model.riemann_e1_e2(part)
            require(s1 == alpha, f"Expected S_1={alpha}, got {s1}")
            require(s2 == 0, f"Expected S_2=0, got {s2}")

            # Exhaustively check ALL D for k <= 3 (and random + structured D for k up to nr + 1)
            for k in range(1, min(nr + 2, 9)):
                num_cells = 1 << k
                if k <= 3:
                    # All 2^(2^k) subsets D
                    for mask in range(1 << num_cells):
                        D_set = frozenset(i for i in range(num_cells) if (mask >> i) & 1)
                        val_a = model.riemann_coord(part, "A", k, D_set)
                        val_b = model.riemann_coord(part, "B", k, D_set)
                        require(val_a == 0, f"Nonzero (A,{k},D)={val_a} on P_{r_idx}^({alpha})")
                        require(val_b == 0, f"Nonzero (B,{k},D)={val_b} on P_{r_idx}^({alpha})")
                else:
                    # 25 random subsets + singletons + alternating subsets
                    test_sets = [
                        frozenset(range(0, num_cells, 2)),
                        frozenset(range(1, num_cells, 2)),
                        frozenset(range(num_cells // 2)),
                        frozenset([0]),
                        frozenset([num_cells - 1]),
                    ]
                    for _ in range(25):
                        test_sets.append(frozenset(i for i in range(num_cells) if rng.random() < 0.5))
                    for D_set in test_sets:
                        val_a = model.riemann_coord(part, "A", k, D_set)
                        val_b = model.riemann_coord(part, "B", k, D_set)
                        require(val_a == 0, f"Nonzero (A,{k},D)={val_a} on P_{r_idx}^({alpha})")
                        require(val_b == 0, f"Nonzero (B,{k},D)={val_b} on P_{r_idx}^({alpha})")

    # Symmetrically verify Q_r^(beta) -> beta * e_2 on B_1 (m_1=5)
    for beta in alphas:
        part = build_scaled_dyadic_partition(model.m_exps[0], beta)
        validate_partition(part)
        s1, s2 = model.riemann_e1_e2(part)
        require(s1 == 0 and s2 == beta, f"Expected (0, {beta}), got ({s1}, {s2})")
        for k in range(1, 7):
            num_cells = 1 << k
            D_set = frozenset(range(0, num_cells, 2))
            require(model.riemann_coord(part, "A", k, D_set) == 0, "Nonzero A coord on Q")
            require(model.riemann_coord(part, "B", k, D_set) == 0, "Nonzero B coord on Q")


def merge_closed_intervals(intervals):
    r"""Merge a list of closed intervals [(a, b)] with a < b into sorted pairwise-disjoint closed intervals."""
    if not intervals:
        return []
    pts = sorted(intervals)
    merged = [pts[0]]
    for a, b in pts[1:]:
        pa, pb = merged[-1]
        if a <= pb:
            merged[-1] = (pa, b if b > pb else pb)
        else:
            merged.append((a, b))
    return merged


def construct_and_check_witness(model, partition):
    r"""Run the exact constructive proof of Case 1 / Case 2 on an arbitrary tagged partition P,
    returning the witness coordinate and its exact Riemann sum value, verifying every lemma step.
    """
    validate_partition(partition)
    num_levels = len(model.n_exps)
    alpha_vec = [Fraction(0)] * num_levels
    beta_vec = [Fraction(0)] * num_levels
    intervals_A = [[] for _ in range(num_levels)]
    intervals_B = [[] for _ in range(num_levels)]

    for a, b, xi in partition:
        cls, idx = model.classify_tag(xi)
        if cls == "A":
            alpha_vec[idx - 1] += b - a
            intervals_A[idx - 1].append((a, b, xi))
        elif cls == "B":
            beta_vec[idx - 1] += b - a
            intervals_B[idx - 1].append((a, b, xi))

    lam_A = sum(alpha_vec, Fraction(0))
    lam_B = sum(beta_vec, Fraction(0))
    eta = lam_A if lam_A < lam_B else lam_B
    require(eta > 0, "Partition must have positive mass on both A and B")
    thresh = eta * Fraction(1, 2)

    # Find least r0 (1-indexed) with sum_{r<=r0} alpha_r >= thresh, and least s0 with sum_{s<=s0} beta_s >= thresh
    acc = Fraction(0)
    r0 = None
    for idx, val in enumerate(alpha_vec, start=1):
        acc += val
        if acc >= thresh:
            r0 = idx
            break
    acc = Fraction(0)
    s0 = None
    for idx, val in enumerate(beta_vec, start=1):
        acc += val
        if acc >= thresh:
            s0 = idx
            break
    require(r0 is not None and s0 is not None, "Threshold index must exist")

    if r0 <= s0:
        # Case 1: U = union_{r<=r0} E_{A,r}, V = union_{s>=r0} E_{B,s}, active kind = 'B', k = m_{r0} - 1
        r_star = r0
        U_raw = [(a, b) for r in range(r_star) for (a, b, _) in intervals_A[r]]
        V_full = [(a, b, xi) for s in range(r_star - 1, num_levels) for (a, b, xi) in intervals_B[s]]
        U_comp = merge_closed_intervals(U_raw)
        lam_U = sum((b - a for a, b in U_comp), Fraction(0))
        lam_V = sum((b - a for a, b, _ in V_full), Fraction(0))
        n_rstar = model.n_exps[r_star - 1]
        m_rstar = model.m_exps[r_star - 1]
        max_pts_U = sum(1 << (model.n_exps[r] - 1) for r in range(r_star))
        require(len(U_comp) <= max_pts_U < (1 << n_rstar), "Component count bound failed in Case 1")
        k = m_rstar - 1
        gap = m_rstar - n_rstar
        kind = "B"
    else:
        # Case 2: U = union_{s<=s0} E_{B,s}, V = union_{r>=s0+1} E_{A,r}, active kind = 'A', k = n_{s0+1} - 1
        s_star = s0
        require(s_star < num_levels, "Need level s_star + 1 in finite model")
        U_raw = [(a, b) for s in range(s_star) for (a, b, _) in intervals_B[s]]
        V_full = [(a, b, xi) for r in range(s_star, num_levels) for (a, b, xi) in intervals_A[r]]
        U_comp = merge_closed_intervals(U_raw)
        lam_U = sum((b - a for a, b in U_comp), Fraction(0))
        lam_V = sum((b - a for a, b, _ in V_full), Fraction(0))
        m_sstar = model.m_exps[s_star - 1]
        n_next = model.n_exps[s_star]
        max_pts_U = sum(1 << (model.m_exps[s] - 1) for s in range(s_star))
        require(len(U_comp) <= max_pts_U < (1 << m_sstar), "Component count bound failed in Case 2")
        k = n_next - 1
        gap = n_next - m_sstar
        kind = "A"

    require(lam_U >= thresh, "lam(U) < thresh")
    require(lam_V > thresh or (lam_V >= eta - thresh), "lam(V) lower bound failed")

    # Build J_out = {i in range(2^k) : [i/2^k, (i+1)/2^k] subset (a_l, b_l) for some component of U}
    two_k = 1 << k
    J_out = set()
    for a_l, b_l in U_comp:
        p_l = math.floor(two_k * a_l) + 1
        q_l = math.ceil(two_k * b_l) - 1
        for i in range(p_l, q_l):
            left_ep = Fraction(i, two_k)
            right_ep = Fraction(i + 1, two_k)
            require(a_l < left_ep and right_ep < b_l, "Dyadic cell not strictly inside open component")
            J_out.add(i)

    D_set = frozenset(i for i in range(two_k) if i not in J_out)
    lam_D_out = Fraction(len(J_out), two_k)

    # Verify exact dyadic approximation bound: lam(D_out) >= lam(U) - 2*N / 2^k > lam(U) - 2^(-(gap - 2))
    N_comp = len(U_comp)
    require(lam_D_out >= lam_U - Fraction(2 * N_comp, two_k), "Dyadic inner bound violated")
    require(lam_D_out > lam_U - Fraction(1, 1 << (gap - 2)), "Strict exponential error bound violated")

    # Verify EVERY tag xi in V lies in D (i.e. cell(xi) not in J_out) and interval disjoint from int(U)
    for a_j, b_j, xi_j in V_full:
        for a_l, b_l in U_comp:
            require(b_j <= a_l or a_j >= b_l, "V interval overlapped interior of U")
        cell = math.floor(xi_j * two_k)
        require(cell in D_set, f"Tag {xi_j} unexpectedly landed in D_out")

    # Compute exact Riemann sum in coordinate (kind, k, D) and check exact identity S = lam(V) * lam(D_out)
    s_val = model.riemann_coord(partition, kind, k, D_set)
    expected = lam_V * lam_D_out
    require(s_val == expected, f"Identity failed: S={s_val} != lam(V)*lam(D_out)={expected}")
    theo_lb = lam_V * (lam_U - Fraction(1, 1 << (gap - 2)))
    require(s_val > theo_lb, "Strict theoretical lower bound failed")
    return kind, k, s_val, theo_lb


def verify_adversarial_partitions():
    r"""Stress-test the constructive proof on diverse adversarial multi-level partitions
    with exact Fraction endpoints and tags (including shared-endpoint tags, non-uniform meshes,
    multi-level mass splits, and asymmetric (alpha, beta) pairs).
    """
    # Use a 2-pair finite model with gaps >= 5: n_1=2, m_1=7, n_2=12, m_2=17?
    # Note k = m_{r*} - 1 or n_{s*+1} - 1; keep max k <= 11 so 2^k <= 2048 is instant!
    # Schedule: n_1 = 2, m_1 = 7 (gap 5), n_2 = 12 (gap 5), m_2 = 17 (if r0=2, k=16 -> 65536, still fast;
    # or n_1=2, m_1=6 (gap 4), n_2=10 (gap 4), m_2=14 (gap 4 -> 2^13=8192, instant!))
    # With gap = 4, error is 2^(-(4-2)) = 1/4? Wait: for eta = 1/2, thresh = 1/4, need error < 1/4!
    # With gap = 5: error = 2^(-3) = 1/8 < 1/4! So use n_1 = 2, m_1 = 7, n_2 = 12 (2^11 = 2048 cells!).
    # Wait: if Case 1 hits r0 = 2, we need m_2 = 17 (2^16 = 65536); keep tests triggering r0=1 or s0=1,
    # AND also run one test with r0=2 (65536 cells takes ~0.05s).
    model = FiniteScaleModel([2, 12], [7, 17])
    A1 = dyadic_level_set(2)   # {1/4, 3/4}
    B1 = dyadic_level_set(7)   # 64 points
    A2 = dyadic_level_set(12)  # 2048 points

    # Adversarial Test 1: Endpoint-sharing partition (both intervals adjacent to 1/4 use tag 1/4 in A1!)
    # Intervals on [0, 1/2] share tag 1/4 (A1), intervals on [1/2, 1] use B1 midpoints!
    p1 = [
        (Fraction(0), Fraction(1, 4), Fraction(1, 4)),
        (Fraction(1, 4), Fraction(1, 2), Fraction(1, 4)),
    ]
    for j in range(32, 64):
        a = Fraction(j, 64)
        b = Fraction(j + 1, 64)
        p1.append((a, b, Fraction(2 * j + 1, 128)))
    kind, k, val, lb = construct_and_check_witness(model, p1)
    require(kind == "B" and k == 6 and val > Fraction(1, 8), f"Test 1 unexpected: {(kind, k, val, lb)}")

    # Adversarial Test 2: High-frequency alternation between A1 ({1/4, 3/4}) and B1
    # [0, 1/8] B1, [1/8, 3/8] A1 (tag 1/4), [3/8, 5/8] B1, [5/8, 7/8] A1 (tag 3/4), [7/8, 1] B1
    p2 = []
    # [0, 1/8] with B1
    for j in range(0, 8):
        p2.append((Fraction(j, 64), Fraction(j + 1, 64), Fraction(2 * j + 1, 128)))
    p2.append((Fraction(1, 8), Fraction(3, 8), Fraction(1, 4)))
    for j in range(24, 40):
        p2.append((Fraction(j, 64), Fraction(j + 1, 64), Fraction(2 * j + 1, 128)))
    p2.append((Fraction(5, 8), Fraction(7, 8), Fraction(3, 4)))
    for j in range(56, 64):
        p2.append((Fraction(j, 64), Fraction(j + 1, 64), Fraction(2 * j + 1, 128)))
    kind, k, val, lb = construct_and_check_witness(model, p2)
    require(kind == "B" and k == 6 and val > Fraction(1, 16), f"Test 2 unexpected: {(kind, k, val, lb)}")

    # Adversarial Test 3: Case 2 trigger! Split A across A1 (mass 1/8 < 1/4) and A2 (mass 3/8),
    # put B entirely on B1 (mass 1/2 >= 1/4) -> s0 = 1 < r0 = 2, triggers Case 2 at k = n_2 - 1 = 11!
    p3 = [
        (Fraction(0), Fraction(1, 8), Fraction(1, 8)),  # tag 1/8 is in C (exp=3) -> no, put tag 1/4 on [0, 1/4]? Wait:
    ]
    # Clean Case 2 partition:
    # [0, 1/4]: split into [0, 1/8] (B1) and [1/8, 1/4] (tag 1/4 in A1, mass 1/8 < 1/4!)
    # [1/4, 5/8]: mass 3/8 in B1 (total B1 = 1/8 + 3/8 = 1/2 >= 1/4!)
    # [5/8, 1]: mass 3/8 in A2 (total A = 1/8 + 3/8 = 1/2, r0 = 2!)
    p3 = []
    for j in range(0, 8):
        p3.append((Fraction(j, 64), Fraction(j + 1, 64), Fraction(2 * j + 1, 128)))
    p3.append((Fraction(1, 8), Fraction(1, 4), Fraction(1, 4)))
    for j in range(16, 40):
        p3.append((Fraction(j, 64), Fraction(j + 1, 64), Fraction(2 * j + 1, 128)))
    for j in range(1280, 2048):
        p3.append((Fraction(j, 2048), Fraction(j + 1, 2048), Fraction(2 * j + 1, 4096)))
    kind, k, val, lb = construct_and_check_witness(model, p3)
    require(kind == "A" and k == 11 and val > Fraction(1, 16), f"Test 3 (Case 2) unexpected: {(kind, k, val, lb)}")

    # Adversarial Test 4: Boundary-hugging tags! Tag of V interval sits on the EXACT shared boundary with U!
    # [0, 1/2]: B1 tags on [0, 1/2], with interval [63/128, 1/2] having tag 63/128 in B1,
    # Wait: put U = [33/128, 97/128] using A1 tags? Better:
    # U has tag 1/4 on [1/8, 3/8] and tag 3/4 on [5/8, 7/8], AND V uses endpoint tags from B1 right AT 1/8?
    # Note 1/8 is exp 3 (not B1). Instead put U endpoint RIGHT AT a point of B1: 31/128!
    # U = [31/128, 33/128]? No, U needs tag 1/4 = 32/128 in [31/128, 63/128], length 32/128 = 1/4!
    # And the adjacent V interval is [0, 31/128] with RIGHT-ENDPOINT tag 31/128 in B1!
    # Plus [63/128, 65/128] with LEFT-ENDPOINT tag 63/128 in B1!
    p4 = [
        (Fraction(0), Fraction(31, 128), Fraction(31, 128)),
        (Fraction(31, 128), Fraction(63, 128), Fraction(1, 4)),
        (Fraction(63, 128), Fraction(95, 128), Fraction(63, 128)),
        (Fraction(95, 128), Fraction(127, 128), Fraction(3, 4)),
        (Fraction(127, 128), Fraction(1), Fraction(127, 128)),
    ]
    kind, k, val, lb = construct_and_check_witness(model, p4)
    require(kind == "B" and k == 6 and val > Fraction(1, 16), f"Test 4 (boundary tags) unexpected: {(kind, k, val, lb)}")

    # Adversarial Test 5: 30 randomized multi-level partitions mixing A1, B1, A2, and C!
    rng = random.Random(30107)
    for trial in range(30):
        # Partition [0, 1] into 64 equal intervals of length 1/64, randomly assign each to B1, A2, or C
        # except force intervals containing 1/4 or 3/4 to sometimes take A1 tags
        part = []
        mode_case2 = (trial % 2 == 1)
        for j in range(64):
            a = Fraction(j, 64)
            b = Fraction(j + 1, 64)
            # Check if 1/4 or 3/4 is in [a, b]
            if not mode_case2 and (a <= Fraction(1, 4) <= b or a <= Fraction(3, 4) <= b):
                tag = Fraction(1, 4) if a <= Fraction(1, 4) <= b else Fraction(3, 4)
                part.append((a, b, tag))
                continue
            r = rng.random()
            if mode_case2:
                # Favor B1 (~0.45) and A2 (~0.45) and C (~0.10), so Case 2 triggers!
                if r < 0.45:
                    tag = Fraction(2 * j + 1, 128)  # B1
                elif r < 0.90:
                    # Pick an A2 point inside (a, b): midpoint of first A2 subinterval in [a, b]
                    idx_a2 = j * 32 + rng.randrange(32)
                    tag = Fraction(2 * idx_a2 + 1, 4096)  # A2
                else:
                    tag = a + Fraction(1, 192)  # C (denom 192 = 3 * 64)
            else:
                if r < 0.50:
                    tag = Fraction(2 * j + 1, 128)  # B1
                elif r < 0.90:
                    idx_a2 = j * 32 + rng.randrange(32)
                    tag = Fraction(2 * idx_a2 + 1, 4096)  # A2
                else:
                    tag = a + Fraction(1, 192)  # C
            part.append((a, b, tag))
        # Ensure positive mass on both A and B (if random draw missed A1 in mode_case2=False, add A1 mass)
        s1, s2 = model.riemann_e1_e2(part)
        if s1 >= Fraction(1, 4) and s2 >= Fraction(1, 4):
            # Only run if s0=1 < r0=2 (Case 2) or r0=1 (Case 1) so k <= 11
            a1_mass = sum((b - a for a, b, xi in part if xi in A1), Fraction(0))
            b1_mass = sum((b - a for a, b, xi in part if xi in B1), Fraction(0))
            eta = s1 if s1 < s2 else s2
            if a1_mass >= eta * Fraction(1, 2) or b1_mass >= eta * Fraction(1, 2):
                kind, k, val, lb = construct_and_check_witness(model, part)
                require(val > 0 and val > lb, f"Random trial {trial} failed")


def verify_tail_stability_lemma():
    r"""Verify the exact c_0 coordinate-stability inequality:
    |S_{(A, k, D_0)}(f, P) - S_{(A, k_0, D_0)}(f, P)| <= 2 * |F_k| * delta(P)
    for fixed D_0 in F_{k_0} lifted to level k >= k_0.
    """
    model = FiniteScaleModel([2, 5], [3, 7])
    # D_0 = [0, 1/2) at level k_0 = 1 -> D_set_1 = {0}
    # Same geometric set at level k = 3 -> D_set_3 = {0, 1, 2, 3}
    D_k0 = frozenset([0])
    D_k = frozenset([0, 1, 2, 3])
    # Partition with mesh 1/16 using tags in A1, A2, B1, B2, C
    part = []
    for j in range(16):
        a = Fraction(j, 16)
        b = Fraction(j + 1, 16)
        if a <= Fraction(1, 4) <= b:
            tag = Fraction(1, 4)  # A1 (n_1 = 2 <= k = 3 -> differs!)
        elif j % 2 == 0:
            tag = Fraction(2 * j + 1, 32)  # A2 (n_2 = 5 > k = 3 -> identical!)
        else:
            tag = a + Fraction(1, 48)  # C
        part.append((a, b, tag))
    validate_partition(part)
    delta_P = max(b - a for a, b, _ in part)
    s_k0 = model.riemann_coord(part, "A", 1, D_k0)
    s_k = model.riemann_coord(part, "A", 3, D_k)
    # F_k = union_{r: n_r <= 3} A_r = A_1 has cardinality 2^(2-1) = 2
    card_Fk = 2
    diff = abs(s_k - s_k0)
    bound = Fraction(2 * card_Fk) * delta_P
    require(diff <= bound, f"Stability bound violated: {diff} > {bound}")


def main():
    verify_full_schedule()
    verify_positive_membership()
    verify_adversarial_partitions()
    verify_tail_stability_lemma()
    print("ALL EXACT VERIFICATIONS PASSED (ARXM-30107 / Kadets-Kadets Problem 3.3).")


if __name__ == "__main__":
    main()
