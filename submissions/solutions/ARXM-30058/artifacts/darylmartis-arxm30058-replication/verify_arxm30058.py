r"""Independent replication check for ARXM-30058 (s66lem, PR #2906):
ZFC resolution of Beer's Problem 2 and Cao Questions 3.9, 3.10, 4.7
on the Wijsman topology (arXiv:1609.03119v1).

Written ONLY from SOLUTION.md (the proof text) — no code from the
author's verify.py was read or reused. Methods and models are
deliberately different from the author's verifier:
  - B1: Discrete-Balls Lemma on fresh random finite metric spaces
    (rational line points, tree metrics, L-infinity grids).
  - B2: Finite-Union Universal Isolation Metric (Lemma 2.5) rebuilt
    from the proof on three fresh finite models; metric axioms
    (all N^3 triangle inequalities) plus the exact ball-complement
    identity closedBall_d(q_u, 1) = X \\ U(u) for every tuple u.
  - B3: Zero-Delta Isolation Lemma (Lemma 1.1): the gamma-perturbation
    bound, F' in W, and the small-ball contradiction step, on fresh
    random finite models.
  - B4: Stationary winning tactic (Theorem 1) simulated on Q cap [0,2]
    with rho = d = |.| (the author's simulation used R with an
    incomplete phi-metric); Delta computed exactly via interval
    subtraction; adversarial random beta; Claim 1.2 contraction,
    geometric confinement, and limit-region hitting/missing checked.
  - B5: Theorem 3 meager-cover witness mechanics on a finite model:
    the F-construction landing in W cap H_k, and the empty
    intersection of the H_k by brute-force enumeration.

All arithmetic is exact (fractions.Fraction). Seeded RNG for
reproducibility. Standalone stdlib-only; run with `python3 -O -W error`.
"""

import itertools
import random
from fractions import Fraction as Fr

CHECKS = [0]


def check(cond, msg):
    CHECKS[0] += 1
    if not cond:
        raise AssertionError(msg)


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


RNG = random.Random(20261202)


# ============================================================================
# B1: Discrete-Balls Lemma (Lemma 2.3) on fresh random finite metric spaces
# ============================================================================

def line_metric(points):
    return lambda a, b: abs(a - b)


def tree_metric(edges):
    """edges: dict (u,v) -> Fraction length, undirected tree. Returns dist fn."""
    adj = {}
    for (u, v), w in edges.items():
        adj.setdefault(u, []).append((v, w))
        adj.setdefault(v, []).append((u, w))

    def dist(a, b):
        # BFS/Dijkstra on a tree (unique path); simple DFS with costs.
        stack = [(a, Fr(0))]
        seen = {a}
        while stack:
            node, d = stack.pop()
            if node == b:
                return d
            for nb, w in adj.get(node, []):
                if nb not in seen:
                    seen.add(nb)
                    stack.append((nb, d + w))
        raise ValueError("disconnected")

    return dist


def linf_metric(a, b):
    return max(abs(a[0] - b[0]), abs(a[1] - b[1]))


def discrete_balls_check(points, rho, Q, delta0, label):
    """Verify Lemma 2.3's conclusions on a finite model:
    (a) balls B_rho(q, r_q) pairwise disjoint;
    (b) for every z, B_rho(z, s_z/4) meets at most one ball,
    where s_z = min distance from z to Q \\ {z} (Q closed discrete,
    so such an s_z > 0 exists for every z)."""
    r_q = {}
    for q in Q:
        others = [rho(q, q2) for q2 in Q if q2 != q]
        require(len(others) > 0, f"{label}: Q needs >= 2 points")
        require(min(others) > 0, f"{label}: Q has duplicate points")
        r_q[q] = min(delta0 / Fr(4), min(others) / Fr(4))
    for q1, q2 in itertools.combinations(Q, 2):
        check(rho(q1, q2) >= r_q[q1] + r_q[q2],
              f"{label}: balls around {q1},{q2} overlap")
    for z in points:
        others = [rho(z, q) for q in Q if q != z]
        if not others:
            continue
        s_z = min(others)
        rad = s_z / Fr(4)
        hits = [q for q in Q if rho(z, q) < rad + r_q[q]]
        check(len(hits) <= 1,
              f"{label}: B(z, s_z/4) at z={z} hits {hits}")
    return r_q


def test_b1():
    # Model family 1: random rational points on a line, |.| metric.
    for trial in range(20):
        n = RNG.randint(6, 14)
        pts = sorted({Fr(RNG.randint(0, 40), RNG.choice([1, 2, 4]))
                      for _ in range(n)})
        if len(pts) < 6:
            continue
        Q = RNG.sample(pts, RNG.randint(2, len(pts) - 1))
        delta0 = Fr(RNG.randint(1, 4), RNG.choice([1, 2, 4]))
        discrete_balls_check(pts, line_metric(pts), Q, delta0,
                             f"B1-line-{trial}")
    # Model family 2: random tree metrics.
    for trial in range(15):
        # random rooted tree: nodes 0..n-1, parent of i is uniform in [0, i).
        n = RNG.randint(6, 12)
        edges = {}
        for i in range(1, n):
            p = RNG.randint(0, i - 1)
            edges[(p, i)] = Fr(RNG.randint(1, 3), RNG.choice([1, 2]))
        rho = tree_metric(edges)
        pts = list(range(n))
        Q = RNG.sample(pts, RNG.randint(2, n - 1))
        delta0 = Fr(RNG.randint(1, 3), 2)
        discrete_balls_check(pts, rho, Q, delta0, f"B1-tree-{trial}")
    # Model family 3: random subsets of an L-infinity grid.
    for trial in range(15):
        grid = [(Fr(i, 2), Fr(j, 2)) for i in range(7) for j in range(7)]
        pts = RNG.sample(grid, RNG.randint(8, 20))
        Q = RNG.sample(pts, RNG.randint(2, len(pts) - 1))
        delta0 = Fr(RNG.randint(1, 3), 2)
        discrete_balls_check(pts, linf_metric, Q, delta0, f"B1-linf-{trial}")
    print(f"B1 Discrete-Balls Lemma: {CHECKS[0]} checks so far, all pass")

# ============================================================================
# B2: Finite-Union Universal Isolation Metric (Lemma 2.5)
# ============================================================================

def build_isolation_metric(points, rho, W1, W2, delta0, base_levels, Q):
    """Rebuild Lemma 2.5's metric d from the proof text on a finite model.
    base_levels: list of families B_n, each a list of nonempty subsets of W1.
    Q: list of points in W2, |Q| >= |J| where J = tuples of length <= 2
    over the indexed atoms. Returns (d, J, q_of, U_of, r_q)."""
    # separation hypothesis: rho(W1, W2) >= 2*delta0
    for x in W1:
        for y in W2:
            require(rho(x, y) >= 2 * delta0,
                    f"B2: separation violated between {x} and {y}")
    # Discrete-Balls radii (Lemma 2.3)
    r_q = {}
    for q in Q:
        others = [rho(q, q2) for q2 in Q if q2 != q]
        require(min(others) > 0, "B2: Q has duplicate points")
        r_q[q] = min(delta0 / Fr(4), min(others) / Fr(4))
    for q1, q2 in itertools.combinations(Q, 2):
        require(rho(q1, q2) >= r_q[q1] + r_q[q2], "B2: balls overlap")
    # Indexed atoms and the tuple set J (length 1 and 2).
    atoms = []
    for n_idx, family in enumerate(base_levels, start=1):
        for U in family:
            require(len(U) > 0 and set(U).issubset(set(W1)),
                    "B2: basic set must lie in W1'")
            atoms.append((n_idx, frozenset(U)))
    J = [(a,) for a in atoms]
    for a, b in itertools.combinations(atoms, 2):
        J.append((a, b))
    require(len(J) <= len(Q), "B2: insufficient Q points to inject J")
    q_of = {u: Q[i] for i, u in enumerate(J)}
    U_of = {u: frozenset().union(*[item[1] for item in u]) for u in J}

    def psi(u, z):
        q = q_of[u]
        return min(Fr(1), rho(z, q) / r_q[q])

    def h(u, z):
        r_len = len(u)
        sum_n = sum(item[0] for item in u)
        w = Fr(1, 1 << (r_len + sum_n))
        vals = []
        for (_, U) in u:
            # rho(z, X \\ U): min distance to a point outside U
            outside = [rho(z, p) for p in points if p not in U]
            require(outside, "B2: X \\ U empty")
            vals.append(min(Fr(1), min(outside)))
        return w * max(vals)

    def g(u, z):
        return psi(u, z) + h(u, z)

    # Precompute g_u(z) once (the metric calls d() O(N^3) times below).
    g_table = {}
    for u in J:
        for z in points:
            g_table[(u, z)] = g(u, z)

    def d(x, y):
        best = min(Fr(1), rho(x, y))
        for u in J:
            diff = abs(g_table[(u, x)] - g_table[(u, y)])
            if diff > best:
                best = diff
        return best

    return d, J, q_of, U_of, r_q


def verify_isolation_model(points, rho, W1, W2, delta0, base_levels, Q,
                           label):
    d, J, q_of, U_of, r_q = build_isolation_metric(
        points, rho, W1, W2, delta0, base_levels, Q)
    n = len(points)
    # (i) metric axioms: all N^3 triangle inequalities, exact.
    for x in points:
        check(d(x, x) == 0, f"{label}: d(x,x) != 0 at {x}")
        for y in points:
            if x != y:
                check(d(x, y) > 0, f"{label}: d(x,y) <= 0 for {x},{y}")
            check(d(x, y) == d(y, x), f"{label}: asymmetry at {x},{y}")
    for x in points:
        for y in points:
            for z in points:
                check(d(x, y) <= d(x, z) + d(z, y),
                      f"{label}: triangle failed at {x},{z},{y}")
    # (ii) d >= min(1, rho) (compatibility lower bound from the proof).
    for x in points:
        for y in points:
            check(d(x, y) >= min(Fr(1), rho(x, y)),
                  f"{label}: d < min(1,rho) at {x},{y}")
    # (iii) exact ball-complement identity for every tuple u.
    for u in J:
        q = q_of[u]
        U = U_of[u]
        ball = frozenset(z for z in points if d(q, z) <= 1)
        complement = frozenset(z for z in points if z not in U)
        check(ball == complement,
              f"{label}: closedBall_d(q_u,1) != X \\ U(u) for u={u}: "
              f"ball={sorted(ball, key=str)} complement={sorted(complement, key=str)}")
    return len(J)


def test_b2():
    # Model L: rationals on a line, step 1/8.
    pts = [Fr(k, 8) for k in range(33)]  # 0 .. 4
    W1 = [p for p in pts if p <= 1]
    W2 = [p for p in pts if p >= 2]
    B1 = [frozenset({Fr(0)}), frozenset({Fr(1, 2)}), frozenset({Fr(1)})]
    B2 = [frozenset({Fr(0), Fr(1, 2)}), frozenset({Fr(1, 2), Fr(1)})]
    Q = [p for p in W2]
    nj = verify_isolation_model(pts, line_metric(pts), W1, W2, Fr(1, 4),
                                [B1, B2], Q, "B2-line")
    print(f"B2-line: {nj} tuples, metric + ball identity verified")
    # Model G: L-infinity grid.
    grid = [(Fr(i, 2), Fr(j, 2)) for i in range(7) for j in range(7)]
    W1 = [p for p in grid if p[0] <= 1]
    W2 = [p for p in grid if p[0] >= 2]
    B1 = [frozenset({(Fr(0), Fr(0))}), frozenset({(Fr(1, 2), Fr(1))}),
          frozenset({(Fr(1), Fr(1, 2))})]
    B2 = [frozenset({(Fr(0), Fr(0)), (Fr(1, 2), Fr(1))}),
          frozenset({(Fr(1, 2), Fr(1)), (Fr(1), Fr(1, 2))})]
    Q = [p for p in W2]
    nj = verify_isolation_model(grid, linf_metric, W1, W2, Fr(1, 4),
                                [B1, B2], Q, "B2-linf")
    print(f"B2-linf: {nj} tuples, metric + ball identity verified")
    # Model T: tree metric.
    edges = {(0, 1): Fr(1, 2), (0, 2): Fr(1, 2),
             (1, 3): Fr(1, 2), (1, 4): Fr(1, 2),
             (2, 5): Fr(1, 2), (2, 6): Fr(1, 2),
             (3, 7): Fr(1, 2), (3, 8): Fr(1, 2),
             (5, 9): Fr(1, 2), (5, 10): Fr(1, 2),
             (6, 11): Fr(1, 2), (6, 12): Fr(1, 2)}
    rho = tree_metric(edges)
    pts = list(range(13))
    W1 = [0, 1, 3, 4]
    W2 = [5, 6, 9, 10, 11, 12]
    B1 = [frozenset({0}), frozenset({1})]
    B2 = [frozenset({0, 1})]
    Q = W2
    nj = verify_isolation_model(pts, rho, W1, W2, Fr(1, 4),
                                [B1, B2], Q, "B2-tree")
    print(f"B2-tree: {nj} tuples, metric + ball identity verified")
    print(f"B2 Lemma 2.5: {CHECKS[0]} checks so far, all pass")

# ============================================================================
# B3: Zero-Delta Isolation Lemma (Lemma 1.1) — gamma perturbation
# ============================================================================

def dist_to_set(d, x, S):
    return min(d(x, s) for s in S)


def in_basic_open(d, A, hits, misses):
    """A in W = cap_i U^-(x_i, r_i) cap_j U^+(y_j, s_j) ?
    hits: list of (x, r); misses: list of (y, s). A is a finite set."""
    for (x, r) in hits:
        if not dist_to_set(d, x, A) < r:
            return False
    for (y, s) in misses:
        if not dist_to_set(d, y, A) > s:
            return False
    return True


def random_basic_open(rng, pts, d, k_hits=None, k_miss=None):
    """Random basic open W plus a random finite A in W (or None)."""
    kh = k_hits if k_hits is not None else rng.randint(1, 3)
    km = k_miss if k_miss is not None else rng.randint(0, 2)
    # Build A first: a random small subset, then choose conditions it meets.
    A = set(rng.sample(pts, rng.randint(1, 4)))
    hits = []
    for _ in range(kh):
        # pick a point a in A and a center x near it, radius covering a
        a = rng.choice(sorted(A, key=str))
        x = rng.choice(pts)
        r = d(x, a) + Fr(rng.randint(1, 3), rng.choice([1, 2, 4]))
        hits.append((x, r))
    misses = []
    for _ in range(km):
        y = rng.choice(pts)
        s = dist_to_set(d, y, A)
        if s > 0:
            misses.append((y, s - Fr(rng.randint(1, 3), 8)))
            # s' < d(y, A) so A is in U^+(y, s')
            if misses[-1][1] < 0:
                misses[-1] = (y, Fr(0))
    if not in_basic_open(d, A, hits, misses):
        return None
    return A, hits, misses


def test_b3():
    models = []
    # line model: rationals with step 1/8 in [0, 3]
    pts_line = [Fr(k, 8) for k in range(25)]
    models.append(("line", pts_line, line_metric(pts_line)))
    # tree model
    edges = {(0, 1): Fr(1, 2), (0, 2): Fr(1, 2),
             (1, 3): Fr(1, 2), (1, 4): Fr(1, 2),
             (2, 5): Fr(1, 2), (2, 6): Fr(1, 2),
             (3, 7): Fr(1, 4), (3, 8): Fr(1, 4),
             (5, 9): Fr(1, 4), (5, 10): Fr(1, 4)}
    models.append(("tree", list(range(11)), tree_metric(edges)))
    # L-infinity grid model
    grid = [(Fr(i, 2), Fr(j, 2)) for i in range(5) for j in range(5)]
    models.append(("linf", grid, linf_metric))

    tested = 0
    isolated_cases = 0
    for (name, pts, d) in models:
        for trial in range(60):
            got = random_basic_open(RNG, pts, d)
            if got is None:
                continue
            A, hits, misses = got
            F = set(A)
            p = RNG.choice(sorted(F, key=str))
            # gamma as in the proof of Lemma 1.1
            terms = [Fr(1)]
            for (x, r) in hits:
                if d(x, p) < r:
                    terms.append(r - d(x, p))
            for (y, s) in misses:
                terms.append(d(y, p) - s)
            gamma = min(terms)
            check(gamma > 0, f"B3-{name}: gamma <= 0")
            # candidates p' with d(p, p') < gamma, p' != p
            cands = [q for q in pts if q != p and d(p, q) < gamma]
            if not cands:
                # p is isolated in this finite model: lemma holds trivially
                isolated_cases += 1
                continue
            p2 = RNG.choice(cands)
            F2 = (F - {p}) | {p2}
            check(in_basic_open(d, F2, hits, misses),
                  f"B3-{name}: perturbed F' not in W")
            # delta_0 = rho(p, F') > 0 (here rho = d)
            delta0 = min(d(p, z) for z in F2)
            check(delta0 > 0, f"B3-{name}: delta_0 = 0")
            # contradiction step: no open ball around p of radius < delta_0
            # can meet F' (balls are the open sets containing p here)
            for s in [Fr(k, 16) for k in range(1, 16)]:
                if s < delta0:
                    ball = [z for z in pts if d(p, z) < s]
                    check(not any(z in F2 for z in ball),
                          f"B3-{name}: small ball around p meets F'")
            tested += 1
    print(f"B3 Zero-Delta Lemma: {tested} perturbations verified, "
          f"{isolated_cases} isolated cases, {CHECKS[0]} checks so far")


# ============================================================================
# B5: Theorem 3 meager-cover witness mechanics (finite model)
# ============================================================================

def test_b5():
    # Finite line model; reuse the Lemma 2.5 construction with small J.
    pts = [Fr(k, 8) for k in range(33)]  # 0 .. 4
    W1 = [p for p in pts if p <= 1]
    W2 = [p for p in pts if p >= 2]
    B1 = [frozenset({Fr(0)}), frozenset({Fr(1, 2)}), frozenset({Fr(1)})]
    B2 = [frozenset({Fr(0), Fr(1, 2)}), frozenset({Fr(1, 2), Fr(1)})]
    Q = [p for p in W2]
    d, J, q_of, U_of, r_q = build_isolation_metric(
        pts, line_metric(pts), W1, W2, Fr(1, 4), [B1, B2], Q)
    # U* = U(u0) for a length-2 tuple, so |U*| = 3 (non-degenerate cover).
    u0 = J[-1]
    U_star = set(U_of[u0])
    q0 = q_of[u0]
    # Meager cover: U* = M_1 union M_2 union M_3 (arbitrary split).
    U_list = sorted(U_star, key=lambda z: float(z))
    M = [set(U_list[0:1]), set(U_list[1:2]), set(U_list[2:])]
    require(set().union(*M) == U_star, "B5: M_k must cover U*")
    # (a) empty intersection of H_k by brute force over all E subset U*.
    # E in H_k iff exists u with U(u) cap M_k = empty and E subset U(u)
    # (since E finite: E in U^+(q_u,1) iff E cap closedBall(q_u,1) = empty
    #  iff E subset X \\ U(u)... careful: E subset U(u) is equivalent
    #  because closedBall_d(q_u,1) = X \\ U(u)).
    for E in [set(c) for r in range(1, len(U_star) + 1)
              for c in itertools.combinations(U_list, r)]:
        in_all = True
        for k in range(3):
            in_Hk = any(U_of[u].isdisjoint(M[k]) and E.issubset(U_of[u])
                        for u in J)
            if not in_Hk:
                in_all = False
                break
        check(not in_all, f"B5: E={E} lies in all H_k")
    # (b) density witness: for random basic W subset O and A in W, run the
    # proof's F-construction and verify F in W cap U^+(q_u,1) cap O with
    # U(u) cap M_k = empty.
    constructions = 0
    for trial in range(40):
        k = RNG.randint(0, 2)
        # random basic open W inside O: hits inside U*, misses above s_j
        A_pts = RNG.sample(sorted(U_star, key=lambda z: float(z)),
                           RNG.randint(1, 2))
        A = set(A_pts)
        hits = []
        for a in A_pts:
            x = RNG.choice(pts)
            r = line_metric(pts)(x, a) + Fr(RNG.randint(1, 2), 4)
            hits.append((x, r))
        misses = []
        for _ in range(RNG.randint(0, 2)):
            y = RNG.choice(pts)
            s = dist_to_set(line_metric(pts), y, A)
            if s > 0:
                misses.append((y, s - Fr(1, 8)))
        if not in_basic_open(d, A, hits, misses):
            continue
        # also require A in O: d(q0, A) > 1
        if not dist_to_set(d, q0, A) > 1:
            continue
        # proof's construction: G_i, b_i in G_i \\ M_k, U_i in base, u, F
        F_pts = []
        U_is = []
        ok = True
        for (x, r) in hits:
            Gi = [z for z in W1
                  if z in U_star
                  and d(x, z) < r
                  and all(d(y, z) > s for (y, s) in misses)]
            Gi = [z for z in Gi if z not in M[k]]
            if not Gi:
                ok = False
                break
            b = RNG.choice(Gi)
            F_pts.append(b)
            # choose a base atom U_i containing b, inside Gi \\ M_k
            cands = []
            for lvl in (B1, B2):
                for U in lvl:
                    if b in U and set(U).issubset(set(Gi) - M[k]):
                        cands.append(U)
            if not cands:
                ok = False
                break
            U_is.append(RNG.choice(cands))
        if not ok:
            continue
        # tuple u = ((n1,U1),...) with the levels of the chosen atoms
        def level_of(U):
            return 1 if U in B1 else 2
        u = tuple((level_of(U), U) for U in U_is)
        # u must be in J (length <= 2 tuples over atoms) — our J contains
        # all length-1 and length-2 tuples of distinct atoms; if the same
        # atom repeats, J may not contain it; skip those cases.
        if u not in J:
            continue
        F = set(F_pts)
        check(U_of[u].isdisjoint(M[k]),
              f"B5: U(u) meets M_{k}")
        check(dist_to_set(d, q_of[u], F) > 1,
              f"B5: F not in U^+(q_u,1)")
        check(dist_to_set(d, q0, F) > 1, "B5: F not in O")
        check(in_basic_open(d, F, hits, misses),
              "B5: constructed F not in W")
        constructions += 1
    require(constructions >= 3,
            f"B5: only {constructions} F-constructions completed")
    print(f"B5 Theorem 3 witnesses: {constructions} F-constructions, "
          f"{CHECKS[0]} checks so far, all pass")

# ============================================================================
# B4: Stationary winning tactic (Theorem 1) on Q cap [0,2], rho = d = |.|
# ============================================================================

GRID_DEN = 65536  # points are k / 65536 in [0, 2]


def grid_point_in(lo, hi):
    """Random grid point strictly inside (lo, hi), or None."""
    k_min = int(lo * GRID_DEN) + 1
    k_max = int(hi * GRID_DEN) - (1 if hi * GRID_DEN == int(hi * GRID_DEN) else 0)
    # hi is exclusive: largest k with k/DEN < hi
    import math
    k_max = math.ceil(hi * GRID_DEN) - 1
    if k_min > k_max or k_min < 0 or k_max > 2 * GRID_DEN:
        return None
    k_min = max(k_min, 0)
    k_max = min(k_max, 2 * GRID_DEN)
    if k_min > k_max:
        return None
    return Fr(RNG.randint(k_min, k_max), GRID_DEN)


def interval_minus_closed(lo, hi, closed_intervals):
    """Open interval (lo, hi) minus a list of closed [a, b]; returns a list
    of open intervals (l, h). All Fractions."""
    ivs = [(lo, hi)]
    for (a, b) in closed_intervals:
        out = []
        for (l, h) in ivs:
            if b <= l or a >= h:
                out.append((l, h))
                continue
            if l < a:
                out.append((l, min(h, a)))
            if b < h:
                out.append((max(l, b), h))
        ivs = out
    return [(l, h) for (l, h) in ivs if l < h]


def delta_value(p, hits, misses):
    """Delta(p, B) for B a basic open on Q cap [0,2], computed exactly as
    min_i diam({p} u (B_d(x_i, r_i) \\ M)), M = union of closed miss balls.
    (Derived in the replication notes from the proof of Lemma 1.1/Step 2:
    G works iff some B_d(x_i,r_i) \\ M is contained in G.)"""
    M = [(max(Fr(0), y - s), min(Fr(2), y + s)) for (y, s) in misses]
    best = None
    for (x, r) in hits:
        lo = max(Fr(0), x - r)
        hi = min(Fr(2), x + r)
        S = interval_minus_closed(lo, hi, M)
        require(len(S) > 0, f"B4: B_d(x,r) \\ M empty for hit ({x},{r})")
        lo_min = min(l for (l, h) in S)
        hi_max = max(h for (l, h) in S)
        diam = max(hi_max, p) - min(lo_min, p)
        if best is None or diam < best:
            best = diam
    return best


def dist_to_set_Q(d_fn, x, S):
    return min(d_fn(x, s) for s in S)


def absd(a, b):
    return abs(a - b)


def tactic(A, B):
    """Step 2 of Theorem 1, implemented from the proof text.
    A: finite set of Fractions in [0,2]; B = (hits, misses) basic open
    with A in B, k >= 1. Returns (V, info) where V = (hits', misses')
    is the tactic's open neighborhood and info lists per-hit data."""
    hits, misses = B
    require(len(hits) >= 1, "B4: tactic needs k >= 1")
    info = []
    new_hits = []
    for (x, r) in hits:
        # p_i in A cap B_d(x_i, r_i), closest to x_i
        cands = [a for a in A if absd(x, a) < r]
        require(cands, f"B4: A misses hit ball ({x},{r})")
        p = min(cands, key=lambda a: absd(x, a))
        eta = r - absd(x, p)
        require(eta > 0, "B4: eta <= 0")
        Delta = delta_value(p, hits, misses)
        check(Delta > 0, f"B4: Delta = 0 at p={p} (isolated point?)")
        eps = min(eta, Delta) / 6
        D = 2 * eps  # diam of B_d(p, eps) in Q is 2*eps (sup)
        check(D <= min(eta, Delta) / 3, "B4: diameter bound failed")
        new_hits.append((p, eps))
        info.append({"p": p, "eps": eps, "D": D, "eta": eta,
                     "x": x, "r": r, "Delta": Delta})
    new_misses = []
    for (y, s) in misses:
        d_yA = dist_to_set_Q(absd, y, A)
        require(d_yA > s, "B4: A not in U^+(y,s)")
        s2 = (s + d_yA) / 2
        new_misses.append((y, s2))
    V = (new_hits, new_misses)
    # A in V and V subset W(A,B) = B (as basic opens, via ball inclusions)
    for (p, eps) in new_hits:
        check(any(absd(p, a) < eps for a in A),
              "B4: A not in U^-(p,eps)")
    for (y, s2) in new_misses:
        check(dist_to_set_Q(absd, y, A) > s2, "B4: A not in U^+(y,s')")
    return V, info


def in_V(A, V):
    hits, misses = V
    for (p, eps) in hits:
        if not any(absd(p, a) < eps for a in A):
            return False
    for (y, s) in misses:
        if not dist_to_set_Q(absd, y, A) > s:
            return False
    return True


def beta_move(V_prev, A_prev):
    """Adversarial beta: pick finite A' in V_prev, then a basic open B'
    with A' in B' subset V_prev. Returns (A', B')."""
    hits_V, misses_V = V_prev
    A2 = set()
    for (p, eps) in hits_V:
        pt = grid_point_in(p - eps, p + eps)
        if pt is not None and all(absd(y, pt) > s for (y, s) in misses_V):
            A2.add(pt)
        else:
            # fall back to a point of A_prev inside this ball
            cands = [a for a in A_prev
                     if absd(p, a) < eps
                     and all(absd(y, a) > s for (y, s) in misses_V)]
            require(cands, "B4: beta cannot hit a ball of V")
            A2.add(RNG.choice(sorted(cands)))
    # maybe add one extra point of A_prev that lies in V
    if RNG.random() < 0.5 and A_prev:
        extra = [a for a in A_prev if in_V({a}, V_prev)]
        if extra:
            A2.add(RNG.choice(extra))
    A2 = set(A2)
    require(in_V(A2, V_prev), "B4: beta's A' not in V")
    # B': hits U^-(a, delta_a) with B(a,delta_a) subset some B(p,eps);
    # misses U^+(y, s'') with s' <= s'' < d(y, A').
    hits2 = []
    for a in sorted(A2):
        placed = False
        for (p, eps) in hits_V:
            if absd(p, a) < eps:
                hits2.append((a, eps - absd(p, a)))
                placed = True
                break
        require(placed, "B4: beta hit placement failed")
    misses2 = []
    for (y, s) in misses_V:
        d_yA = dist_to_set_Q(absd, y, A2)
        require(d_yA > s, "B4: beta miss violated")
        misses2.append((y, (s + d_yA) / 2))
    B2 = (hits2, misses2)
    require(in_V(A2, B2), "B4: beta's A' not in B'")
    return A2, B2


def beta_first():
    """Random opening move (A0, B0)."""
    npts = RNG.randint(1, 3)
    A0 = set()
    while len(A0) < npts:
        A0.add(Fr(RNG.randint(0, 2 * GRID_DEN), GRID_DEN))
    hits = []
    for a in sorted(A0):
        hits.append((a, Fr(RNG.randint(1, 4), 16)))
    misses = []
    for _ in range(RNG.randint(0, 2)):
        y = Fr(RNG.randint(0, 2 * GRID_DEN), GRID_DEN)
        d_yA = dist_to_set_Q(absd, y, A0)
        if d_yA > 0:
            misses.append((y, d_yA / 2))
    return A0, (hits, misses)


def test_b4(games=3, rounds=6):
    for g in range(games):
        A, B = beta_first()
        history = []  # per round: info list from tactic
        Vs = []
        for n in range(rounds):
            V, info = tactic(A, B)
            history.append(info)
            Vs.append(V)
            if n + 1 < rounds:
                A, B = beta_move(V, A)
        # Claim 1.2: thread continuation + exact 1/3 contraction.
        for n in range(rounds - 1):
            for item in history[n]:
                found = None
                for cand in history[n + 1]:
                    if (absd(item["p"], cand["p"]) < item["eps"]
                            and cand["D"] <= item["D"] / 3):
                        found = cand
                        break
                check(found is not None,
                      f"B4 game {g}: thread lost at round {n+1} "
                      f"from p={item['p']}")
        # Threads: follow from every (l, i) to the last round; verify the
        # limit-region properties (geometric confinement, hitting, missing).
        for l in range(rounds):
            for i0, item0 in enumerate(history[l]):
                q_prev = item0["p"]
                D_prev = item0["D"]
                q_path = [q_prev]
                ok = True
                for n in range(l + 1, rounds):
                    nxt = None
                    for cand in history[n]:
                        if (absd(q_prev, cand["p"]) < D_prev / 2
                                and cand["D"] <= D_prev / 3):
                            nxt = cand
                            break
                    if nxt is None:
                        ok = False
                        break
                    q_path.append(nxt["p"])
                    q_prev, D_prev = nxt["p"], nxt["D"]
                check(ok, f"B4 game {g}: thread ({l},{i0}) lost")
                qN = q_path[-1]
                DN = D_prev
                # geometric sum bound: rho(q_l, q_N) <= (3/2) D_l
                check(absd(item0["p"], qN) <= Fr(3, 2) * item0["D"],
                      f"B4 game {g}: geometric sum bound failed")
                # limit region R = [qN - 3/2 DN, qN + 3/2 DN] inside the
                # hitting ball B_d(x_l, r_l) of round l
                check(absd(item0["x"], qN) + Fr(3, 2) * DN < item0["r"],
                      f"B4 game {g}: limit region escapes hitting ball")
                # ... and inside B_rho(q_l, eta_l)
                check(absd(item0["p"], qN) + Fr(3, 2) * DN < item0["eta"],
                      f"B4 game {g}: limit region escapes eta ball")
                # ... and satisfies every round's missing conditions
                for n in range(rounds):
                    for (y, s2) in Vs[n][1]:
                        check(absd(y, qN) - Fr(3, 2) * DN >= s2,
                              f"B4 game {g}: limit region violates miss "
                              f"at round {n}")
        print(f"B4 game {g}: {rounds} rounds, tactic + threads verified")
    print(f"B4 Theorem 1 tactic: {CHECKS[0]} checks so far, all pass")


# ============================================================================
# main
# ============================================================================

def main():
    test_b1()
    test_b2()
    test_b3()
    test_b5()
    test_b4()
    print(f"ALL INDEPENDENT CHECKS PASS: {CHECKS[0]} checks (B1-B5)")


if __name__ == "__main__":
    main()
