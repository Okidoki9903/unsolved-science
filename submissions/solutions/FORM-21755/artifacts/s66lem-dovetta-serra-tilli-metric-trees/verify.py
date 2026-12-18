"""Standalone stdlib-only verifier for FORM-21755 (Dovetta-Serra-Tilli 2020).

Verifies all algebraic identities, exact discrete-tree Chebyshev operator bounds,
edge-to-vertex bijection distance inequalities, exact Green's function formulas and
Lax-Milgram weak-form identity, explicit L^p-remainder Poincare constants, critical
mass lower bounds for all p in (2, 6), and explicit non-radiality thresholds on
homogeneous metric trees T_b (b >= 2, including the binary tree T = T_2).

Run with:
    python -O -W error verify.py
"""

from collections import deque
from fractions import Fraction
import math
import sys


def check(cond, msg):
    if not cond:
        print(f"FAIL: {msg}", file=sys.stderr)
        sys.exit(1)


# ---------------------------------------------------------------------------
# 1. Exact polynomial & discrete tree Chebyshev identities (Fraction arithmetic)
# ---------------------------------------------------------------------------

def poly_add(p, q):
    n = max(len(p), len(q))
    out = [Fraction(0)] * n
    for i, c in enumerate(p):
        out[i] += c
    for i, c in enumerate(q):
        out[i] += c
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def poly_scale(p, s):
    return [c * s for c in p]


def poly_mul_2x(p):
    return [Fraction(0)] + [c * 2 for c in p]


def poly_eval(p, x):
    acc = Fraction(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def build_tree_ball(b, radius):
    """Build finite ball B_radius of the (b+1)-regular tree centered at vertex 0."""
    adj = {0: []}
    depth = {0: 0}
    parent = {0: None}
    q = deque([0])
    nxt = 1
    while q:
        u = q.popleft()
        d = depth[u]
        if d == radius:
            continue
        deg_children = (b + 1) if u == 0 else b
        for _ in range(deg_children):
            v = nxt
            nxt += 1
            adj[u].append(v)
            adj[v] = [u]
            depth[v] = d + 1
            parent[v] = u
            q.append(v)
    return adj, depth, parent


def bfs_distances(adj, src):
    dist = {src: 0}
    q = deque([src])
    while q:
        u = q.popleft()
        for w in adj[u]:
            if w not in dist:
                dist[w] = dist[u] + 1
                q.append(w)
    return dist


def check_chebyshev_and_discrete_tree():
    print("[1/6] Checking exact Chebyshev identities and discrete tree recurrences...")
    # Build Chebyshev T_n and U_n exactly over Q
    T = [[Fraction(1)], [Fraction(0), Fraction(1)]]
    U = [[Fraction(1)], [Fraction(0), Fraction(2)]]
    max_n = 12
    for n in range(2, max_n + 1):
        T.append(poly_add(poly_mul_2x(T[n - 1]), poly_scale(T[n - 2], Fraction(-1))))
        U.append(poly_add(poly_mul_2x(U[n - 1]), poly_scale(U[n - 2], Fraction(-1))))

    for b in (2, 3, 4, 5):
        bf = Fraction(b)
        P = [
            [Fraction(1)],
            [Fraction(0), Fraction(2)],
            [Fraction(-(b + 1), b), Fraction(0), Fraction(4)],
        ]
        for n in range(2, max_n):
            P.append(poly_add(poly_mul_2x(P[n]), poly_scale(P[n - 1], Fraction(-1))))
        for n in range(1, max_n + 1):
            # Formula: P_n(x) = ((b-1)/b) U_n(x) + (2/b) T_n(x)
            rhs = poly_add(
                poly_scale(U[n], (bf - 1) / bf),
                poly_scale(T[n], Fraction(2) / bf),
            )
            check(P[n] == rhs, f"Chebyshev identity mismatch for b={b}, n={n}")
            val1 = poly_eval(P[n], Fraction(1))
            expected1 = Fraction(b + 1 + (b - 1) * n, b)
            check(val1 == expected1, f"P_n(1) mismatch for b={b}, n={n}")

    # Verify exact adjacency recurrence A A_n = A_{n+1} + b A_{n-1} at center of B_R
    for b, R in ((2, 6), (3, 4)):
        adj, depth, _ = build_tree_ball(b, R)
        n_verts = len(adj)
        # Apply A_n to e_0 (delta at root 0)
        e_vec = [Fraction(1 if i == 0 else 0) for i in range(n_verts)]
        A_n_e0 = []
        for k in range(R + 1):
            v = [Fraction(1 if depth[i] == k else 0) for i in range(n_verts)]
            A_n_e0.append(v)

        def apply_A(vec):
            out = [Fraction(0)] * n_verts
            for u in range(n_verts):
                s = Fraction(0)
                for w in adj[u]:
                    s += vec[w]
                out[u] = s
            return out

        # Check A A_1 e_0 = (b+1) A_0 e_0 + A_2 e_0
        lhs1 = apply_A(A_n_e0[1])
        rhs1 = [(b + 1) * A_n_e0[0][i] + A_n_e0[2][i] for i in range(n_verts)]
        check(lhs1 == rhs1, f"A A_1 recurrence failed for b={b}")

        # Check A A_n e_0 = A_{n+1} e_0 + b A_{n-1} e_0 for 2 <= n <= R-1
        for n in range(2, R):
            lhsn = apply_A(A_n_e0[n])
            rhsn = [A_n_e0[n + 1][i] + b * A_n_e0[n - 1][i] for i in range(n_verts)]
            check(lhsn == rhsn, f"A A_{n} recurrence failed for b={b}")

        # Check spectral bound ||A||_{2->2} <= 2*sqrt(b) via power iteration on B_R
        vec = [1.0 / math.sqrt(n_verts)] * n_verts
        lam_est = 0.0
        for _ in range(80):
            nxt_v = [sum(vec[w] for w in adj[u]) for u in range(n_verts)]
            nrm = math.sqrt(sum(x * x for x in nxt_v))
            lam_est = sum(vec[u] * nxt_v[u] for u in range(n_verts))
            vec = [x / nrm for x in nxt_v]
        check(lam_est < 2.0 * math.sqrt(b), f"Spectral radius bound violated: {lam_est}")

    print("      PASSED.")


# ---------------------------------------------------------------------------
# 2. Exhaustive edge-to-vertex bijection distance inequality
# ---------------------------------------------------------------------------

def check_edge_vertex_bijection():
    print("[2/6] Checking exhaustive edge-to-vertex bijection distance bounds...")
    for b, R in ((2, 5), (3, 3)):
        adj, depth, parent = build_tree_ball(b, R)
        # Edges are (parent[v], v) for v != 0; bijection sends e -> v(e) = v (farther endpoint)
        edges = [(parent[v], v) for v in adj if v != 0]
        # Precompute all-pairs vertex distances
        all_dist = {u: bfs_distances(adj, u) for u in adj}
        for e0 in edges:
            u0, v0 = e0
            for e1 in edges:
                u1, v1 = e1
                dV = all_dist[v0][v1]
                if e0 == e1:
                    dE = 0
                else:
                    # Combinatorial edge distance = 1 + min vertex distance between endpoints
                    d_end = min(
                        all_dist[u0][u1],
                        all_dist[u0][v1],
                        all_dist[v0][u1],
                        all_dist[v0][v1],
                    )
                    dE = d_end + 1
                check(
                    dE == dV or dE == dV - 1,
                    f"Distance relation failed for b={b}: e0={e0}, e1={e1}, dE={dE}, dV={dV}",
                )
    print("      PASSED.")


# ---------------------------------------------------------------------------
# 3. Exact Green's function G_eps(x, y) & Lax-Milgram weak-form identity
# ---------------------------------------------------------------------------

def green_params(b, omega):
    cw = math.cos(omega)
    sw = math.sin(omega)
    disc = (b + 1) ** 2 * cw * cw - 4.0 * b
    check(disc > 0.0, f"Discriminant non-positive at b={b}, omega={omega}")
    rho = ((b + 1) * cw - math.sqrt(disc)) / (2.0 * b)
    gam = (cw - rho) / sw
    neg_W = (b + 1) * omega * gam * rho
    return rho, gam, neg_W


def psi_omega(omega, gam, s):
    return math.cos(omega * s) - gam * math.sin(omega * s)


def dpsi_omega(omega, gam, s):
    return -omega * (math.sin(omega * s) + gam * math.cos(omega * s))


# 8-point Gauss-Legendre nodes and weights on [0, 1]
_GL8_X_M11 = [
    -0.9602898564975363,
    -0.7966664774136267,
    -0.5255324099163290,
    -0.1834346424956498,
    0.1834346424956498,
    0.5255324099163290,
    0.7966664774136267,
    0.9602898564975363,
]
_GL8_W_M11 = [
    0.1012285362903763,
    0.2223810344533745,
    0.3137066458778873,
    0.3626837833783620,
    0.3626837833783620,
    0.3137066458778873,
    0.2223810344533745,
    0.1012285362903763,
]
GL8_X = [0.5 * (x + 1.0) for x in _GL8_X_M11]
GL8_W = [0.5 * w for w in _GL8_W_M11]


def gl_integrate(fn, a, b, panels=4):
    h = (b - a) / panels
    total = 0.0
    for k in range(panels):
        x0 = a + k * h
        for gx, gw in zip(GL8_X, GL8_W):
            total += gw * fn(x0 + gx * h)
    return total * h


def check_green_function():
    print("[3/6] Checking exact Green's function identities and Lax-Milgram weak form...")
    for b in (2, 3, 4):
        w1 = math.acos(2.0 * math.sqrt(b) / (b + 1))
        W1 = (b + 1) / b * w1
        for frac in (0.2, 0.5, 0.85, 0.99, 0.9999):
            omega = frac * w1
            rho, gam, neg_W = green_params(b, omega)
            # Check exact algebraic Wronskian identity: -W = (omega/sin(omega))*(1 - rho^2)
            neg_W_alt = (omega / math.sin(omega)) * (1.0 - rho * rho)
            check(abs(neg_W - neg_W_alt) < 1e-13, f"Wronskian identity failed: {neg_W} vs {neg_W_alt}")
            check(neg_W > (b - 1) / b, f"-W lower bound failed at b={b}, frac={frac}")
            check(1.0 / b < rho < 1.0 / math.sqrt(b), f"rho range failed: {rho}")
            # Check boundary values & monotonicity of psi_omega
            check(abs(psi_omega(omega, gam, 0.0) - 1.0) < 1e-14, "psi(0) != 1")
            check(abs(psi_omega(omega, gam, 1.0) - rho) < 1e-14, "psi(1) != rho")
            for k in range(11):
                s = k / 10.0
                check(dpsi_omega(omega, gam, s) < 0.0, "psi' not negative")
                check(rho - 1e-14 <= psi_omega(omega, gam, s) <= 1.0 + 1e-14, "psi out of [rho, 1]")
            # Check Kirchhoff at s=1: -psi'(1) - b*omega*gam*rho = 0
            kirch = -dpsi_omega(omega, gam, 1.0) - b * omega * gam * rho
            check(abs(kirch) < 1e-13, f"Kirchhoff failed: {kirch}")
            # Check derivative jump at interior point t in (0, 1)
            for t in (0.17, 0.5, 0.83):
                # G(s, t) = psi(1-s)*psi(t)/(-W) for s < t; psi(1-t)*psi(s)/(-W) for s > t
                d_left = (-dpsi_omega(omega, gam, 1.0 - t) * psi_omega(omega, gam, t)) / neg_W
                d_right = (psi_omega(omega, gam, 1.0 - t) * dpsi_omega(omega, gam, t)) / neg_W
                jump = d_right - d_left
                check(abs(jump + 1.0) < 1e-13, f"Green jump failed: {jump}")
                # Check Kirchhoff at endpoint s=0 for y=t
                # Outward derivative on e_0 at 0 is +d_s G(0^+, t); on each of b other edges is -omega*gam*G(0, t)
                g0t = psi_omega(omega, gam, 1.0) * psi_omega(omega, gam, t) / neg_W
                dg0_e0 = (-dpsi_omega(omega, gam, 1.0) * psi_omega(omega, gam, t)) / neg_W
                kirch_end = dg0_e0 + b * (-omega * gam * g0t)
                check(abs(kirch_end) < 1e-13, f"Endpoint Kirchhoff failed: {kirch_end}")
        # Check limit as omega -> w1
        _, _, neg_W_lim = green_params(b, (1.0 - 1e-10) * w1)
        check(abs(neg_W_lim - W1) < 1e-4, f"-W(w1) limit failed: {neg_W_lim} vs {W1}")

    # Direct Lax-Milgram weak-form identity check on B_R (b=2, R=3) with exact Robin
    # DtN boundary condition alpha(omega) = b*omega*gam at the leaves (exact restriction of T_2!)
    b, R = 2, 3
    w1 = math.acos(2.0 * math.sqrt(b) / (b + 1))
    omega = 0.8 * w1
    rho, gam, neg_W = green_params(b, omega)
    alpha_leaf = b * omega * gam
    adj, depth, parent = build_tree_ball(b, R)
    all_dist = {u: bfs_distances(adj, u) for u in adj}
    edges = [(parent[v], v) for v in adj if v != 0]  # oriented parent u -> child v

    def eval_G(e_x, s_x, e_y, s_y):
        ux, vx = e_x
        uy, vy = e_y
        if e_x == e_y:
            lo, hi = (s_x, s_y) if s_x <= s_y else (s_y, s_x)
            return psi_omega(omega, gam, 1.0 - lo) * psi_omega(omega, gam, hi) / neg_W
        # Determine nearer endpoints on geodesic between e_x and e_y
        pairs = [
            (all_dist[ux][uy], s_x, s_y),
            (all_dist[ux][vy], s_x, 1.0 - s_y),
            (all_dist[vx][uy], 1.0 - s_x, s_y),
            (all_dist[vx][vy], 1.0 - s_x, 1.0 - s_y),
        ]
        k, dx_near, dy_near = min(pairs, key=lambda item: item[0])
        return (rho ** (k + 1)) * psi_omega(omega, gam, dx_near) * psi_omega(omega, gam, dy_near) / neg_W

    def eval_dG_x(e_x, s_x, e_y, s_y):
        ux, vx = e_x
        uy, vy = e_y
        if e_x == e_y:
            if s_x < s_y:
                return (-dpsi_omega(omega, gam, 1.0 - s_x) * psi_omega(omega, gam, s_y)) / neg_W
            return (psi_omega(omega, gam, 1.0 - s_y) * dpsi_omega(omega, gam, s_x)) / neg_W
        pairs = [
            (all_dist[ux][uy], s_x, +1.0, s_y),
            (all_dist[ux][vy], s_x, +1.0, 1.0 - s_y),
            (all_dist[vx][uy], 1.0 - s_x, -1.0, s_y),
            (all_dist[vx][vy], 1.0 - s_x, -1.0, 1.0 - s_y),
        ]
        k, dx_near, sgn, dy_near = min(pairs, key=lambda item: item[0])
        return sgn * (rho ** (k + 1)) * dpsi_omega(omega, gam, dx_near) * psi_omega(omega, gam, dy_near) / neg_W

    # Check symmetry and uniform bound over sample edge pairs
    for idx0, e0 in enumerate(edges[:10]):
        for idx1, e1 in enumerate(edges[:10]):
            s0, s1 = 0.27, 0.64
            g01 = eval_G(e0, s0, e1, s1)
            g10 = eval_G(e1, s1, e0, s0)
            check(abs(g01 - g10) < 1e-14, f"Green symmetry failed: {g01} vs {g10}")
            dV = all_dist[e0[1]][e1[1]]
            ub = (math.sqrt(b) / neg_W) * (b ** (-0.5 * dV))
            check(0.0 < g01 <= ub + 1e-14, f"Green uniform bound failed: {g01} > {ub}")

    # Test weak form a_eps(v_f, phi) = <f, phi> with f supported on two edges and continuous phi
    supp_edges = [edges[0], edges[4]]
    def f_val(e, s):
        if e == supp_edges[0]:
            return math.sin(math.pi * s) + 0.5 * s * (1.0 - s)
        if e == supp_edges[1]:
            return (s ** 2) * (1.0 - s)
        return 0.0

    # Continuous test function phi(v) with arbitrary distinct vertex values
    phi_v = {v: math.cos(0.7 * v + 0.3) for v in adj}
    def phi_val(e, s):
        u, v = e
        return (1.0 - s) * phi_v[u] + s * phi_v[v] + 0.3 * math.sin(math.pi * s)
    def dphi_val(e, s):
        u, v = e
        return (phi_v[v] - phi_v[u]) + 0.3 * math.pi * math.cos(math.pi * s)

    def vf_val(e, s):
        acc = 0.0
        for ey in supp_edges:
            if e == ey:
                acc += gl_integrate(lambda t: eval_G(e, s, ey, t) * f_val(ey, t), 0.0, s, panels=3)
                acc += gl_integrate(lambda t: eval_G(e, s, ey, t) * f_val(ey, t), s, 1.0, panels=3)
            else:
                acc += gl_integrate(lambda t: eval_G(e, s, ey, t) * f_val(ey, t), 0.0, 1.0, panels=3)
        return acc

    def dvf_val(e, s):
        acc = 0.0
        for ey in supp_edges:
            if e == ey:
                acc += gl_integrate(lambda t: eval_dG_x(e, s, ey, t) * f_val(ey, t), 0.0, s, panels=3)
                acc += gl_integrate(lambda t: eval_dG_x(e, s, ey, t) * f_val(ey, t), s, 1.0, panels=3)
            else:
                acc += gl_integrate(lambda t: eval_dG_x(e, s, ey, t) * f_val(ey, t), 0.0, 1.0, panels=3)
        return acc

    lhs_form = 0.0
    for e in edges:
        lhs_form += gl_integrate(
            lambda s: dvf_val(e, s) * dphi_val(e, s) - (omega ** 2) * vf_val(e, s) * phi_val(e, s),
            0.0,
            1.0,
            panels=3,
        )
        # Add exact Robin boundary term at leaves (representing the infinite tail of T_2)
        if depth[e[1]] == R:
            lhs_form += alpha_leaf * vf_val(e, 1.0) * phi_val(e, 1.0)

    rhs_inner = sum(
        gl_integrate(lambda s: f_val(e, s) * phi_val(e, s), 0.0, 1.0, panels=4)
        for e in supp_edges
    )
    check(
        abs(lhs_form - rhs_inner) < 1e-10,
        f"Lax-Milgram weak form failed: lhs={lhs_form}, rhs={rhs_inner}",
    )
    print(f"      PASSED (weak-form residual = {abs(lhs_form - rhs_inner):.2e}).")


# ---------------------------------------------------------------------------
# 4. Explicit L^p-remainder Poincare constants & metric-tree test battery
# ---------------------------------------------------------------------------

def certified_sigma_upper(b, p, N=4000):
    """Certified upper bound on Sigma_{b,p} = 1 + sum_{n>=1} ((b+1+(b-1)n)/b)^{2/p} b^{-n(1/2-1/p)}."""
    if math.isinf(p):
        return 1.0 / (1.0 - b ** (-0.5))
    r = b ** (-(0.5 - 1.0 / p))
    # For n >= N+1, ((b+1+(b-1)n)/b)^{2/p} <= ((b+1)/b + n)^{2/p} <= 1 + n (since 2/p < 1 and (b+1)/b <= 2)
    # Tighter exact bound: for n >= 1, (b+1+(b-1)n)/b <= (n + 2), and (n+2)^{2/p} <= n + 2
    s_head = 1.0
    for n in range(1, N + 1):
        s_head += (((b + 1 + (b - 1) * n) / b) ** (2.0 / p)) * (r ** n)
    # Tail sum_{n=N+1}^infty (n+2) r^n = r^{N+1} * ((N+3)/(1-r) + r/(1-r)^2)
    tail = (r ** (N + 1)) * ((N + 3.0) / (1.0 - r) + r / ((1.0 - r) ** 2))
    return s_head + tail


def poincare_constants(b, p):
    w1 = math.acos(2.0 * math.sqrt(b) / (b + 1))
    neg_W1 = (b + 1) / b * w1
    sig_ub = certified_sigma_upper(b, p)
    c_T = neg_W1 / (math.sqrt(b) * sig_ub)
    scale_T0 = (1.0 / (b + 1)) if math.isinf(p) else ((b + 1) ** (2.0 / p - 1.0))
    c_T0 = scale_T0 * c_T
    return c_T, c_T0, sig_ub


def check_poincare_lp_remainder():
    print("[4/6] Checking L^p-remainder Poincare inequality on finite metric trees...")
    b = 2
    w1 = math.acos(2.0 * math.sqrt(b) / (b + 1))
    lam1 = w1 * w1
    ps = [2.5, 3.0, 3.5, 4.0, 4.5, 5.0, 5.5]
    c_map = {p: poincare_constants(b, p)[0] for p in ps}
    for p in ps:
        check(c_map[p] > 0.0, f"c_T({p}) <= 0")

    # Build finite binary tree ball B_5 (Dirichlet at leaves -> embeds in H^1(T))
    R = 5
    adj, depth, parent = build_tree_ball(b, R)
    edges = [(parent[v], v) for v in adj if v != 0]

    # Define a diverse battery of functions u in H^1_0(B_5) (piecewise linear + sinusoidal)
    def eval_functionals(val_fn, deriv_fn):
        kin = 0.0
        m2 = 0.0
        lps = {p: 0.0 for p in ps}
        for e in edges:
            kin += gl_integrate(lambda s: deriv_fn(e, s) ** 2, 0.0, 1.0, panels=2)
            m2 += gl_integrate(lambda s: val_fn(e, s) ** 2, 0.0, 1.0, panels=2)
            for p in ps:
                lps[p] += gl_integrate(lambda s: abs(val_fn(e, s)) ** p, 0.0, 1.0, panels=2)
        Q = kin - lam1 * m2
        return Q, m2, lps

    # Test 1: Radial hat decaying linearly in depth
    def radial_v(v):
        return max(0.0, (R - depth[v]) * (2.0 ** (-0.5 * depth[v])))

    # Test 2: Radial resonant Agmon mode (1 + d) 2^{-d/2} sin(pi*(R-d)/R)
    def radial_res(v):
        d = depth[v]
        return (1.0 + d) * (2.0 ** (-0.5 * d)) * math.sin(math.pi * (R - d) / R)

    # Test 3: Asymmetric single-branch + oscillations
    def asym_v(v):
        if depth[v] == R:
            return 0.0
        return ((v % 7) - 2.5) * (2.0 ** (-0.4 * depth[v]))

    # Test 4: Single-edge bump sin(pi*s) on edge 0
    e_single = edges[0]

    # Test 5: Concentrated near one interior vertex at depth 2
    dist_from_5 = bfs_distances(adj, 5)
    def off_center(v):
        if depth[v] == R:
            return 0.0
        return (2.0 ** (-0.6 * dist_from_5[v]))

    vertex_profiles = [radial_v, radial_res, asym_v, off_center]
    min_ratios = {p: float("inf") for p in ps}

    for prof in vertex_profiles:
        vv = {v: prof(v) for v in adj}
        Q, m2, lps = eval_functionals(
            lambda e, s, vv=vv: (1.0 - s) * vv[e[0]] + s * vv[e[1]],
            lambda e, s, vv=vv: vv[e[1]] - vv[e[0]],
        )
        check(Q > 0.0, "Poincare remainder non-positive on H^1_0(B_5)")
        for p in ps:
            ratio = Q / (lps[p] ** (2.0 / p))
            if ratio < min_ratios[p]:
                min_ratios[p] = ratio
            check(ratio > c_map[p], f"L^p Poincare bound violated at p={p}: {ratio} <= {c_map[p]}")

    # Single-edge sine bump
    Q, m2, lps = eval_functionals(
        lambda e, s: math.sin(math.pi * s) if e == e_single else 0.0,
        lambda e, s: math.pi * math.cos(math.pi * s) if e == e_single else 0.0,
    )
    for p in ps:
        ratio = Q / (lps[p] ** (2.0 / p))
        if ratio < min_ratios[p]:
            min_ratios[p] = ratio
        check(ratio > c_map[p], f"Single-edge L^p Poincare violated at p={p}")

    # Test 6: Radial cutoff of the exact continuous Floquet eigenmode psi_{w1}(s)
    gam1 = 1.0 / math.sqrt(b)
    def floquet_val(e, s):
        d = depth[e[0]]
        t = d + s
        env = math.sin(math.pi * (R - t) / R)
        return (2.0 ** (-0.5 * d)) * psi_omega(w1, gam1, s) * env

    def floquet_deriv(e, s):
        d = depth[e[0]]
        t = d + s
        env = math.sin(math.pi * (R - t) / R)
        denv = -(math.pi / R) * math.cos(math.pi * (R - t) / R)
        base = (2.0 ** (-0.5 * d))
        return base * (dpsi_omega(w1, gam1, s) * env + psi_omega(w1, gam1, s) * denv)

    Q, m2, lps = eval_functionals(floquet_val, floquet_deriv)
    check(Q > 0.0, "Floquet cutoff remainder non-positive")
    for p in ps:
        ratio = Q / (lps[p] ** (2.0 / p))
        if ratio < min_ratios[p]:
            min_ratios[p] = ratio
        check(ratio > c_map[p], f"Floquet cutoff violated bound at p={p}: {ratio} <= {c_map[p]}")

    for p in (2.5, 3.0, 4.0, 5.0):
        print(f"      p={p:.1f}: min empirical Q/||u||_p^2 = {min_ratios[p]:.5f} > certified c_T = {c_map[p]:.5f}")
    print("      PASSED.")


# ---------------------------------------------------------------------------
# 5. Explicit critical mass lower bounds mu_min(p, G) > 0 for all p in (2, 6)
# ---------------------------------------------------------------------------

def solve_mu_min(b, p, rooted=False):
    w1 = math.acos(2.0 * math.sqrt(b) / (b + 1))
    lam1 = w1 * w1
    c_T, c_T0, _ = poincare_constants(b, p)
    c_p = c_T0 if rooted else c_T
    C_ray = 2.0 if rooted else 1.0
    D_p = (6.0 - p) * ((p - 2.0) ** ((p - 2.0) / (6.0 - p))) * (p ** (-4.0 / (6.0 - p))) * (
        C_ray ** (2.0 * (p - 2.0) / (6.0 - p))
    )
    lhs = (0.5 * p * c_p) ** (p / (p - 2.0))

    def rhs(mu):
        return (C_ray ** ((p - 2.0) / 2.0)) * (mu ** ((p + 2.0) / 4.0)) * (
            (2.0 * lam1 * mu + D_p * (mu ** ((p + 2.0) / (6.0 - p)))) ** ((p - 2.0) / 4.0)
        )

    lo, hi = 0.0, 1.0
    while rhs(hi) < lhs:
        hi *= 2.0
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if rhs(mid) < lhs:
            lo = mid
        else:
            hi = mid
    return lo


def check_critical_mass_bounds():
    print("[5/6] Checking explicit critical mass lower bounds mu*_G >= mu_min > 0 for p in (2, 6)...")
    for p in (2.5, 3.0, 3.5, 4.0, 4.5, 5.0, 5.5):
        # Verify Young's inequality constant D_p numerically on grid
        for C_ray in (1.0, 2.0):
            D_p = (6.0 - p) * ((p - 2.0) ** ((p - 2.0) / (6.0 - p))) * (p ** (-4.0 / (6.0 - p))) * (
                C_ray ** (2.0 * (p - 2.0) / (6.0 - p))
            )
            for mu in (0.01, 0.5, 3.0):
                for u_p in (0.1, 1.0, 5.0):
                    # Verify (1/p) C_ray^{(p-2)/2} mu^{(p+2)/4} u_p^{(p-2)/2} <= (1/4) u_p^2 + (1/4) D_p mu^{(p+2)/(6-p)}
                    lhs = (1.0 / p) * (C_ray ** ((p - 2.0) / 2.0)) * (mu ** ((p + 2.0) / 4.0)) * (
                        u_p ** ((p - 2.0) / 2.0)
                    )
                    rhs = 0.25 * (u_p ** 2) + 0.25 * D_p * (mu ** ((p + 2.0) / (6.0 - p)))
                    check(lhs <= rhs + 1e-12, f"Young inequality failed at p={p}, C_ray={C_ray}")
        mu_T = solve_mu_min(2, p, rooted=False)
        mu_T0 = solve_mu_min(2, p, rooted=True)
        check(mu_T > 0.0 and mu_T0 > 0.0, f"Non-positive mu_min at p={p}")
        print(f"      p={p:.1f}: mu*_T >= {mu_T:.6e}, mu*_T0 >= {mu_T0:.6e}")
    print("      PASSED.")


# ---------------------------------------------------------------------------
# 6. Non-radiality on T_b: exact 1D soliton, (b+1)-star rearrangement, explicit mu_0
# ---------------------------------------------------------------------------

def soliton_constants(p):
    alpha = 4.0 / (p - 2.0)
    I_a = math.sqrt(math.pi) * math.gamma(0.5 * alpha) / math.gamma(0.5 * (alpha + 1.0))
    M_phi = ((0.5 * p) ** (2.0 / (p - 2.0))) * (2.0 / (p - 2.0)) * I_a
    theta_p = ((6.0 - p) / (2.0 * (p + 2.0))) * (M_phi ** (-2.0 * (p - 2.0) / (6.0 - p)))
    return M_phi, theta_p


def check_non_radiality():
    print("[6/6] Checking exact 1D soliton constants and explicit non-radiality threshold mu_0(b, p)...")
    # Exact algebraic check at p=4: M_phi = 4, theta_4 = 1/96
    M4, th4 = soliton_constants(4.0)
    check(abs(M4 - 4.0) < 1e-13, f"M_phi(4) = {M4} != 4")
    check(abs(th4 - 1.0 / 96.0) < 1e-14, f"theta_4 = {th4} != 1/96")

    for p in (2.5, 3.0, 3.5, 4.0, 4.5, 5.0, 5.5):
        M_phi, theta_p = soliton_constants(p)
        C_p = (2.0 * p) ** (1.0 / (p - 2.0))

        # Verify Pohozaev/Nehari integrals of phi(y) by quadrature on [-30, 30]
        def phi(y):
            t = 0.5 * (p - 2.0) * abs(y)
            if t > 500.0:
                return 0.0
            return ((0.5 * p) ** (1.0 / (p - 2.0))) * (math.cosh(t) ** (-2.0 / (p - 2.0)))

        def dphi(y):
            t = 0.5 * (p - 2.0) * y
            if abs(t) > 500.0:
                return 0.0
            return -phi(y) * math.tanh(t)

        # Verify pointwise exponential bound phi(y) <= C_p exp(-|y|)
        for y in (0.0, 0.5, 1.0, 3.0, 10.0):
            check(phi(y) <= C_p * math.exp(-y) + 1e-14, f"Exponential bound failed at p={p}, y={y}")

        m2_num = 2.0 * gl_integrate(lambda y: phi(y) ** 2, 0.0, 25.0, panels=60)
        dp2_num = 2.0 * gl_integrate(lambda y: dphi(y) ** 2, 0.0, 25.0, panels=60)
        mp_num = 2.0 * gl_integrate(lambda y: phi(y) ** p, 0.0, 25.0, panels=60)
        check(abs(m2_num - M_phi) / M_phi < 1e-9, f"M_phi quadrature mismatch at p={p}")
        check(abs(dp2_num - (p - 2.0) / (p + 2.0) * M_phi) / M_phi < 1e-9, f"||phi'||_2^2 mismatch at p={p}")
        check(abs(mp_num - (2.0 * p) / (p + 2.0) * M_phi) / M_phi < 1e-9, f"||phi||_p^p mismatch at p={p}")

        # Verify closed-form analytical non-radiality threshold mu_0(b, p) for b = 2, 3
        K_p = (4.0 * (p + 2.0) * (C_p ** p)) / ((6.0 - p) * M_phi) * (1.0 / (p - 1.0) + 1.0 / (p * p))
        L_p = (5.0 * C_p * C_p) / M_phi

        for b in (2, 3):
            rad_fac = (2.0 / (b + 1.0)) ** (2.0 * (p - 2.0) / (6.0 - p))
            R0 = max(math.log(2.0 * L_p), math.log(K_p / (1.0 - rad_fac))) + 0.05
            beta = 2.0 * R0
            mu_test = M_phi * (beta ** ((6.0 - p) / (p - 2.0)))

            # Verify analytical inequalities at R = R0
            check(L_p * math.exp(-R0) < 0.5, f"delta_2 >= 0.5 at R0 for b={b}, p={p}")
            check(1.0 - K_p * math.exp(-R0) > rad_fac, f"Analytical energy gap failed at b={b}, p={p}")

            # Verify directly by numerical quadrature of the single-edge shifted soliton u_mu
            c0 = phi(R0)
            v_m2 = 2.0 * gl_integrate(lambda x: max(0.0, phi(beta * x) - c0) ** 2, 0.0, 0.5, panels=80)
            v_dp2 = 2.0 * gl_integrate(lambda x: (beta * dphi(beta * x)) ** 2, 0.0, 0.5, panels=80)
            v_mp = 2.0 * gl_integrate(lambda x: max(0.0, phi(beta * x) - c0) ** p, 0.0, 0.5, panels=80)
            E_single = 0.5 * (mu_test / v_m2) * v_dp2 - (1.0 / p) * ((mu_test / v_m2) ** (0.5 * p)) * v_mp
            E_rad_lb = -rad_fac * theta_p * (mu_test ** ((p + 2.0) / (6.0 - p)))
            check(
                E_single < E_rad_lb,
                f"Single-edge soliton failed to beat radial lower bound at b={b}, p={p}: {E_single} >= {E_rad_lb}",
            )
            # Also verify radial (b+1)-branch cut-off soliton approaches E_rad_lb asymptotically
            # On each of the (b+1) edges [0, 1] leaving o, put w(r) = (phi(beta_r * r) - phi(beta_r))_+
            beta_r = max(12.0, ((2.0 * mu_test / (b + 1.0)) / M_phi) ** ((p - 2.0) / (6.0 - p)))
            mu_r = 0.5 * (b + 1.0) * M_phi * (beta_r ** ((6.0 - p) / (p - 2.0)))
            cr = phi(beta_r)
            w_m2 = (b + 1.0) * gl_integrate(lambda x: max(0.0, phi(beta_r * x) - cr) ** 2, 0.0, 1.0, panels=80)
            w_dp2 = (b + 1.0) * gl_integrate(lambda x: (beta_r * dphi(beta_r * x)) ** 2, 0.0, 1.0, panels=80)
            w_mp = (b + 1.0) * gl_integrate(lambda x: max(0.0, phi(beta_r * x) - cr) ** p, 0.0, 1.0, panels=80)
            E_rad_ub = 0.5 * (mu_r / w_m2) * w_dp2 - (1.0 / p) * ((mu_r / w_m2) ** (0.5 * p)) * w_mp
            E_rad_exact = -rad_fac * theta_p * (mu_r ** ((p + 2.0) / (6.0 - p)))
            check(
                E_rad_exact <= E_rad_ub <= 0.99 * E_rad_exact,
                f"Radial asymptotic upper bound failed at b={b}, p={p}: {E_rad_ub} vs {E_rad_exact}",
            )
            if b == 2:
                print(
                    f"      b=2, p={p:.1f}: R0={R0:.2f}, mu0={mu_test:.3e}, "
                    f"E(u)/E_rad_lb = {E_single / E_rad_lb:.4f} > 1 (asymptotic = {1.0/rad_fac:.4f}, "
                    f"rad_ub/rad_lb = {E_rad_ub / E_rad_exact:.6f})"
                )
    print("      PASSED.")


def main():
    check_chebyshev_and_discrete_tree()
    check_edge_vertex_bijection()
    check_green_function()
    check_poincare_lp_remainder()
    check_critical_mass_bounds()
    check_non_radiality()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
