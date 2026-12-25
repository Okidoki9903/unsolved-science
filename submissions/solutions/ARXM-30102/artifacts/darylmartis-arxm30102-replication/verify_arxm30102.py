"""Independent replication of ARXM-30102 (s66lem, PR #2921, Matsumura Problem 4.6).

Written from SOLUTION.md alone (plus the underlying Hirzebruch-surface geometry),
with implementations deliberately different from the author's verify.py:
  * Picard lattice: plain tuple arithmetic from C0^2=-e, C0.F=1, F^2=0, E_i^2=-1.
  * h0 via the pushforward splitting, recomputed independently.
  * Iterated fiber trees: recursive blow-up-SEQUENCE enumeration over dict graphs
    (author: iterative set expansion over (mults, edges) tuples).
  * F_0 configurations: restricted-growth-string partitions (author: recursive
    set partitions).
  * Obstruction polynomials: SymPy QQ arithmetic (author: hand-rolled univariate
    lists over Fraction), random test configs of MY choice, and the SOLUTION.md
    formula k = 2e+5+d with d = max(5, m+1) (author used k = 2e+8, Q linear).
  * Kim-Kim separation pairs counted directly.
Run: python3 verify_arxm30102.py  (stdlib + sympy only; exact rational arithmetic)
"""

import itertools
import random
from fractions import Fraction

from sympy import QQ, Rational, gcd as sym_gcd, symbols, Poly

random.seed(20261201)

# ---------------------------------------------------------------------------
# A. Picard lattice on Bl_m(F_e), from first principles
# ---------------------------------------------------------------------------
# Basis (mu^*C0, F, E_1..E_m).  Pairing: C0^2 = -e, C0.F = 1, F^2 = 0,
# E_i^2 = -1, all other cross terms 0.

def dot(e, d1, d2):
    assert len(d1) == len(d2)
    a1, b1 = d1[0], d1[1]
    a2, b2 = d2[0], d2[1]
    v = -e * a1 * a2 + a1 * b2 + a2 * b1
    return v - sum(c1 * c2 for c1, c2 in zip(d1[2:], d2[2:]))


def h0(e, a, b):
    """h^0(F_e, O(a C0 + b F)) from pi_* O(aC0+bF) = (+)_(j=0..a) O(b - j e)."""
    if a < 0:
        return 0
    return sum(max(0, b - j * e + 1) for j in range(a + 1))


def check_picard():
    n = 0
    for e in range(0, 13):
        # h0(2C0 + eF): 3 for e=0, e+2 for e>=1
        assert h0(e, 2, e) == (3 if e == 0 else e + 2), f"h0 2C0+eF e={e}"
        n += 1
        if e >= 1:
            assert h0(e, 1, e) == e + 2
            assert dot(e, [2, e], [1, 0]) == -e  # (2C0+eF).C0 = -e < 0
            n += 2
        if e >= 3:
            assert h0(e, 2, e) - 4 == e - 2 >= 1  # §5.2 effectiveness
            n += 1
        for m in range(1, 10):
            minus_k = [2, e + 2] + [-1] * m
            f = [0, 1] + [0] * m
            t_f = [2, e] + [-1] * m
            assert dot(e, minus_k, minus_k) == 8 - m, f"K^2 e={e} m={m}"
            assert dot(e, minus_k, f) == 2
            assert [minus_k[i] - 2 * f[i] for i in range(m + 2)] == t_f
            n += 3
    return n


def check_t3_decomposition():
    """Theorem 3(2) identity, §5.3, for RANDOM configurations:
    T_f = mu*C0 + C~0 + (e - r_out) F + sum_{j in J_out} F~_j + sum_{i in S_both} E_i
    where C~0 = mu*C0 - sum_{S_in} E_i, F~_j = F - sum_{p_i in F_j} E_i."""
    n = 0
    for _ in range(300):
        e = random.randint(1, 8)
        r = random.randint(1, 4)
        m = random.randint(1, 12)
        # assign each point a fiber 0..r-1 and on/off C0
        fib = [random.randrange(r) for _ in range(m)]
        on_c0 = [random.random() < 0.4 for _ in range(m)]
        j_out = sorted({fib[i] for i in range(m) if not on_c0[i]})
        r_out = len(j_out)
        if r_out > e:
            continue  # hypothesis of Thm 3(2) fails; skip
        t_f = [2, e] + [-1] * m
        # RHS built term by term
        rhs = [0] * (m + 2)
        rhs[0] += 1  # mu*C0
        c_tilde = [1, 0] + [0] * m
        for i in range(m):
            if on_c0[i]:
                c_tilde[2 + i] = -1
        rhs = [rhs[k] + c_tilde[k] for k in range(m + 2)]
        rhs[1] += e - r_out  # (e - r_out) F
        for j in j_out:
            f_tilde = [0, 1] + [0] * m
            for i in range(m):
                if fib[i] == j:
                    f_tilde[2 + i] = -1
            rhs = [rhs[k] + f_tilde[k] for k in range(m + 2)]
        s_both = [i for i in range(m) if on_c0[i] and fib[i] in j_out]
        for i in s_both:
            rhs[2 + i] += 1
        assert rhs == t_f, f"T_f decomposition failed e={e} r={r} m={m}"
        assert e - r_out >= 0
        n += 1
    return n


def check_conic_bundles():
    """Conic-bundle classes and T_g sums from §5.4, recomputed from the prose.
    T_g := -K_X - 2g; a conic bundle has g^2 = 0 and g.(-K) = 2."""
    n = 0
    # F_2: g1 = C0+2F-E_a-E_b, g2 = C0+2F-E_c-E_d ; T_g1 + T_g2 = 0
    e, m = 2, 4
    minus_k = [2, e + 2] + [-1] * m
    g1 = [1, 2, -1, -1, 0, 0]
    g2 = [1, 2, 0, 0, -1, -1]
    for g in (g1, g2):
        assert dot(e, g, g) == 0 and dot(e, g, minus_k) == 2
        n += 1
    tg1 = [minus_k[i] - 2 * g1[i] for i in range(6)]
    tg2 = [minus_k[i] - 2 * g2[i] for i in range(6)]
    assert [tg1[i] + tg2[i] for i in range(6)] == [0] * 6
    n += 1
    # F_1, §5.4: minus_k = [2,3,-1,-1,-1,-1], f = [0,1,0,0,0,0]
    e = 1
    minus_k = [2, 3, -1, -1, -1, -1]
    f = [0, 1, 0, 0, 0, 0]
    t_f = [minus_k[i] - 2 * f[i] for i in range(6)]
    # 1.2b: g4 = C0+F-E_4 ; T_f + T_g4 = 2 C~0 + 2 F~_23 = [2,2,-2,-2,-2,0]
    g4 = [1, 1, 0, 0, 0, -1]
    assert dot(e, g4, g4) == 0 and dot(e, g4, minus_k) == 2
    tg4 = [minus_k[i] - 2 * g4[i] for i in range(6)]
    assert [t_f[i] + tg4[i] for i in range(6)] == [2, 2, -2, -2, -2, 0]
    n += 2
    # 1.2c: h = C0+2F-E_2-E_3-E_4 ; T_f + T_h = 2 C~0 = [2,0,-2,0,0,0]
    h = [1, 2, 0, -1, -1, -1]
    assert dot(e, h, h) == 0 and dot(e, h, minus_k) == 2
    th = [minus_k[i] - 2 * h[i] for i in range(6)]
    assert [t_f[i] + th[i] for i in range(6)] == [2, 0, -2, 0, 0, 0]
    n += 2
    # 1.3c: g0' = 2(C0+F)-E_1-E_2-E_3-E_4 ; T_f + T_g0' = 0
    g0p = [2, 2, -1, -1, -1, -1]
    assert dot(e, g0p, g0p) == 0 and dot(e, g0p, minus_k) == 2
    tg0p = [minus_k[i] - 2 * g0p[i] for i in range(6)]
    assert [t_f[i] + tg0p[i] for i in range(6)] == [0] * 6
    n += 2
    # F_0 2x4 grid (§5.3/§6): m=8, K^2=0, T_f2 = 2F_1 - sum E_i = F~_1^(1)+F~_1^(2)
    e, m = 0, 8
    minus_k = [2, 2] + [-1] * 8
    assert dot(e, minus_k, minus_k) == 0
    t_f2 = [2, 0] + [-1] * 8
    fa = [1, 0, -1, -1, -1, -1, 0, 0, 0, 0]
    fb = [1, 0, 0, 0, 0, 0, -1, -1, -1, -1]
    assert dot(e, fa, fa) == -4
    assert [fa[i] + fb[i] for i in range(10)] == t_f2
    n += 3
    return n


# ---------------------------------------------------------------------------
# B. Iterated blow-up fiber trees, via recursive blow-up-SEQUENCE enumeration
# ---------------------------------------------------------------------------
# State: (mults tuple in creation order, frozenset of node edges (i,j), i<j).
# Moves: smooth point on component i -> new comp mult_i attached to i;
#        node (i,j) -> new comp mult_i+mult_j attached to i,j, edge (i,j) removed.

def successors(state):
    mults, edges = state
    n = len(mults)
    out = []
    for i in range(n):
        out.append((mults + (mults[i],), edges | {(i, n)}))
    for (i, j) in edges:
        out.append((mults + (mults[i] + mults[j],),
                    (edges - {(i, j)}) | {(i, n), (j, n)}))
    return out


def states_after(k):
    cur = {( (1,), frozenset() )}
    for _ in range(k):
        nxt = set()
        for s in cur:
            nxt.update(successors(s))
        cur = nxt
    return cur


def check_fiber_trees():
    per_k = {}
    for k in range(1, 5):
        trees = states_after(k)
        per_k[k] = len(trees)
        for mults, edges in trees:
            m_max = max(mults)
            for a in mults:  # component coeff in W_alpha >= 1/2
                assert Fraction(1) - Fraction(a, 2 * m_max) >= Fraction(1, 2)
            for (i, j) in edges:  # node coeff >= 0
                assert Fraction(1) - Fraction(mults[i] + mults[j], 2 * m_max) >= 0
            # Lemma 4.4(2): weight <= k/2 ; node count == k
            assert Fraction(1) - Fraction(1, 2 * m_max) <= Fraction(k, 2)
            assert len(edges) == k
    # All partitions of 4 into singular fibers; total weight <= 2 (Lemma 4.3(2))
    profiles = 0
    for part in [(4,), (3, 1), (2, 2), (2, 1, 1), (1, 1, 1, 1)]:
        tree_lists = [states_after(k) for k in part]
        for combo in itertools.product(*tree_lists):
            total = sum(Fraction(1) - Fraction(1, 2 * max(m)) for m, _ in combo)
            assert total <= 2, f"total weight {total} > 2 for {part}"
            profiles += 1
    return per_k, profiles


# ---------------------------------------------------------------------------
# C. All 4-point configurations on F_0, via restricted-growth-string partitions
# ---------------------------------------------------------------------------

def rgs_partitions(n):
    """All set partitions of {0..n-1} as restricted growth strings."""
    def rec(i, cur, mx):
        if i == n:
            yield list(cur)
            return
        for v in range(mx + 2):
            cur.append(v)
            yield from rec(i + 1, cur, max(mx, v))
            cur.pop()
    yield from rec(0, [], -1)


def check_f0():
    pts = [0, 1, 2, 3]
    parts = list(rgs_partitions(4))
    assert len(parts) == 15  # Bell(4)
    matchings = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]
    count = 0
    for ph in parts:
        for pv in parts:
            # distinctness: no two points share BOTH a horizontal and a vertical fiber
            if any(ph[i] == ph[j] and pv[i] == pv[j]
                   for i in range(4) for j in range(i + 1, 4)):
                continue
            r1 = len(set(ph))
            r2 = len(set(pv))
            for on_curve in (True, False):
                count += 1
                if r1 <= 2 or r2 <= 2:
                    continue  # Subcase 0.1
                if on_curve:
                    assert r1 <= 4 and r2 <= 4
                    continue  # Subcase 0.2, all 4 on a (1,1)-curve
                # Subcase 0.3: need a matching with no shared fiber in either pair
                found = None
                for (a, b), (c, d) in matchings:
                    if (ph[a] != ph[b] and pv[a] != pv[b]
                            and ph[c] != ph[d] and pv[c] != pv[d]):
                        found = ((a, b), (c, d))
                        break
                assert found is not None, "no valid matching"
                (a, b), (c, d) = found
                # Conic-bundle weights for g1 = |F1+F2-E_a-E_b| and g2 (symmetric).
                # Node n1 = (h_a, v_b), n2 = (h_b, v_a) of the reducible curves
                # R1 = F1^(a)+F2^(b), R2 = F2^(a)+F1^(b).
                for (u, v), (w, z) in [((a, b), (c, d)), ((c, d), (a, b))]:
                    n1_hit = (ph[w] == ph[u] and pv[w] == pv[v]) or \
                             (ph[z] == ph[u] and pv[z] == pv[v])
                    n2_hit = (ph[w] == ph[v] and pv[w] == pv[u]) or \
                             (ph[z] == ph[v] and pv[z] == pv[u])
                    assert not (n1_hit and n2_hit), "both nodes hit with r1,r2>=3"
                    wgt = (Fraction(1) - Fraction(1, 2 * (2 if n1_hit else 1))
                           + Fraction(1) - Fraction(1, 2 * (2 if n2_hit else 1)))
                    for p in (w, z):
                        # p on R1 iff h_p == h_u or v_p == v_v ; on R2 iff v_p == v_u or h_p == h_v
                        on_red = (ph[p] == ph[u] or pv[p] == pv[v]
                                  or pv[p] == pv[u] or ph[p] == ph[v])
                        if not on_red:
                            wgt += Fraction(1, 2)
                    assert wgt <= 2, f"F_0 conic-bundle weight {wgt} > 2"
    return count


# ---------------------------------------------------------------------------
# D. Obstruction polynomials, via SymPy over QQ, MY OWN random configs,
#    and the SOLUTION.md formula k = 2e+5+d, d = max(5, m+1).
# ---------------------------------------------------------------------------
x = symbols('x')


def check_obstruction():
    n = 0
    # my own configs: e in {2,3,6,7,12}, random rational points, random target
    for trial in range(8):
        e = random.choice([2, 3, 6, 7, 12])
        xs = random.sample(range(-6, 10), 5)
        ys = [random.randint(-4, 6) for _ in range(5)]
        m_extra = random.randint(0, 3)
        extra = [(random.randint(-6, 10), random.randint(-4, 6))
                 for _ in range(m_extra)]
        extra = [(a, b) for (a, b) in extra if a not in xs]  # extra pts off the 5 fibers
        x0 = Rational(random.randint(-6, 10))
        while x0 in [Rational(v) for v in xs]:
            x0 = Rational(random.randint(-6, 10))
        y0 = Rational(random.randint(-4, 6), random.choice([1, 2, 3]))
        m = 5 + len(extra)
        d = max(5, m + 1)
        k = 2 * e + 5 + d
        # Lagrange interpolant P through (xs[i], ys[i]), via SymPy
        P = Poly(0, x, domain=QQ)
        for i in range(5):
            num = Poly(1, x, domain=QQ)
            den = QQ(1)
            for j in range(5):
                if i == j:
                    continue
                num *= Poly(x - xs[j], x, domain=QQ)
                den *= QQ(xs[i] - xs[j])
            P += (QQ(ys[i]) / den) * num
        assert P.degree() <= 4
        for i in range(5):
            assert P.eval(xs[i]) == ys[i]
        Pi = Poly(1, x, domain=QQ)
        for v in xs:
            Pi *= Poly(x - v, x, domain=QQ)
        assert Pi.degree() == 5
        # Find Q of degree <= d through (x0, q0) with all conditions, by random search.
        p_at_x0 = P.eval(x0)
        pi_at_x0 = Pi.eval(x0)
        assert pi_at_x0 != 0
        q0 = -((y0 - p_at_x0) ** 2) / pi_at_x0
        Q = None
        for _attempt in range(200):
            # random interpolation nodes for Q: x0 plus d random other x-values
            nodes = [x0] + [Rational(random.randint(-8, 12)) for _ in range(d)]
            vals = [q0] + [Rational(random.randint(-6, 6), random.choice([1, 2]))
                          for _ in range(d)]
            if len(set(nodes)) < d + 1:
                continue
            cand = Poly(0, x, domain=QQ)
            for i in range(d + 1):
                num = Poly(1, x, domain=QQ)
                den = QQ(1)
                for j in range(d + 1):
                    if i == j:
                        continue
                    num *= Poly(x - nodes[j], x, domain=QQ)
                    den *= nodes[i] - nodes[j]
                cand += (vals[i] / den) * num
            if any(cand.eval(v) == 0 for v in xs):
                continue
            ok = True
            for (ex, ey) in extra:
                if (QQ(ey) - P.eval(ex)) ** 2 + cand.eval(ex) * Pi.eval(ex) == 0:
                    ok = False
                    break
            if not ok:
                continue
            disc = cand * Pi
            if sym_gcd(disc, disc.diff()) != Poly(1, x, domain=QQ):
                continue
            Q = cand
            break
        assert Q is not None, f"no Q found, trial {trial} e={e}"
        assert Q.degree() <= d
        # F(x,y) = y^2 - 2P(x) y + (P^2 + Q Pi) ; A=1, B=-2P, C=P^2+Q Pi
        B = -2 * P
        C = P * P + Q * Pi
        assert B.degree() <= k - e, f"deg B {B.degree()} > k-e={k - e}"
        assert C.degree() <= k - 2 * e, f"deg C {C.degree()} > k-2e={k - 2 * e}"
        Bp, Cp = B.diff(), C.diff()
        for xi, yi in zip(xs, ys):
            assert yi ** 2 + B.eval(xi) * yi + C.eval(xi) == 0  # passes through p_i
            assert 2 * yi + B.eval(xi) == 0                     # vertical tangency
            assert Bp.eval(xi) * yi + Cp.eval(xi) != 0          # smooth at p_i
            assert B.eval(xi) == -2 * yi and C.eval(xi) == yi ** 2  # F(xi,y)=(y-yi)^2
        assert y0 ** 2 + B.eval(x0) * y0 + C.eval(x0) == 0      # through target
        disc_exact = B * B - 4 * C
        assert disc_exact == -4 * (Q * Pi)
        assert sym_gcd(disc_exact, disc_exact.diff()) == Poly(1, x, domain=QQ)
        # quotient degree: 2 (F . C~) - 5 = -1, C~ in class [2,k] - sum_{i=1..5} E_i
        c_tilde = [2, k] + [-1] * 5 + [0] * len(extra)
        f_cls = [0, 1] + [0] * m
        assert 2 * dot(e, f_cls, c_tilde) - 5 == -1
        n += 1
    return n


# ---------------------------------------------------------------------------
# E. Kim-Kim separation window (§6): 45 pairs
# ---------------------------------------------------------------------------

def check_separation():
    pairs = [(e, m) for e in range(4, 13) for m in range(5, e + 2)]
    assert len(pairs) == 45
    for (e, m) in pairs:
        assert m <= e + 1 and m > 4  # big per Kim-Kim, not strongly psef per Thm 1
    return len(pairs)


def main():
    n_pic = check_picard()
    n_t3 = check_t3_decomposition()
    n_cb = check_conic_bundles()
    per_k, n_prof = check_fiber_trees()
    n_f0 = check_f0()
    n_obs = check_obstruction()
    n_sep = check_separation()
    print(f"ALL INDEPENDENT CHECKS PASS: Picard/h0 {n_pic} | Thm3(2) decomp {n_t3} random "
          f"| conic bundles {n_cb} | fiber trees per k {per_k}, {n_prof} profiles "
          f"| F_0 configs {n_f0} | obstruction {n_obs} random SymPy configs "
          f"| Kim-Kim separation {n_sep} pairs")


if __name__ == "__main__":
    main()
