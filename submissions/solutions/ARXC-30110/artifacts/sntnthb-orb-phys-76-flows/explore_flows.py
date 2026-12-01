"""
Exact verification engine for non-orientable local Gamma-flows, local Gamma-tensions,
GLRV character/Frobenius-Schur formulas, and orientability-aware packaged deletion-contraction.
"""

from collections import deque
from fractions import Fraction
import itertools


# ============================================================================
# 1. Finite Groups: multiplication tables, irreps, Frobenius-Schur indicators
# ============================================================================

class FiniteGroup:
    def __init__(self, name, mul_table, irreps):
        """
        elements: 0 .. n-1, with 0 = identity
        mul_table[a][b] = a * b
        irreps: list of (dim, FS_indicator)
        """
        self.name = name
        self.n = len(mul_table)
        self.mul = mul_table
        self.irreps = irreps  # [(n_rho, FS_rho), ...]
        self.inv = [0] * self.n
        for a in range(self.n):
            for b in range(self.n):
                if self.mul[a][b] == 0:
                    self.inv[a] = b
                    break
        # Verify group axioms and sum n_rho^2 == |G| and sum FS*n_rho == #{x: x^2 == 1}
        assert sum(d * d for d, _ in irreps) == self.n
        sq1 = sum(1 for a in range(self.n) if self.mul[a][a] == 0)
        assert sum(fs * d for d, fs in irreps) == sq1, f"{name}: FS check failed"
        for a in range(self.n):
            assert self.mul[0][a] == a and self.mul[a][0] == a
            for b in range(self.n):
                for c in range(self.n):
                    assert self.mul[self.mul[a][b]][c] == self.mul[a][self.mul[b][c]]


def make_cyclic(m):
    mul = [[(a + b) % m for b in range(m)] for a in range(m)]
    # Irreps of Z_m: 1-dim chars omega^k; FS = 1 if 2k = 0 mod m else 0
    irreps = []
    for k in range(m):
        fs = 1 if (2 * k) % m == 0 else 0
        irreps.append((1, fs))
    return FiniteGroup(f"Z_{m}", mul, irreps)


def make_dihedral(m):
    """D_{2m} of order 2m: elements (r_pow, s_bit) -> r_pow + m * s_bit.
    (a, 0)*(b, 0) = (a+b, 0)
    (a, 0)*(b, 1) = (a+b, 1)  Wait: r^a s r^b = r^{a-b} s -> let's use s r = r^{-1} s:
    (r^a s^i)(r^b s^j) = r^{a + (-1)^i b} s^{i ^ j}
    """
    n = 2 * m
    mul = [[0] * n for _ in range(n)]
    for a in range(m):
        for i in range(2):
            x = a + m * i
            for b in range(m):
                for j in range(2):
                    y = b + m * j
                    c = (a + ((-1) ** i) * b) % m
                    k = i ^ j
                    mul[x][y] = c + m * k
    # Irreps of D_{2m}:
    # If m odd: two 1D (FS=1), (m-1)/2 2D (FS=1)
    # If m even: four 1D (FS=1), (m-2)/2 2D (FS=1)
    if m % 2 == 1:
        irreps = [(1, 1), (1, 1)] + [(2, 1)] * ((m - 1) // 2)
    else:
        irreps = [(1, 1)] * 4 + [(2, 1)] * ((m - 2) // 2)
    return FiniteGroup(f"D_{2*m}", mul, irreps)


def make_quaternion():
    """Q_8: 0=1, 1=-1, 2=i, 3=-i, 4=j, 5=-j, 6=k, 7=-k"""
    # Using basis i*j=k, j*k=i, k*i=j, i^2=j^2=k^2=-1
    # Represent each element as (sign in {+1,-1}, unit in {0:1,1:i,2:j,3:k})
    idx_to_pair = [(1, 0), (-1, 0), (1, 1), (-1, 1), (1, 2), (-1, 2), (1, 3), (-1, 3)]
    pair_to_idx = {p: i for i, p in enumerate(idx_to_pair)}
    unit_mul = {
        (0, 0): (1, 0), (0, 1): (1, 1), (0, 2): (1, 2), (0, 3): (1, 3),
        (1, 0): (1, 1), (1, 1): (-1, 0), (1, 2): (1, 3), (1, 3): (-1, 2),
        (2, 0): (1, 2), (2, 1): (-1, 3), (2, 2): (-1, 0), (2, 3): (1, 1),
        (3, 0): (1, 3), (3, 1): (1, 2), (3, 2): (-1, 1), (3, 3): (-1, 0),
    }
    mul = [[0] * 8 for _ in range(8)]
    for a in range(8):
        sa, ua = idx_to_pair[a]
        for b in range(8):
            sb, ub = idx_to_pair[b]
            sc, uc = unit_mul[(ua, ub)]
            mul[a][b] = pair_to_idx[(sa * sb * sc, uc)]
    irreps = [(1, 1), (1, 1), (1, 1), (1, 1), (2, -1)]
    return FiniteGroup("Q_8", mul, irreps)


def make_a4():
    """Alternating group A_4 of order 12 as even permutations of (0,1,2,3)."""
    even_perms = []
    for p in itertools.permutations(range(4)):
        inv_cnt = sum(1 for i in range(4) for j in range(i + 1, 4) if p[i] > p[j])
        if inv_cnt % 2 == 0:
            even_perms.append(p)
    # Put identity first
    even_perms.remove((0, 1, 2, 3))
    even_perms.insert(0, (0, 1, 2, 3))
    p_to_idx = {p: i for i, p in enumerate(even_perms)}
    mul = [[0] * 12 for _ in range(12)]
    for a, pa in enumerate(even_perms):
        for b, pb in enumerate(even_perms):
            pc = tuple(pa[pb[k]] for k in range(4))
            mul[a][b] = p_to_idx[pc]
    # Irreps of A_4: trivial (1,1), two complex 1D (1,0), (1,0), one real 3D (3,1)
    irreps = [(1, 1), (1, 0), (1, 0), (3, 1)]
    return FiniteGroup("A_4", mul, irreps)


GROUPS = [
    make_cyclic(2),
    make_cyclic(3),
    make_cyclic(4),
    make_dihedral(3),   # S_3 = D_6
    make_dihedral(4),   # D_8 (D_4 in symmetry notation)
    make_quaternion(),  # Q_8
    make_a4(),          # A_4
]


# ============================================================================
# 2. Premaps (Tutte representation of ribbon graphs, incl. isolated vertices)
# ============================================================================

def perm_cycles(perm_dict):
    """Return list of cycles (as tuples) of a permutation dict on keys."""
    seen = set()
    cycles = []
    for x in perm_dict:
        if x not in seen:
            cyc = []
            cur = x
            while cur not in seen:
                seen.add(cur)
                cyc.append(cur)
                cur = perm_dict[cur]
            cycles.append(tuple(cyc))
    return cycles


class Premap:
    """
    Represents a (possibly disconnected, possibly with isolated vertices) map/ribbon graph:
    - crosses: set/list of crosses (4 per edge)
    - theta, sigma, tau: dicts on crosses
    - empty_vertex_pairs: int (number of isolated vertices; each has a pair of empty tau-cycles)
    """
    def __init__(self, crosses, theta, sigma, tau, empty_vertex_pairs=0):
        self.C = list(crosses)
        self.theta = dict(theta)
        self.sigma = dict(sigma)
        self.tau = dict(tau)
        self.empty_v = empty_vertex_pairs
        self._validate()

    def _validate(self):
        Cset = set(self.C)
        assert len(Cset) == len(self.C)
        assert len(self.C) % 4 == 0
        for a in self.C:
            t = self.theta[a]
            s = self.sigma[a]
            ts = self.theta[s]
            assert self.theta[t] == a
            assert self.sigma[s] == a
            assert self.sigma[t] == ts
            assert len({a, t, s, ts}) == 4
            # tau * sigma == sigma * tau^-1  <=>  tau(sigma(tau(a))) == sigma(a)
            assert self.tau[self.sigma[self.tau[a]]] == s
        # Check axiom 4: a and sigma(a) in distinct tau-cycles
        cycs = perm_cycles(self.tau)
        c_to_idx = {}
        for idx, cyc in enumerate(cycs):
            for x in cyc:
                c_to_idx[x] = idx
        for a in self.C:
            assert c_to_idx[a] != c_to_idx[self.sigma[a]]

    def edges(self):
        """List of edges, each as canonical tuple (a, theta[a], sigma[a], theta[sigma[a]])."""
        seen = set()
        res = []
        for a in self.C:
            if a not in seen:
                e = (a, self.theta[a], self.sigma[a], self.theta[self.sigma[a]])
                seen.update(e)
                res.append(e)
        return res

    def vertices(self):
        """
        Return list of vertices. Each vertex is represented as a pair of tau-cycles
        (cyc1, cyc2) where cyc2 = tuple(sigma[x] for x in reversed(cyc1)),
        or ((), ()) for isolated vertices.
        """
        cycs = perm_cycles(self.tau)
        used = set()
        verts = []
        cyc_by_elem = {}
        for i, cyc in enumerate(cycs):
            for x in cyc:
                cyc_by_elem[x] = i
        for i, cyc in enumerate(cycs):
            if i not in used:
                j = cyc_by_elem[self.sigma[cyc[0]]]
                assert i != j
                used.add(i)
                used.add(j)
                verts.append((cyc, cycs[j]))
        for _ in range(self.empty_v):
            verts.append(((), ()))
        return verts

    def phi(self):
        """phi = tau * theta * sigma (i.e. phi(a) = tau[theta[sigma[a]]])."""
        return {a: self.tau[self.theta[self.sigma[a]]] for a in self.C}

    def dual(self):
        """M* = (sigma, theta, phi; C) with same empty_v as empty face pairs -> wait:
        empty vertex pairs of M become empty face pairs of M*, wait: in premaps,
        an isolated vertex has empty tau-cycle AND empty phi-cycle!"""
        return Premap(self.C, self.sigma, self.theta, self.phi(), self.empty_v)

    def faces(self):
        return self.dual().vertices()

    def connected_components(self):
        """Return list of connected Premap components."""
        seen = set()
        comps = []
        for a in self.C:
            if a not in seen:
                q = deque([a])
                comp_C = []
                seen.add(a)
                while q:
                    x = q.popleft()
                    comp_C.append(x)
                    for y in (self.theta[x], self.sigma[x], self.tau[x]):
                        if y not in seen:
                            seen.add(y)
                            q.append(y)
                sub = Premap(
                    comp_C,
                    {x: self.theta[x] for x in comp_C},
                    {x: self.sigma[x] for x in comp_C},
                    {x: self.tau[x] for x in comp_C},
                    0
                )
                comps.append(sub)
        for _ in range(self.empty_v):
            comps.append(Premap([], {}, {}, {}, 1))
        return comps

    def is_orientable(self):
        """Connected map is orientable iff <theta*sigma, tau> has 2 orbits on C (1 if non-orientable).
        Empty map (0 edges) is orientable."""
        for comp in self.connected_components():
            if not comp.C:
                continue
            seen = set()
            orbits = 0
            for a in comp.C:
                if a not in seen:
                    orbits += 1
                    q = deque([a])
                    seen.add(a)
                    while q:
                        x = q.popleft()
                        for y in (comp.theta[comp.sigma[x]], comp.tau[x]):
                            if y not in seen:
                                seen.add(y)
                                q.append(y)
            assert orbits in (1, 2)
            if orbits == 1:
                return False
        return True

    def stats(self):
        v = len(self.vertices())
        e = len(self.edges())
        f = len(self.faces())
        k = len(self.connected_components())
        gamma = 2 * k - v + e - f
        ori = self.is_orientable()
        return {"v": v, "e": e, "f": f, "k": k, "gamma": gamma, "orientable": ori}

    def delete(self, e):
        """Delete edge e = (a, theta a, sigma a, theta sigma a)."""
        eset = set(e)
        C_new = [x for x in self.C if x not in eset]
        tau_new = {}
        for b in C_new:
            cur = self.tau[b]
            while cur in eset:
                cur = self.tau[cur]
            tau_new[b] = cur
        # Count cycles of tau that contain ONLY crosses in eset
        extra_empty_cycs = 0
        for cyc in perm_cycles(self.tau):
            if all(x in eset for x in cyc):
                extra_empty_cycs += 1
        assert extra_empty_cycs % 2 == 0
        return Premap(
            C_new,
            {x: self.theta[x] for x in C_new},
            {x: self.sigma[x] for x in C_new},
            tau_new,
            self.empty_v + extra_empty_cycs // 2,
        )

    def contract(self, e):
        """Contract edge e = (a, theta a, sigma a, theta sigma a).
        By Proposition p.del_dual_cont, M/e = (M* \\ e)*.
        """
        return self.dual().delete(e).dual()

    def edge_type(self, e):
        a = e[0]
        ta = self.theta[a]
        sa = self.sigma[a]
        tsa = self.theta[sa]
        verts = self.vertices()
        v_map = {}
        for vi, (c1, c2) in enumerate(verts):
            for x in c1:
                v_map[x] = (vi, 0)
            for x in c2:
                v_map[x] = (vi, 1)
        if v_map[a][0] != v_map[ta][0]:
            return "non-loop"
        # loop: check if a and theta[a] are in same tau-cycle
        if v_map[a] == v_map[ta]:
            return "twisted-loop"
        assert v_map[a] == v_map[tsa]
        return "untwisted-loop"


# ============================================================================
# 3. Direct enumeration & GLRV formula for q_G and p_G
# ============================================================================

def count_flows_bruteforce(M: Premap, G: FiniteGroup):
    """Return (q1, q_nowhere_id) directly from GLRV Definition d.flows_premaps."""
    edges = M.edges()
    verts = M.vertices()
    m = len(edges)
    cross_to_edge_idx = {}
    for idx, (a, ta, sa, tsa) in enumerate(edges):
        # Assign g to a and theta[a], g^{-1} to sigma[a] and theta[sigma[a]]
        cross_to_edge_idx[a] = (idx, False)
        cross_to_edge_idx[ta] = (idx, False)
        cross_to_edge_idx[sa] = (idx, True)
        cross_to_edge_idx[tsa] = (idx, True)

    # For each vertex, pick one of the two cycles
    vert_eqs = []
    for c1, c2 in verts:
        if c1:
            vert_eqs.append([cross_to_edge_idx[x] for x in c1])

    q1 = 0
    q_nw = 0
    for assign in itertools.product(range(G.n), repeat=m):
        ok = True
        for eq in vert_eqs:
            prod = 0
            for idx, is_inv in eq:
                val = G.inv[assign[idx]] if is_inv else assign[idx]
                prod = G.mul[prod][val]
            if prod != 0:
                ok = False
                break
        if ok:
            q1 += 1
            if all(v != 0 for v in assign):
                q_nw += 1
    return q1, q_nw


def count_tensions_bruteforce(M: Premap, G: FiniteGroup):
    return count_flows_bruteforce(M.dual(), G)


def q1_connected_glrv(M: Premap, G: FiniteGroup):
    """Theorem flow_count / tensioncount for connected map M (q1)."""
    st = M.stats()
    assert st["k"] == 1
    gamma = st["gamma"]
    ori = st["orientable"]
    if ori:
        s = sum(Fraction(d) ** (2 - gamma) for d, _ in G.irreps)
    else:
        s = sum(Fraction(fs) ** gamma * Fraction(d) ** (2 - gamma) for d, fs in G.irreps)
    res = Fraction(G.n) ** (st["e"] - st["v"]) * s
    assert res.denominator == 1
    return int(res)


def q_glrv(M: Premap, G: FiniteGroup):
    """Exact GLRV inclusion-exclusion formula for q_G(M)."""
    edges = M.edges()
    m = len(edges)
    total = 0
    for r in range(m + 1):
        for keep in itertools.combinations(range(m), r):
            keep_set = set(keep)
            sub = M
            for idx, e in enumerate(edges):
                if idx not in keep_set:
                    sub = sub.delete(e)
            prod = 1
            for comp in sub.connected_components():
                prod *= q1_connected_glrv(comp, G)
            sign = (-1) ** (m - r)
            total += sign * prod
    return total


# ============================================================================
# 4. Orientability-Aware Packaged Ribbon Graph & Deletion-Contraction Recurrence
# ============================================================================

class OriPackagedV:
    """
    Vertex-packaged ribbon graph with orientability tracking:
    - M: Premap
    - V_blocks: list of sets of vertices (each vertex identified by index in M.vertices())
      Actually let's represent vertices of M by canonical cycle-pair keys (frozenset of crosses, or unique ID for isolated vertices)
      Better: track an explicit vertex ID for every tau-cycle-pair, OR build directly on Premap!
    Let's represent each vertex of M cleanly by a unique integer id, and store:
    - M: Premap (with an explicit list of isolated vertex IDs if any, wait: in Premap let's track vertex blocks directly using cross sets + isolated vertex labels!)
    Even cleaner: store:
    - M: Premap
    - v_labels: list of length len(M.vertices()) giving unique vertex IDs? Wait: when M deletes or contracts an edge, we just track which crosses belong to which vertex!
    Let's do it completely cleanly via a dictionary mapping each tau-cycle (or isolated vertex) to its block ID, plus:
    - block_w: dict block_id -> int (Euler weight >= 0)
    - block_no: dict block_id -> bool (True if a non-orientable contraction happened inside this block)
    - E_plus: set of crosses forming ONE chosen tau-cycle per non-isolated vertex!
    """
    def __init__(self, M: Premap, cross_to_block, iso_blocks, block_w, block_no, E_plus):
        self.M = M
        self.cross_to_block = dict(cross_to_block)  # cross -> block_id
        self.iso_blocks = list(iso_blocks)  # list of block_ids, one per isolated vertex in M.empty_v
        assert len(self.iso_blocks) == M.empty_v
        self.block_w = dict(block_w)        # block_id -> int
        self.block_no = dict(block_no)      # block_id -> bool
        self.E_plus = set(E_plus)           # set of crosses: exactly 1 cycle per non-isolated vertex
        self._validate()

    @classmethod
    def from_premap(cls, M: Premap):
        cross_to_block = {}
        E_plus = set()
        block_w = {}
        block_no = {}
        iso_blocks = []
        verts = M.vertices()
        for bid, (c1, c2) in enumerate(verts):
            block_w[bid] = 0
            block_no[bid] = False
            if c1:
                for x in c1:
                    cross_to_block[x] = bid
                for x in c2:
                    cross_to_block[x] = bid
                E_plus.update(c1)
            else:
                iso_blocks.append(bid)
        return cls(M, cross_to_block, iso_blocks, block_w, block_no, E_plus)

    def _validate(self):
        # Verify E_plus has exactly one cycle per non-isolated vertex
        for c1, c2 in self.M.vertices():
            if c1:
                in1 = all(x in self.E_plus for x in c1)
                in2 = all(x in self.E_plus for x in c2)
                assert in1 ^ in2, "E_plus must contain exactly one cycle per vertex"
                bs = {self.cross_to_block[x] for x in c1 + c2}
                assert len(bs) == 1
        assert len(self.E_plus) == len(self.M.C) // 2

    def blocks(self):
        return sorted(self.block_w.keys())

    def block_sizes(self):
        sizes = {b: 0 for b in self.block_w}
        for c1, c2 in self.M.vertices():
            if c1:
                b = self.cross_to_block[c1[0]]
                sizes[b] += 1
        for b in self.iso_blocks:
            sizes[b] += 1
        return sizes

    def edge_sign(self, e):
        """+1 if untwisted wrt E_plus, -1 if twisted wrt E_plus."""
        a = e[0]
        ta = self.M.theta[a]
        sa = self.M.sigma[a]
        tsa = self.M.theta[sa]
        # Make sure we pick a in E_plus (or sa in E_plus)
        if a in self.E_plus:
            # untwisted iff tsa in E_plus, twisted iff ta in E_plus
            if tsa in self.E_plus:
                return 1
            assert ta in self.E_plus
            return -1
        else:
            assert sa in self.E_plus
            if ta in self.E_plus:
                return 1
            assert tsa in self.E_plus
            return -1

    def edge_blocks(self, e):
        a = e[0]
        ta = self.M.theta[a]
        return self.cross_to_block[a], self.cross_to_block[ta]

    def mu(self, e):
        bu, bv = self.edge_blocks(e)
        return 1 if bu == bv else 2

    def delete(self, e):
        M2 = self.M.delete(e)
        eset = set(e)
        c2b = {x: b for x, b in self.cross_to_block.items() if x not in eset}
        E_plus2 = {x for x in self.E_plus if x not in eset}
        iso2 = list(self.iso_blocks)
        # Check which tau-cycles of M were purely in eset
        cycs = perm_cycles(self.M.tau)
        used_empty = set()
        for c1, c2 in self.M.vertices():
            if c1 and all(x in eset for x in c1):
                iso2.append(self.cross_to_block[c1[0]])
        return OriPackagedV(M2, c2b, iso2, self.block_w, self.block_no, E_plus2)

    def flip_block(self, bid):
        """Flip E_plus on all vertices in block bid."""
        new_Ep = set(self.E_plus)
        for c1, c2 in self.M.vertices():
            if c1 and self.cross_to_block[c1[0]] == bid:
                if c1[0] in new_Ep:
                    new_Ep.difference_update(c1)
                    new_Ep.update(c2)
                else:
                    new_Ep.difference_update(c2)
                    new_Ep.update(c1)
        return OriPackagedV(self.M, self.cross_to_block, self.iso_blocks, self.block_w, self.block_no, new_Ep)

    def contract(self, e):
        a = e[0]
        ta = self.M.theta[a]
        sa = self.M.sigma[a]
        tsa = self.M.theta[sa]
        # Orient a in E_plus
        if a not in self.E_plus:
            a, ta, sa, tsa = sa, tsa, a, ta
        assert a in self.E_plus
        etype = self.M.edge_type(e)
        bu = self.cross_to_block[a]
        bv = self.cross_to_block[ta]
        cur = self

        if etype == "non-loop" and bu != bv:
            if cur.edge_sign(e) == -1:
                cur = cur.flip_block(bv)
            # Now edge_sign(e) == +1, so tsa in E_plus!
            assert tsa in cur.E_plus
            M2 = cur.M.contract(e)
            eset = {a, ta, sa, tsa}
            c2b = {}
            for x, b in cur.cross_to_block.items():
                if x not in eset:
                    c2b[x] = bu if b == bv else b
            iso2 = [bu if b == bv else b for b in cur.iso_blocks]
            bw = dict(cur.block_w)
            bw[bu] = bw[bu] + bw[bv]
            del bw[bv]
            bno = dict(cur.block_no)
            bno[bu] = bno[bu] or bno[bv]
            del bno[bv]
            Ep2 = {x for x in cur.E_plus if x not in eset}
            # Any vertex that became isolated (empty cycle from merging two degree-1 vertices!)
            # Let's check M2.empty_v - cur.M.empty_v
            extra = M2.empty_v - cur.M.empty_v
            for _ in range(extra):
                iso2.append(bu)
            return OriPackagedV(M2, c2b, iso2, bw, bno, Ep2)

        elif etype == "non-loop" and bu == bv:
            sgn = cur.edge_sign(e)
            M2 = cur.M.contract(e)
            eset = {a, ta, sa, tsa}
            c2b = {x: b for x, b in cur.cross_to_block.items() if x not in eset}
            iso2 = list(cur.iso_blocks)
            bw = dict(cur.block_w)
            bw[bu] += 1
            bno = dict(cur.block_no)
            if sgn == +1:
                assert tsa in cur.E_plus
                Ep2 = {x for x in cur.E_plus if x not in eset}
            else:
                # ta in cur.E_plus, so tsa NOT in cur.E_plus -> v's E_plus cycle flips!
                assert ta in cur.E_plus
                bno[bu] = True
                # Find the tau-cycle of v (containing ta) and flip it in Ep2
                v_cyc_ta = None
                v_cyc_tsa = None
                for c1, c2 in cur.M.vertices():
                    if ta in c1:
                        v_cyc_ta, v_cyc_tsa = c1, c2
                        break
                    if ta in c2:
                        v_cyc_ta, v_cyc_tsa = c2, c1
                        break
                Ep2 = set(cur.E_plus)
                Ep2.difference_update(v_cyc_ta)
                Ep2.update(v_cyc_tsa)
                Ep2.difference_update(eset)
            extra = M2.empty_v - cur.M.empty_v
            for _ in range(extra):
                iso2.append(bu)
            return OriPackagedV(M2, c2b, iso2, bw, bno, Ep2)

        elif etype == "untwisted-loop":
            assert bu == bv
            assert tsa in cur.E_plus
            M2 = cur.M.contract(e)
            eset = {a, ta, sa, tsa}
            c2b = {x: b for x, b in cur.cross_to_block.items() if x not in eset}
            iso2 = list(cur.iso_blocks)
            bw = dict(cur.block_w)
            bw[bu] += 1
            bno = dict(cur.block_no)
            Ep2 = {x for x in cur.E_plus if x not in eset}
            extra = M2.empty_v - cur.M.empty_v
            for _ in range(extra):
                iso2.append(bu)
            return OriPackagedV(M2, c2b, iso2, bw, bno, Ep2)

        elif etype == "twisted-loop":
            assert bu == bv
            assert ta in cur.E_plus
            M2 = cur.M.contract(e)
            eset = {a, ta, sa, tsa}
            c2b = {x: b for x, b in cur.cross_to_block.items() if x not in eset}
            iso2 = list(cur.iso_blocks)
            bw = dict(cur.block_w)
            bw[bu] += 1
            bno = dict(cur.block_no)
            bno[bu] = True
            # Find X and Y in E_plus cycle (a, X, ta, Y) -> new E_plus cycle is (X, Y^{-1})
            cyc_pos = None
            for c1, c2 in cur.M.vertices():
                if a in c1:
                    cyc_pos = c1
                    break
                if a in c2:
                    cyc_pos = c2
                    break
            idx_a = cyc_pos.index(a)
            rot = cyc_pos[idx_a:] + cyc_pos[:idx_a]
            idx_ta = rot.index(ta)
            X = rot[1:idx_ta]
            Y = rot[idx_ta + 1:]
            Ep2 = set(cur.E_plus)
            # Remove all of cyc_pos and its sigma-partner, then add X and sigma(Y)
            Ep2.difference_update(cyc_pos)
            Ep2.difference_update(cur.M.sigma[x] for x in cyc_pos)
            Ep2.update(X)
            Ep2.update(cur.M.sigma[y] for y in Y)
            extra = M2.empty_v - cur.M.empty_v
            for _ in range(extra):
                iso2.append(bu)
            return OriPackagedV(M2, c2b, iso2, bw, bno, Ep2)

        raise ValueError(f"Unknown edge type {etype}")

    def packaging_components(self):
        """Connected components of the signed packaging graph G(M; V)."""
        adj = {b: [] for b in self.blocks()}
        for e in self.M.edges():
            bu, bv = self.edge_blocks(e)
            sgn = self.edge_sign(e)
            adj[bu].append((bv, e, sgn))
            if bu != bv:
                adj[bv].append((bu, e, sgn))
        seen = set()
        comps = []
        for b in self.blocks():
            if b not in seen:
                q = deque([b])
                seen.add(b)
                comp_blocks = []
                comp_edges = set()
                while q:
                    x = q.popleft()
                    comp_blocks.append(x)
                    for y, e, sgn in adj[x]:
                        comp_edges.add(e)
                        if y not in seen:
                            seen.add(y)
                            q.append(y)
                comps.append((comp_blocks, list(comp_edges)))
        return comps

    def is_component_orientable(self, comp_blocks, comp_edges):
        if any(self.block_no[b] for b in comp_blocks):
            return False
        # Check if signed graph on comp_blocks with comp_edges is balanced (2-colorable wrt signs)
        adj = {b: [] for b in comp_blocks}
        for e in comp_edges:
            bu, bv = self.edge_blocks(e)
            sgn = self.edge_sign(e)
            if bu == bv:
                if sgn == -1:
                    return False
            else:
                adj[bu].append((bv, sgn))
                adj[bv].append((bu, sgn))
        color = {}
        for b in comp_blocks:
            if b not in color:
                color[b] = 1
                q = deque([b])
                while q:
                    x = q.popleft()
                    for y, sgn in adj[x]:
                        req = color[x] * sgn
                        if y not in color:
                            color[y] = req
                            q.append(y)
                        elif color[y] != req:
                            return False
        return True


def q_recurrence(pG: OriPackagedV, G: FiniteGroup):
    """Compute q_G(pG_V) recursively using deletion-contraction and edgeless base case!"""
    edges = pG.M.edges()
    if not edges:
        # Edgeless base case!
        sizes = pG.block_sizes()
        prod = Fraction(1)
        for b in pG.blocks():
            gamma_b = 1 + pG.block_w[b] - sizes[b]
            if not pG.block_no[b]:
                s = sum(Fraction(d) ** (2 - gamma_b) for d, _ in G.irreps)
            else:
                assert gamma_b >= 1
                s = sum(Fraction(fs) ** gamma_b * Fraction(d) ** (2 - gamma_b) for d, fs in G.irreps)
            prod *= Fraction(1, G.n) * s
        return prod

    e = edges[0]
    mu = pG.mu(e)
    return Fraction(G.n) ** (2 - mu) * q_recurrence(pG.contract(e), G) - q_recurrence(pG.delete(e), G)


# ============================================================================
# 5. Build non-orientable test maps and verify EVERYTHING!
# ============================================================================

def make_premap_from_cycles(vert_cycles_pos, edge_specs, empty_v=0):
    """
    Helper to construct a Premap from a signed rotation system!
    - vert_cycles_pos: list of lists of half-edge labels (positive cyclic order around each vertex).
      Wait: each edge e_id appears twice across vert_cycles_pos (either at two vertices or twice at one).
    - edge_specs: dict edge_id -> (h1, h2, twisted_bool)
      where h1, h2 are the two occurrences (half-edges) in vert_cycles_pos.
    We create 4 crosses per edge: (h1, +), (h1, -), (h2, +), (h2, -).
    - sigma swaps (h, +) <-> (h, -)
    - If untwisted: theta swaps (h1, +) <-> (h2, -), (h1, -) <-> (h2, +) so theta*sigma swaps (h1,+)<->(h2,+)!
      Wait: check surfaceTutte.tex eq (eq:non-twisted_loop):
      tau = (a X theta*sigma(a) Y) (sigma(a) Y^-1 theta(a) X^-1)
      Here a=(h1,+), theta*sigma(a)=(h2,+) => theta(a) = sigma(h2,+) = (h2,-)! YES!
    - If twisted: theta swaps (h1, +) <-> (h2, +), (h1, -) <-> (h2, -)
      Check eq (eq:twisted_loop):
      tau = (a X theta(a) Y) (sigma(a) Y^-1 theta*sigma(a) X^-1)
      Here a=(h1,+), theta(a)=(h2,+)! YES!
    """
    C = []
    theta = {}
    sigma = {}
    tau = {}
    for eid, (h1, h2, twisted) in edge_specs.items():
        p1, m1 = (h1, 1), (h1, -1)
        p2, m2 = (h2, 1), (h2, -1)
        C.extend([p1, m1, p2, m2])
        sigma[p1], sigma[m1] = m1, p1
        sigma[p2], sigma[m2] = m2, p2
        if not twisted:
            theta[p1], theta[m2] = m2, p1
            theta[m1], theta[p2] = p2, m1
        else:
            theta[p1], theta[p2] = p2, p1
            theta[m1], theta[m2] = m2, m1
    for cyc in vert_cycles_pos:
        k = len(cyc)
        if k == 0:
            empty_v += 1
            continue
        for i in range(k):
            h_cur = cyc[i]
            h_nxt = cyc[(i + 1) % k]
            tau[(h_cur, 1)] = (h_nxt, 1)
            tau[(h_nxt, -1)] = (h_cur, -1)
    return Premap(C, theta, sigma, tau, empty_v)


def build_test_maps():
    maps = []

    # 1. Single untwisted loop (plane)
    maps.append(("untwisted_loop", make_premap_from_cycles(
        [["e1", "e2"]],
        {"e": ("e1", "e2", False)}
    )))

    # 2. Single twisted loop (RP^2)
    maps.append(("twisted_loop_RP2", make_premap_from_cycles(
        [["e1", "e2"]],
        {"e": ("e1", "e2", True)}
    )))

    # 3. Torus bouquet (2 untwisted interlaced loops)
    maps.append(("torus_bouquet", make_premap_from_cycles(
        [["e1", "f1", "e2", "f2"]],
        {"e": ("e1", "e2", False), "f": ("f1", "f2", False)}
    )))

    # 4. Klein bottle bouquet A: 1 untwisted + 1 twisted, interlaced
    maps.append(("klein_interlaced_UT", make_premap_from_cycles(
        [["e1", "f1", "e2", "f2"]],
        {"e": ("e1", "e2", False), "f": ("f1", "f2", True)}
    )))

    # 5. Klein bottle bouquet B: 2 twisted, interlaced
    maps.append(("klein_interlaced_TT", make_premap_from_cycles(
        [["e1", "f1", "e2", "f2"]],
        {"e": ("e1", "e2", True), "f": ("f1", "f2", True)}
    )))

    # 6. Klein bottle bouquet C: 2 twisted, non-interlaced
    maps.append(("klein_noninterlaced_TT", make_premap_from_cycles(
        [["e1", "e2", "f1", "f2"]],
        {"e": ("e1", "e2", True), "f": ("f1", "f2", True)}
    )))

    # 7. 2-edge dipole with 1 twist (Mobius band)
    maps.append(("dipole2_twisted", make_premap_from_cycles(
        [["e1", "f1"], ["e2", "f2"]],
        {"e": ("e1", "e2", False), "f": ("f1", "f2", True)}
    )))

    # 8. 3-edge dipole with 1 twist (RP^2, theta graph)
    maps.append(("dipole3_1twist", make_premap_from_cycles(
        [["e1", "f1", "g1"], ["e2", "f2", "g2"]],
        {"e": ("e1", "e2", False), "f": ("f1", "f2", False), "g": ("g1", "g2", True)}
    )))

    # 9. 3-edge dipole with crossing + twist (Klein bottle)
    maps.append(("dipole3_cross_twist", make_premap_from_cycles(
        [["e1", "f1", "g1"], ["e2", "g2", "f2"]],
        {"e": ("e1", "e2", False), "f": ("f1", "f2", False), "g": ("g1", "g2", True)}
    )))

    # 10. 3-bouquet (N_3: 3 twisted loops, 2 interlaced + 1 separate)
    maps.append(("bouquet3_N3", make_premap_from_cycles(
        [["e1", "f1", "e2", "f2", "g1", "g2"]],
        {"e": ("e1", "e2", True), "f": ("f1", "f2", True), "g": ("g1", "g2", True)}
    )))

    # 11. 3-bouquet (1 untwisted + 1 untwisted interlaced + 1 twisted -> N_3)
    maps.append(("bouquet3_UUT_N3", make_premap_from_cycles(
        [["e1", "f1", "e2", "f2", "g1", "g2"]],
        {"e": ("e1", "e2", False), "f": ("f1", "f2", False), "g": ("g1", "g2", True)}
    )))

    # 12. 2-vertex graph: bridge + 1 twisted loop on each vertex (Klein bottle with bridge!)
    maps.append(("two_twisted_loops_bridge", make_premap_from_cycles(
        [["e1", "e2", "b1"], ["b2", "f1", "f2"]],
        {"e": ("e1", "e2", True), "b": ("b1", "b2", False), "f": ("f1", "f2", True)}
    )))

    # 13. Triangle with 1 twisted edge (RP^2)
    maps.append(("triangle_1twist", make_premap_from_cycles(
        [["e1", "g2"], ["e2", "f1"], ["f2", "g1"]],
        {"e": ("e1", "e2", False), "f": ("f1", "f2", False), "g": ("g1", "g2", True)}
    )))

    # 14. 2-vertex graph: untwisted non-loop + twisted loop + untwisted loop interlaced at u
    maps.append(("mixed_2v_3e", make_premap_from_cycles(
        [["e1", "f1", "e2", "g1"], ["g2"]],
        {"e": ("e1", "e2", False), "f": ("f1", "g2", False), "g": ("g1", "g2", False)}
    )) if False else ("mixed_2v_3e", make_premap_from_cycles(
        [["e1", "f1", "e2", "g1"], ["g2"]],
        {"e": ("e1", "e2", False), "f": ("f1", "f2", True), "g": ("g1", "g2", False)}
    )) if False else ("mixed_2v_3e", make_premap_from_cycles(
        [["e1", "f1", "e2", "g1", "f2"], ["g2"]],
        {"e": ("e1", "e2", False), "f": ("f1", "f2", True), "g": ("g1", "g2", False)}
    )))

    # 15. K_4 in RP^2 (4 vertices, 6 edges -> 4-cycle planar + 2 twisted diagonals? Wait: K4 in RP^2 has 3 faces: chi=4-6+3=1)
    # Wait: K_4 in RP^2: antipodal projection of cube? No, K_4 in RP^2 is projective planar:
    # Take 4-cycle 0-1-2-3-0 (untwisted) + diagonals 0-2 (twisted) and 1-3 (twisted)Wait: 0-2 and 1-3 cross through crosscap!
    # In RP^2, 0-2 and 1-3 both cross the crosscap without intersecting, and each has a twist!
    # Cyclic orders: v0: (01, 02, 03), v1: (12, 13, 10), v2: (23, 20, 21), v3: (30, 31, 32)
    maps.append(("K4_RP2", make_premap_from_cycles(
        [["e01a", "e02a", "e03a"], ["e12a", "e13a", "e01b"], ["e23a", "e02b", "e12b"], ["e03b", "e13b", "e23b"]],
        {
            "e01": ("e01a", "e01b", False),
            "e12": ("e12a", "e12b", False),
            "e23": ("e23a", "e23b", False),
            "e03": ("e03a", "e03b", False),
            "e02": ("e02a", "e02b", True),
            "e13": ("e13a", "e13b", True),
        }
    )))

    return maps


def main():
    maps = build_test_maps()
    print(f"Testing {len(maps)} maps across {len(GROUPS)} finite groups...\n")
    for name, M in maps:
        st = M.stats()
        print(f"Map {name:26s}: v={st['v']} e={st['e']} f={st['f']} k={st['k']} gamma={st['gamma']} ori={st['orientable']}")
        # Verify duality del/con on all edges
        for e in M.edges():
            assert (M.delete(e)).dual().stats() == (M.dual().contract(e)).stats()
            assert (M.contract(e)).dual().stats() == (M.dual().delete(e)).stats()
        pG = OriPackagedV.from_premap(M)
        pG_dual = OriPackagedV.from_premap(M.dual())
        for G in GROUPS:
            q_glrv_val = q_glrv(M, G)
            q_rec_val = q_recurrence(pG, G)
            assert q_rec_val.denominator == 1 and int(q_rec_val) == q_glrv_val, (
                f"MISMATCH FLOW on {name}, {G.name}: rec={q_rec_val}, glrv={q_glrv_val}"
            )
            p_glrv_val = q_glrv(M.dual(), G)
            p_rec_val = q_recurrence(pG_dual, G)
            assert p_rec_val.denominator == 1 and int(p_rec_val) == p_glrv_val, (
                f"MISMATCH TENSION on {name}, {G.name}: rec={p_rec_val}, glrv={p_glrv_val}"
            )
            # For small maps (e <= 3), also cross-check directly against brute-force enumeration!
            if st["e"] <= 3:
                _, q_bf = count_flows_bruteforce(M, G)
                _, p_bf = count_tensions_bruteforce(M, G)
                assert q_bf == q_glrv_val, f"BF flow mismatch {name} {G.name}: {q_bf} vs {q_glrv_val}"
                assert p_bf == p_glrv_val, f"BF tension mismatch {name} {G.name}: {p_bf} vs {p_glrv_val}"
    print("\nALL TESTS PASSED! ZERO MISMATCHES!")


if __name__ == "__main__":
    main()
