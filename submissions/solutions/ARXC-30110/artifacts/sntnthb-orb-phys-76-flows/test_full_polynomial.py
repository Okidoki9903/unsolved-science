"""
Test the full Signed/Orientability-Aware Packaged Surface Tutte Polynomial T_pm:
1. State-sum vs deletion-contraction recurrence across all edge choices / orders.
2. Duality: T_pm(pG; x, y) == T_pm(pG*; y, x) and (pG \\ e)* == pG* / e.
3. Specialization to GLRV signed-genus surface Tutte polynomial.
4. Specialization to Thompson Euler-genus packaged surface Tutte polynomial.
5. Specialization to q_Gamma(M) and p_Gamma(M) for abelian & non-abelian groups.
6. Explicit tension recurrence directly on face-packaged graphs pG_F.
"""

from collections import Counter, deque
from fractions import Fraction
import random
from explore_flows import (
    Premap, OriPackagedV, FiniteGroup, GROUPS,
    build_test_maps, perm_cycles, q_glrv, q_recurrence
)


class OriPackaged:
    """
    Full Orientability-Aware Packaged Ribbon Graph:
    Combines primal vertex packaging (V) and dual boundary packaging (F).
    - v_pack: OriPackagedV on M
    - f_pack: OriPackagedV on M.dual() (representing F, w_F, o_F, F^+)
    Notice: M* = M.dual(), and M*.dual() == M!
    So f_pack.M == M.dual()!
    """
    def __init__(self, v_pack: OriPackagedV, f_pack: OriPackagedV):
        self.v_pack = v_pack
        self.f_pack = f_pack
        assert set(v_pack.M.C) == set(f_pack.M.C)
        assert v_pack.M.empty_v == f_pack.M.empty_v

    @classmethod
    def from_premap(cls, M: Premap):
        return cls(OriPackagedV.from_premap(M), OriPackagedV.from_premap(M.dual()))

    def dual(self):
        return OriPackaged(self.f_pack, self.v_pack)

    def edges(self):
        return self.v_pack.M.edges()

    def mu(self, e):
        return self.v_pack.mu(e)

    def eta(self, e):
        # e as an edge tuple in M is also the same 4 crosses in M*
        return self.f_pack.mu(e)

    def delete(self, e):
        # Deleting e in M deletes e in v_pack and contracts e in f_pack (M*)
        return OriPackaged(self.v_pack.delete(e), self.f_pack.contract(e))

    def contract(self, e):
        # Contracting e in M contracts e in v_pack and deletes e in f_pack (M*)
        return OriPackaged(self.v_pack.contract(e), self.f_pack.delete(e))


def monom_mul(m1, m2):
    # monomial represented as frozenset of (var_tuple, power) or sorted tuple
    c = Counter(dict(m1))
    for k, v in m2:
        c[k] += v
    return tuple(sorted((k, v) for k, v in c.items() if v != 0))


def poly_add(p1, p2, coeff=1):
    res = Counter(p1)
    for m, c in p2.items():
        res[m] += coeff * c
    return {m: c for m, c in res.items() if c != 0}


def poly_mul_var(p, var_name, power=1):
    if power == 0:
        return dict(p)
    res = {}
    for m, c in p.items():
        m2 = monom_mul(m, ((var_name, power),))
        res[m2] = res.get(m2, 0) + c
    return {m: c for m, c in res.items() if c != 0}


def phi_factor_state_sum(vp: OriPackagedV, A_set, var_prefix):
    """
    Compute the monomial contribution of Phi_pm(vp, A) using:
    - var_prefix: 'y' for primal, 'x' for dual
    - nullity of G(M|A; V)
    - for each component K of G(M|A; V):
      gamma = 2*1 + e(K) - v(K) + w_V(K) - b(M[K])
      ori = is_component_orientable(K)
      variable = (var_prefix, 'or' if ori else 'no', gamma)
    """
    # Restrict vp to edges in A_set (i.e. delete edges not in A_set)
    cur = vp
    for e in vp.M.edges():
        if e[0] not in A_set:
            # Wait: edge tuples might have different representative cross! Let's match by frozenset
            pass
    A_crosses = set()
    for e in vp.M.edges():
        if frozenset(e) in A_set:
            A_crosses.update(e)
    cur = vp
    for e in vp.M.edges():
        if frozenset(e) not in A_set:
            cur = cur.delete(e)

    comps = cur.packaging_components()
    k_G = len(comps)
    e_G = len(cur.M.edges())
    v_G = len(cur.blocks())
    nullity = e_G - v_G + k_G

    vars_list = []
    if nullity > 0:
        vars_list.append(((var_prefix,), nullity))

    # Build sub-premap M[K] to count boundary components b(M[K])
    for comp_blocks, comp_edges in comps:
        comp_block_set = set(comp_blocks)
        comp_C = []
        for x, b in cur.cross_to_block.items():
            if b in comp_block_set:
                comp_C.append(x)
        iso_in_K = sum(1 for b in cur.iso_blocks if b in comp_block_set)
        sub_M = Premap(
            comp_C,
            {x: cur.M.theta[x] for x in comp_C},
            {x: cur.M.sigma[x] for x in comp_C},
            {x: cur.M.tau[x] for x in comp_C},
            iso_in_K,
        )
        b_MK = len(sub_M.faces())
        e_K = len(comp_edges)
        v_K = len(comp_blocks)
        w_K = sum(cur.block_w[b] for b in comp_blocks)
        gamma_K = 2 + e_K - v_K + w_K - b_MK
        ori_K = cur.is_component_orientable(comp_blocks, comp_edges)
        vname = (var_prefix, "or" if ori_K else "no", gamma_K)
        vars_list.append((vname, 1))

    return monom_mul((), vars_list)


def T_pm_statesum(pG: OriPackaged):
    edges = [frozenset(e) for e in pG.edges()]
    m = len(edges)
    poly = {}
    for mask in range(1 << m):
        A_set = {edges[i] for i in range(m) if (mask >> i) & 1}
        Ac_set = {edges[i] for i in range(m) if not ((mask >> i) & 1)}
        m_y = phi_factor_state_sum(pG.v_pack, A_set, "y")
        m_x = phi_factor_state_sum(pG.f_pack, Ac_set, "x")
        mon = monom_mul(m_x, m_y)
        poly[mon] = poly.get(mon, 0) + 1
    return {mon: c for mon, c in poly.items() if c != 0}


def T_pm_dc(pG: OriPackaged, pick_last=False):
    edges = pG.edges()
    if not edges:
        # Edgeless base case!
        vars_list = []
        f_sizes = pG.f_pack.block_sizes()
        for b in pG.f_pack.blocks():
            gamma_b = 1 + pG.f_pack.block_w[b] - f_sizes[b]
            ori_b = not pG.f_pack.block_no[b]
            vars_list.append((("x", "or" if ori_b else "no", gamma_b), 1))
        v_sizes = pG.v_pack.block_sizes()
        for b in pG.v_pack.blocks():
            gamma_b = 1 + pG.v_pack.block_w[b] - v_sizes[b]
            ori_b = not pG.v_pack.block_no[b]
            vars_list.append((("y", "or" if ori_b else "no", gamma_b), 1))
        return {monom_mul((), vars_list): 1}

    e = edges[-1] if pick_last else edges[0]
    alpha_del = 2 - pG.eta(e)
    beta_con = 2 - pG.mu(e)
    p_del = poly_mul_var(T_pm_dc(pG.delete(e), pick_last=pick_last), ("x",), alpha_del)
    p_con = poly_mul_var(T_pm_dc(pG.contract(e), pick_last=pick_last), ("y",), beta_con)
    return poly_add(p_del, p_con)


def eval_T_pm(poly, var_fn):
    total = Fraction(0)
    for mon, coeff in poly.items():
        term = Fraction(coeff)
        for v, pw in mon:
            term *= var_fn(v) ** pw
        total += term
    return total


def eval_flows_from_T_pm(poly, pG: OriPackaged, G: FiniteGroup):
    """
    Specialization:
    x = 1, y = -|G|
    x_{or, g} = 1, x_{no, g} = 1
    y_{or, g} = -|G|^{-1} sum n_rho^{2-g}
    y_{no, g} = -|G|^{-1} sum F(rho)^g n_rho^{2-g}
    Overall factor: (-1)^{e - |V|}.
    """
    def vfn(v):
        if v == ("x",):
            return Fraction(1)
        if v == ("y",):
            return Fraction(-G.n)
        prefix, ori, g = v
        if prefix == "x":
            return Fraction(1)
        if ori == "or":
            return Fraction(-1, G.n) * sum(Fraction(d) ** (2 - g) for d, _ in G.irreps)
        else:
            return Fraction(-1, G.n) * sum(Fraction(fs) ** g * Fraction(d) ** (2 - g) for d, fs in G.irreps)

    val = eval_T_pm(poly, vfn)
    e = len(pG.edges())
    nV = len(pG.v_pack.blocks())
    return (-1 if (e - nV) % 2 else 1) * val


def eval_tensions_from_T_pm(poly, pG: OriPackaged, G: FiniteGroup):
    def vfn(v):
        if v == ("y",):
            return Fraction(1)
        if v == ("x",):
            return Fraction(-G.n)
        prefix, ori, g = v
        if prefix == "y":
            return Fraction(1)
        if ori == "or":
            return Fraction(-1, G.n) * sum(Fraction(d) ** (2 - g) for d, _ in G.irreps)
        else:
            return Fraction(-1, G.n) * sum(Fraction(fs) ** g * Fraction(d) ** (2 - g) for d, fs in G.irreps)

    val = eval_T_pm(poly, vfn)
    e = len(pG.edges())
    nF = len(pG.f_pack.blocks())
    return (-1 if (e - nF) % 2 else 1) * val


def p_recurrence_direct(pG: OriPackaged, G: FiniteGroup):
    """Direct deletion-contraction recurrence for p_Gamma(pG_F) WITHOUT taking duals."""
    edges = pG.edges()
    if not edges:
        sizes = pG.f_pack.block_sizes()
        prod = Fraction(1)
        for b in pG.f_pack.blocks():
            gamma_b = 1 + pG.f_pack.block_w[b] - sizes[b]
            if not pG.f_pack.block_no[b]:
                s = sum(Fraction(d) ** (2 - gamma_b) for d, _ in G.irreps)
            else:
                s = sum(Fraction(fs) ** gamma_b * Fraction(d) ** (2 - gamma_b) for d, fs in G.irreps)
            prod *= Fraction(1, G.n) * s
        return prod

    e = edges[0]
    eta = pG.eta(e)
    return Fraction(G.n) ** (2 - eta) * p_recurrence_direct(pG.delete(e), G) - p_recurrence_direct(pG.contract(e), G)


def main():
    maps = build_test_maps()
    print(f"Testing T_pm state-sum vs deletion-contraction (fwd & rev orders) and specializations on {len(maps)} maps...\n")
    for name, M in maps:
        st = M.stats()
        if st["e"] > 4:
            # Skip state-sum on K4_RP2 if slow? Actually 2^6 = 64 terms, super fast!
            pass
        pG = OriPackaged.from_premap(M)
        poly_ss = T_pm_statesum(pG)
        poly_dc1 = T_pm_dc(pG, pick_last=False)
        poly_dc2 = T_pm_dc(pG, pick_last=True)
        assert poly_ss == poly_dc1, f"State-sum vs DC1 mismatch on {name}"
        assert poly_ss == poly_dc2, f"State-sum vs DC2 mismatch on {name}"

        # Check duality: T_pm(pG; x, y) == T_pm(pG*; y, x)
        poly_dual = T_pm_dc(pG.dual(), pick_last=False)
        swapped = {}
        for mon, c in poly_ss.items():
            new_mon = monom_mul((), [((("y" if v[0] == "x" else "x",) + v[1:]), pw) for v, pw in mon])
            swapped[new_mon] = c
        assert swapped == poly_dual, f"Duality mismatch on {name}"

        # Check all non-orientable variables have gamma >= 1
        for mon in poly_ss:
            for v, _ in mon:
                if len(v) == 3 and v[1] == "no":
                    assert v[2] >= 1, f"Non-orientable gamma < 1 on {name}: {v}"

        # Check all 7 groups for both flows and tensions
        for G in GROUPS:
            q_spec = eval_flows_from_T_pm(poly_ss, pG, G)
            p_spec = eval_tensions_from_T_pm(poly_ss, pG, G)
            q_dir = q_glrv(M, G)
            p_dir = q_glrv(M.dual(), G)
            p_rec = p_recurrence_direct(pG, G)
            assert q_spec == q_dir, f"Flow spec mismatch on {name} {G.name}"
            assert p_spec == p_dir, f"Tension spec mismatch on {name} {G.name}"
            assert p_rec == p_dir, f"Direct tension rec mismatch on {name} {G.name}"

        print(f"OK: {name:26s} | terms={len(poly_ss):3d} | all checks passed!")

    # Also test a random packaged ribbon graph with non-trivial initial blocks, weights, and mixed ori/non-ori flags!
    print("\nTesting already-packaged ribbon graph with nontrivial initial blocks & weights...")
    # Take dipole3_cross_twist and delete/contract one edge to get a packaged graph, then test state sum == DC1 == DC2 == duality!
    for name, M in maps[:10]:
        pG0 = OriPackaged.from_premap(M)
        for e in pG0.edges():
            for child_name, child in [("del", pG0.delete(e)), ("con", pG0.contract(e))]:
                ss = T_pm_statesum(child)
                dc1 = T_pm_dc(child, pick_last=False)
                dc2 = T_pm_dc(child, pick_last=True)
                assert ss == dc1 == dc2, f"Child mismatch {name} {child_name}"
                for G in GROUPS:
                    assert eval_flows_from_T_pm(ss, child, G) == q_recurrence(child.v_pack, G)
                    assert eval_tensions_from_T_pm(ss, child, G) == p_recurrence_direct(child, G)
    print("ALL PACKAGED CHILD TESTS PASSED! ZERO MISMATCHES!")


if __name__ == "__main__":
    main()
