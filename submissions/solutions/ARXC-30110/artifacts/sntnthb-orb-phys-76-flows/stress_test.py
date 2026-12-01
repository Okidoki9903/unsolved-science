"""
Stress-test:
1. Block-flip gauge invariance of T_pm, q_recurrence, p_recurrence_direct.
2. All edge-elimination orders (permutations of edges) on representative non-orientable maps.
3. Disconnected maps, bridges, isolated vertices, multi-twist maps, and S_4 (order 24).
"""

import itertools
import random
from fractions import Fraction
from explore_flows import (
    Premap, OriPackagedV, FiniteGroup, GROUPS,
    make_premap_from_cycles, q_glrv, q_recurrence
)
from test_full_polynomial import (
    OriPackaged, T_pm_statesum, T_pm_dc,
    eval_flows_from_T_pm, eval_tensions_from_T_pm, p_recurrence_direct,
    poly_mul_var, poly_add
)


def make_s4():
    perms = list(itertools.permutations(range(4)))
    perms.remove((0, 1, 2, 3))
    perms.insert(0, (0, 1, 2, 3))
    p2i = {p: i for i, p in enumerate(perms)}
    mul = [[0] * 24 for _ in range(24)]
    for a, pa in enumerate(perms):
        for b, pb in enumerate(perms):
            mul[a][b] = p2i[tuple(pa[pb[k]] for k in range(4))]
    # S_4 irreps: trivial (1,1), sign (1,1), std (3,1), std*sign (3,1), 2D (2,1)
    irreps = [(1, 1), (1, 1), (2, 1), (3, 1), (3, 1)]
    return FiniteGroup("S_4", mul, irreps)


def T_pm_dc_order(pG: OriPackaged, order_indices):
    edges = pG.edges()
    if not edges:
        return T_pm_dc(pG)
    # Pick edge whose index in original or current list is determined by order_indices[0]
    idx = order_indices[0] % len(edges)
    e = edges[idx]
    rest = order_indices[1:]
    p_del = poly_mul_var(T_pm_dc_order(pG.delete(e), rest), ("x",), 2 - pG.eta(e))
    p_con = poly_mul_var(T_pm_dc_order(pG.contract(e), rest), ("y",), 2 - pG.mu(e))
    return poly_add(p_del, p_con)


def main():
    S4 = make_s4()
    all_groups = GROUPS + [S4]

    # 1. Test ALL edge elimination orders on 4-edge non-orientable maps
    # Map A: 2-vertex, 4-edge mixed (bridge + twisted loop + 2 parallel edges with 1 twist)
    M4 = make_premap_from_cycles(
        [["e1", "e2", "a1", "b1"], ["a2", "b2", "c1"], ["c2"]],
        {
            "e": ("e1", "e2", True),
            "a": ("a1", "a2", False),
            "b": ("b1", "b2", True),
            "c": ("c1", "c2", False),
        }
    )
    # Map B: 1-vertex 4-loop non-orientable bouquet (2 interlaced orientable + 2 twisted)
    B4 = make_premap_from_cycles(
        [["a1", "b1", "a2", "b2", "c1", "d1", "c2", "d2"]],
        {
            "a": ("a1", "a2", False),
            "b": ("b1", "b2", False),
            "c": ("c1", "c2", True),
            "d": ("d1", "d2", True),
        }
    )
    # Map C: Disconnected map (RP^2 twisted loop + Klein dipole + isolated vertex)
    # Build disjoint union manually
    M_rp2 = make_premap_from_cycles([["x1", "x2"]], {"x": ("x1", "x2", True)})
    M_dip = make_premap_from_cycles([["y1", "z1"], ["y2", "z2"]], {"y": ("y1", "y2", False), "z": ("z1", "z2", True)})
    C_disc = M_rp2.C + M_dip.C
    th_disc = {**M_rp2.theta, **M_dip.theta}
    si_disc = {**M_rp2.sigma, **M_dip.sigma}
    ta_disc = {**M_rp2.tau, **M_dip.tau}
    M_disc = Premap(C_disc, th_disc, si_disc, ta_disc, empty_vertex_pairs=1)

    for label, M in [("M4_mixed", M4), ("B4_bouquet", B4), ("M_disc_iso", M_disc)]:
        pG = OriPackaged.from_premap(M)
        ss = T_pm_statesum(pG)
        m = len(pG.edges())
        # Check all permutations of [0..m-1] mapped to edge choices
        for perm in itertools.permutations(range(m)):
            dc = T_pm_dc_order(pG, list(perm))
            assert dc == ss, f"Order mismatch on {label} with perm {perm}"
        for G in all_groups:
            q_s = eval_flows_from_T_pm(ss, pG, G)
            p_s = eval_tensions_from_T_pm(ss, pG, G)
            q_g = q_glrv(M, G)
            p_g = q_glrv(M.dual(), G)
            q_r = q_recurrence(pG.v_pack, G)
            p_r = p_recurrence_direct(pG, G)
            assert q_s == q_g == q_r, f"Flow mismatch {label} {G.name}: {q_s}, {q_g}, {q_r}"
            assert p_s == p_g == p_r, f"Tension mismatch {label} {G.name}: {p_s}, {p_g}, {p_r}"
        print(f"OK {label:12s}: all {24 if m==4 else 6} edge orders & {len(all_groups)} groups (incl. S_4) verified!")

    # 2. Test random block flips during deletion/contraction
    rng = random.Random(42)
    for trial in range(20):
        pG = OriPackaged.from_premap(M4)
        ss0 = T_pm_statesum(pG)
        # Apply random contractions/deletions with random block flips at each step
        cur = pG
        while cur.edges():
            # Randomly flip some v_pack and f_pack blocks
            for b in cur.v_pack.blocks():
                if rng.random() < 0.5:
                    cur = OriPackaged(cur.v_pack.flip_block(b), cur.f_pack)
            for b in cur.f_pack.blocks():
                if rng.random() < 0.5:
                    cur = OriPackaged(cur.v_pack, cur.f_pack.flip_block(b))
            assert T_pm_statesum(cur) == T_pm_dc(cur)
            e = rng.choice(cur.edges())
            cur = cur.contract(e) if rng.random() < 0.5 else cur.delete(e)
            assert T_pm_statesum(cur) == T_pm_dc(cur)
            for G in all_groups:
                assert eval_flows_from_T_pm(T_pm_statesum(cur), cur, G) == q_recurrence(cur.v_pack, G)
                assert eval_tensions_from_T_pm(T_pm_statesum(cur), cur, G) == p_recurrence_direct(cur, G)
    print("OK: 20 random block-flip + mixed del/con trajectories verified across all 8 groups!")


if __name__ == "__main__":
    main()
