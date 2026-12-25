#!/usr/bin/env python3
"""
Independent stdlib-only verification of the affirmative resolution of
Question 3 from V. Bardakov (Section 8.3, Question 3 of
R. Fenn, D. P. Ilyutko, L. H. Kauffman, and V. O. Manturov,
"Unsolved problems in virtual knot theory and combinatorial knot theory",
arXiv:1409.2823).

Verifies:
  1. Free group F_5 and Aut(F_5) under Bardakov's left-to-right composition.
  2. All defining relations of VB_4 under Bardakov's representation rho_A : VB_4 -> Aut(F_5)
     and that the forbidden welded relation fails under rho_A.
  3. All defining relations of WB_5 under the Artin-welded representation iota : WB_5 -> Aut(F_5)
     and the factorization rho_A = iota o rho_WB on all generators of VB_4.
  4. Equality rho_A(beta_v) = rho_A(beta_v') in Aut(F_5), plus the pure-welded
     factorization in WB_5 proving rho_WB(beta_v) = rho_WB(beta_v') in WB_5.
  5. Exact Laurent polynomial normalized Kauffman bracket (Jones polynomial)
     and its mod-13 specialization at A = 2, proving V(hat(beta_v)) != V(hat(beta_v'))
     so the virtual link closures are non-equivalent as virtual links.
"""

from collections import defaultdict
import sys


# ============================================================================
# 1. Free group F_5 and Aut(F_5)
# ============================================================================
# Generators of F_5 are represented by nonzero integers:
#   +1, +2, +3, +4, +5  for x_1, x_2, x_3, x_4, x_5
#   -1, -2, -3, -4, -5  for x_1^{-1}, ..., x_5^{-1}

def reduce_word(w):
    out = []
    for c in w:
        if out and out[-1] == -c:
            out.pop()
        else:
            out.append(c)
    return tuple(out)


def inv_word(w):
    return tuple(-c for c in reversed(w))


def apply_aut(aut, w):
    res = []
    for c in w:
        img = aut[c] if c > 0 else inv_word(aut[-c])
        for d in img:
            if res and res[-1] == -d:
                res.pop()
            else:
                res.append(d)
    return tuple(res)


def comp_aut(f, g):
    """Left-to-right (right-action) composition: (f * g)(x) = g(f(x))."""
    return {i: apply_aut(g, f[i]) for i in range(1, 6)}


ID_AUT = {i: (i,) for i in range(1, 6)}


def make_aut(overrides):
    d = dict(ID_AUT)
    for k, v in overrides.items():
        d[k] = reduce_word(v)
    return d


# ============================================================================
# 2. Bardakov's representation rho_A : VB_4 -> Aut(F_5) and iota : WB_5 -> Aut(F_5)
# ============================================================================
# Generators x_1, x_2, x_3, x_4 (strands 1..4) and x_5 = y (the extra generator).
# From arXiv:1409.2823 Section 8.3:
#   rho_A(sigma_i) : x_i -> x_i x_{i+1} x_i^{-1},  x_{i+1} -> x_i
#   rho_A(rho_i)   : x_i -> x_5 x_{i+1} x_5^{-1},  x_{i+1} -> x_5^{-1} x_i x_5

def sigma_aut(i):
    return make_aut({i: (i, i + 1, -i), i + 1: (i,)})


def sigma_inv_aut(i):
    return make_aut({i: (i + 1,), i + 1: (-(i + 1), i, i + 1)})


def rho_vb_aut(i):
    return make_aut({i: (5, i + 1, -5), i + 1: (-5, i, 5)})


def rho_wb_aut(i):
    return make_aut({i: (i + 1,), i + 1: (i,)})


VB4_GEN = {
    "s1": sigma_aut(1), "s2": sigma_aut(2), "s3": sigma_aut(3),
    "S1": sigma_inv_aut(1), "S2": sigma_inv_aut(2), "S3": sigma_inv_aut(3),
    "r1": rho_vb_aut(1), "r2": rho_vb_aut(2), "r3": rho_vb_aut(3),
}

WB5_GEN = {
    "s1": sigma_aut(1), "s2": sigma_aut(2), "s3": sigma_aut(3), "s4": sigma_aut(4),
    "S1": sigma_inv_aut(1), "S2": sigma_inv_aut(2), "S3": sigma_inv_aut(3), "S4": sigma_inv_aut(4),
    "r1": rho_wb_aut(1), "r2": rho_wb_aut(2), "r3": rho_wb_aut(3), "r4": rho_wb_aut(4),
}


def eval_word(gen_map, word):
    acc = ID_AUT
    for g in word:
        acc = comp_aut(acc, gen_map[g])
    return acc


def to_wb5(vb_word):
    """Homomorphism rho_WB : VB_4 -> WB_5 lifting rho_A via iota : WB_5 -> Aut(F_5)."""
    # Pure welded generator c_{i,5}: x_i -> x_5 x_i x_5^{-1}, all others fixed.
    # c_{4,5} = s4 r4, c_{3,5} = r3 s4 r4 r3, c_{2,5} = r2 r3 s4 r4 r3 r2, c_{1,5} = r1 r2 r3 s4 r4 r3 r2 r1.
    # For r_i in VB_4: rho_WB(r_i) = r_i * c_{i,5}^{-1} * c_{i+1,5}.
    c45 = ["s4", "r4"]
    C45 = ["r4", "S4"]
    c35 = ["r3"] + c45 + ["r3"]
    C35 = ["r3"] + C45 + ["r3"]
    c25 = ["r2"] + c35 + ["r2"]
    C25 = ["r2"] + C35 + ["r2"]
    c15 = ["r1"] + c25 + ["r1"]
    C15 = ["r1"] + C25 + ["r1"]
    img = {
        "s1": ["s1"], "s2": ["s2"], "s3": ["s3"],
        "S1": ["S1"], "S2": ["S2"], "S3": ["S3"],
        "r1": ["r1"] + C15 + c25,
        "r2": ["r2"] + C25 + c35,
        "r3": ["r3"] + C35 + c45,
    }
    out = []
    for g in vb_word:
        out.extend(img[g])
    return out


def verify_group_relations():
    # 1. All VB_4 defining relations under rho_A
    vb_rels = [
        (["s1", "S1"], []), (["S1", "s1"], []),
        (["s2", "S2"], []), (["S2", "s2"], []),
        (["s3", "S3"], []), (["S3", "s3"], []),
        (["r1", "r1"], []), (["r2", "r2"], []), (["r3", "r3"], []),
        (["s1", "s2", "s1"], ["s2", "s1", "s2"]),
        (["s2", "s3", "s2"], ["s3", "s2", "s3"]),
        (["s1", "s3"], ["s3", "s1"]),
        (["r1", "r2", "r1"], ["r2", "r1", "r2"]),
        (["r2", "r3", "r2"], ["r3", "r2", "r3"]),
        (["r1", "r3"], ["r3", "r1"]),
        (["s1", "r3"], ["r3", "s1"]),
        (["s3", "r1"], ["r1", "s3"]),
        (["s1", "r2", "r1"], ["r2", "r1", "s2"]),
        (["s2", "r3", "r2"], ["r3", "r2", "s3"]),
        (["s2", "r1", "r2"], ["r1", "r2", "s1"]),
        (["s3", "r2", "r3"], ["r2", "r3", "s2"]),
    ]
    for lhs, rhs in vb_rels:
        assert eval_word(VB4_GEN, lhs) == eval_word(VB4_GEN, rhs), f"VB4 rel failed: {lhs} != {rhs}"

    # Verify the welded (forbidden) relation does NOT hold under rho_A in VB_4
    assert eval_word(VB4_GEN, ["r1", "s2", "s1"]) != eval_word(VB4_GEN, ["s2", "s1", "r2"])

    # 2. All WB_5 defining relations under iota
    wb_rels = [
        (["s1", "S1"], []), (["s2", "S2"], []), (["s3", "S3"], []), (["s4", "S4"], []),
        (["r1", "r1"], []), (["r2", "r2"], []), (["r3", "r3"], []), (["r4", "r4"], []),
        (["s1", "s2", "s1"], ["s2", "s1", "s2"]),
        (["s2", "s3", "s2"], ["s3", "s2", "s3"]),
        (["s3", "s4", "s3"], ["s4", "s3", "s4"]),
        (["s1", "s3"], ["s3", "s1"]), (["s1", "s4"], ["s4", "s1"]), (["s2", "s4"], ["s4", "s2"]),
        (["r1", "r2", "r1"], ["r2", "r1", "r2"]),
        (["r2", "r3", "r2"], ["r3", "r2", "r3"]),
        (["r3", "r4", "r3"], ["r4", "r3", "r4"]),
        (["r1", "r3"], ["r3", "r1"]), (["r1", "r4"], ["r4", "r1"]), (["r2", "r4"], ["r4", "r2"]),
        (["s1", "r3"], ["r3", "s1"]), (["s1", "r4"], ["r4", "s1"]),
        (["s2", "r4"], ["r4", "s2"]), (["s3", "r1"], ["r1", "s3"]),
        (["s4", "r1"], ["r1", "s4"]), (["s4", "r2"], ["r2", "s4"]),
        (["s1", "r2", "r1"], ["r2", "r1", "s2"]),
        (["s2", "r3", "r2"], ["r3", "r2", "s3"]),
        (["s3", "r4", "r3"], ["r4", "r3", "s4"]),
        # Welded relations (OC)
        (["r1", "s2", "s1"], ["s2", "s1", "r2"]),
        (["r2", "s3", "s2"], ["s3", "s2", "r3"]),
        (["r3", "s4", "s3"], ["s4", "s3", "r4"]),
    ]
    for lhs, rhs in wb_rels:
        assert eval_word(WB5_GEN, lhs) == eval_word(WB5_GEN, rhs), f"WB5 rel failed: {lhs} != {rhs}"

    # 3. Verify iota o rho_WB = rho_A on all VB_4 generators
    for g in VB4_GEN:
        assert eval_word(WB5_GEN, to_wb5([g])) == VB4_GEN[g], f"Lift failed on {g}"


# ============================================================================
# 3. Witness braids beta_v, beta_v' in VB_4
# ============================================================================

V1 = ["S2", "S1", "r2", "s1", "s2", "r1"]
V2 = ["r3"] + V1 + ["r3"]
GAMMA = ["r3", "r2", "r1"]

BETA_V = V1 + V2 + GAMMA
BETA_V_PRIME = V2 + V1 + GAMMA


def verify_aut_and_wb5():
    aut_v1 = eval_word(VB4_GEN, V1)
    aut_v2 = eval_word(VB4_GEN, V2)
    aut_bv = eval_word(VB4_GEN, BETA_V)
    aut_bvp = eval_word(VB4_GEN, BETA_V_PRIME)

    # V1 and V2 commute under rho_A
    assert comp_aut(aut_v1, aut_v2) == comp_aut(aut_v2, aut_v1)
    # Therefore rho_A(beta_v) == rho_A(beta_v')
    assert aut_bv == aut_bvp
    # Also check via WB_5 lift
    assert eval_word(WB5_GEN, to_wb5(BETA_V)) == aut_bv
    assert eval_word(WB5_GEN, to_wb5(BETA_V_PRIME)) == aut_bvp

    # Verify exact action of V1 (acts only on x_3) and V2 (acts only on x_4)
    for k in (1, 2, 4, 5):
        assert aut_v1[k] == (k,), f"V1 should fix x_{k}"
    for k in (1, 2, 3, 5):
        assert aut_v2[k] == (k,), f"V2 should fix x_{k}"

    # Verify the pure-welded WB_5 factorization:
    # c_{i,j} (i != j) sends x_i -> x_j x_i x_j^{-1} and fixes all other x_k.
    def c_aut(i, j):
        return make_aut({i: (j, i, -j)})

    def C_aut(i, j):
        return make_aut({i: (-j, i, j)})

    # W3 = c_{3,2}^{-1} c_{3,1}^{-1} c_{3,5} c_{3,2} c_{3,5}^{-2} c_{3,1} c_{3,5}
    w3_factors = [C_aut(3, 2), C_aut(3, 1), c_aut(3, 5), c_aut(3, 2),
                  C_aut(3, 5), C_aut(3, 5), c_aut(3, 1), c_aut(3, 5)]
    w3 = ID_AUT
    for f in w3_factors:
        w3 = comp_aut(w3, f)
    assert w3 == aut_v1

    # W4 = c_{4,2}^{-1} c_{4,1}^{-1} c_{4,5} c_{4,2} c_{4,5}^{-2} c_{4,1} c_{4,5}
    # and V2 = c_{4,5}^{-1} W4 c_{4,5}
    w4_factors = [C_aut(4, 5), C_aut(4, 2), C_aut(4, 1), c_aut(4, 5), c_aut(4, 2),
                  C_aut(4, 5), C_aut(4, 5), c_aut(4, 1), c_aut(4, 5), c_aut(4, 5)]
    w4 = ID_AUT
    for f in w4_factors:
        w4 = comp_aut(w4, f)
    assert w4 == aut_v2

    # Every factor in w3_factors commutes with every factor in w4_factors
    for f in w3_factors:
        for g in w4_factors:
            assert comp_aut(f, g) == comp_aut(g, f)

    return aut_bv


# ============================================================================
# 4. Exact Laurent Polynomial Kauffman Bracket / Jones Polynomial & Mod-13
# ============================================================================

def poly_add(p, q):
    out = defaultdict(int, p)
    for e, c in q.items():
        out[e] += c
    return {e: c for e, c in out.items() if c != 0}


def poly_mul(p, q):
    out = defaultdict(int)
    for e1, c1 in p.items():
        for e2, c2 in q.items():
            out[e1 + e2] += c1 * c2
    return {e: c for e, c in out.items() if c != 0}


def poly_pow(p, k):
    res = {0: 1}
    for _ in range(k):
        res = poly_mul(res, p)
    return res


GEN_INFO = {
    "s1": (True, True, 0), "s2": (True, True, 1), "s3": (True, True, 2),
    "S1": (True, False, 0), "S2": (True, False, 1), "S3": (True, False, 2),
    "r1": (False, False, 0), "r2": (False, False, 1), "r3": (False, False, 2),
}


def braid_closure_diagram(word, n_strands=4):
    """Build (crossings, ext, writhe, components) of the closure of a virtual braid."""
    L = len(word)
    crossings = []
    cidx = {}
    writhe = 0
    for t, g in enumerate(word):
        is_cl, sg, i = GEN_INFO[g]
        if is_cl:
            cidx[t] = len(crossings)
            crossings.append((sg, 4 * cidx[t], 4 * cidx[t] + 1, 4 * cidx[t] + 2, 4 * cidx[t] + 3))
            writhe += 1 if sg else -1

    def trace(t, p):
        for _ in range(n_strands * L + 4):
            is_cl, _, i = GEN_INFO[word[t]]
            if is_cl and (p == i or p == i + 1):
                return 4 * cidx[t] + (0 if p == i else 1)
            if not is_cl:
                if p == i:
                    p = i + 1
                elif p == i + 1:
                    p = i
            t = (t + 1) % L
        return None

    ext = {}
    for t, g in enumerate(word):
        is_cl, _, i = GEN_INFO[g]
        if is_cl:
            cid = cidx[t]
            outL, outR = 4 * cid + 2, 4 * cid + 3
            inL = trace((t + 1) % L, i)
            inR = trace((t + 1) % L, i + 1)
            ext[outL] = inL
            ext[inL] = outL
            ext[outR] = inR
            ext[inR] = outR

    # Count link components by tracing through classical crossings (tl->br, tr->bl)
    # and virtual crossings (swap).
    visited = set()
    components = 0
    for s in range(n_strands):
        if (0, s) in visited:
            continue
        components += 1
        t, p = 0, s
        while (t, p) not in visited:
            visited.add((t, p))
            _, _, i = GEN_INFO[word[t]]
            if p == i:
                p = i + 1
            elif p == i + 1:
                p = i
            t = (t + 1) % L

    return crossings, ext, writhe, components


def normalized_kauffman_bracket(word, n_strands=4):
    """Compute exact normalized Kauffman bracket (-A^3)^{-w} <D> / d in Z[A, A^{-1}]."""
    crossings, ext, writhe, components = braid_closure_diagram(word, n_strands)
    m = len(crossings)
    assert len(ext) == 4 * m, "Free loops not expected in these test braids"
    # Verify ext is a fixed-point-free involution on 0..4m-1
    for x in range(4 * m):
        assert ext[x] != x and ext[ext[x]] == x

    d_poly = {2: -1, -2: -1}
    total = {}

    for mask in range(1 << m):
        a_exp = 0
        adj = {x: [ext[x]] for x in range(4 * m)}
        for k, (sg, tl, tr, bl, br) in enumerate(crossings):
            choice = bool((mask >> k) & 1)  # True = A-smoothing, False = B-smoothing
            a_exp += 1 if choice else -1
            if sg == choice:
                edges = [(tl, bl), (tr, br)]
            else:
                edges = [(tl, tr), (bl, br)]
            for u, v in edges:
                adj[u].append(v)
                adj[v].append(u)

        # Count connected components (cycles) in the 2-regular graph
        seen = set()
        loops = 0
        for v in range(4 * m):
            if v in seen:
                continue
            loops += 1
            cur = v
            prev = -1
            while cur not in seen:
                seen.add(cur)
                nxt = adj[cur][0] if adj[cur][0] != prev else adj[cur][1]
                prev, cur = cur, nxt

        term = poly_mul({a_exp: 1}, poly_pow(d_poly, loops - 1))
        total = poly_add(total, term)

    # Multiply by (-A^3)^{-writhe} = (-1)^writhe * A^{-3*writhe}
    norm = {-3 * writhe: (-1) ** (abs(writhe) % 2)}
    return poly_mul(norm, total), writhe, components


def eval_mod13_at_A2(poly):
    """Evaluate Laurent polynomial in Z[A, A^{-1}] at A = 2 in Z/13Z (where 2^{-1} = 7)."""
    inv2 = 7
    acc = 0
    for e, c in poly.items():
        if e >= 0:
            pw = pow(2, e, 13)
        else:
            pw = pow(inv2, -e, 13)
        acc = (acc + c * pw) % 13
    return acc


def format_laurent(poly):
    if not poly:
        return "0"
    parts = []
    for e in sorted(poly.keys()):
        c = poly[e]
        if e == 0:
            parts.append(f"{c:+d}")
        elif e == 1:
            parts.append(f"{c:+d}*A")
        else:
            parts.append(f"{c:+d}*A^{e}")
    s = " ".join(parts)
    return s[1:] if s.startswith("+") else s


def verify_invariants():
    # Sanity checks on standard knots
    v_trefoil, w_tr, comp_tr = normalized_kauffman_bracket(["s1", "s1", "s1"], n_strands=2)
    assert comp_tr == 1 and w_tr == 3
    assert v_trefoil == {-16: -1, -12: 1, -4: 1}, f"Unexpected trefoil Jones: {v_trefoil}"

    v_vtref, w_vt, comp_vt = normalized_kauffman_bracket(["s1", "s1", "r1"], n_strands=2)
    assert comp_vt == 1 and w_vt == 2
    assert v_vtref == {-10: -1, -6: 1, -4: 1}, f"Unexpected virtual trefoil Jones: {v_vtref}"

    # Main witness braids beta_v and beta_v'
    v_bv, w_bv, comp_bv = normalized_kauffman_bracket(BETA_V, n_strands=4)
    v_bvp, w_bvp, comp_bvp = normalized_kauffman_bracket(BETA_V_PRIME, n_strands=4)

    assert comp_bv == 1 and w_bv == 0
    assert comp_bvp == 1 and w_bvp == 0
    assert v_bv == {0: 1}, f"Expected V(beta_v) = 1, got {v_bv}"
    assert v_bvp == {-6: -1, -4: -1, -2: 1, 0: 3, 2: 1, 4: -1, 6: -1}, f"Unexpected V(beta_v'): {v_bvp}"

    m13_bv = eval_mod13_at_A2(v_bv)
    m13_bvp = eval_mod13_at_A2(v_bvp)
    assert m13_bv == 1, f"Expected mod 13 value 1, got {m13_bv}"
    assert m13_bvp == 7, f"Expected mod 13 value 7, got {m13_bvp}"
    assert m13_bv != m13_bvp

    return v_bv, v_bvp, m13_bv, m13_bvp


def main():
    verify_group_relations()
    print("[PASS] All VB_4 relations under rho_A, forbidden relation fails, all WB_5 relations under iota, and rho_A = iota o rho_WB.")

    aut_bv = verify_aut_and_wb5()
    print("[PASS] rho_A(beta_v) = rho_A(beta_v') in Aut(F_5) and pure-welded WB_5 commutation verified.")
    print(f"       Image word lengths under rho_A(beta_v) on x_1..x_5: {[len(aut_bv[i]) for i in range(1, 6)]}")

    v_bv, v_bvp, m13_bv, m13_bvp = verify_invariants()
    print("[PASS] Exact normalized Kauffman bracket (Jones polynomial) verified:")
    print(f"       V(hat(beta_v))  = {format_laurent(v_bv)}  (mod 13 at A=2: {m13_bv})")
    print(f"       V(hat(beta_v')) = {format_laurent(v_bvp)}  (mod 13 at A=2: {m13_bvp})")
    print("[PASS] All checks succeeded! Bardakov Question 3 is resolved affirmatively.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
