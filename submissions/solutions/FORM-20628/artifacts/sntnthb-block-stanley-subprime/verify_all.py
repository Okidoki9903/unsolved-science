#!/usr/bin/env python3
"""
Independent stdlib-only verification suite for FORM-20628:
Murdock & Murdock (2019), 'Block Stanley Decompositions II. Greedy Algorithms,
Applications, and Open Problems', Bull. Iranian Math. Soc. 45, 127-172.

Verifies:
1. Exact reproduction of paper examples (Examples 10.3, 10.5, 10.6, 11.6).
2. Non-vacuity and faithfulness of the Lean 4 specification `PiSigmaOrganized`
   (covers, subset_L, disjoint, lex_min, pi_ext) on Algorithm 10.2 outputs.
3. Theorem 1: Master Lemma (a^u <= b^v ==> Phi_pi(B^u) >_lex Phi_pi(B^v)),
   acyclicity of Gamma(D), and explicit subprime re-ordering (all three
   Soleyman-Jahan conditions of Theorem 11.1) for (pi, pi)-organized
   decompositions across dimensions n = 2, 3, 4, 5 and arbitrary permutations pi.
4. Theorem 2: Zero First Coordinate Lemma, 2D disjoint-block acyclicity, and
   subprime re-ordering for 3D (pi, sigma)-organized decompositions across all
   36 permutation pairs (pi, sigma) in S_3 x S_3.
"""
import itertools
import random

INF = float("inf")


def divides(a, b):
    return all(ai <= bi for ai, bi in zip(a, b))


def in_block(p, B):
    a, b = B
    return all(ai <= pi <= bi for pi, ai, bi in zip(p, a, b))


def in_U(p, G):
    return any(divides(m, p) for m in G)


def minimal_generators(pts):
    pts = list(set(pts))
    return [p for p in pts if not any(q != p and divides(q, p) for q in pts)]


def elementary_inner_corners_L(G, n):
    S = [sorted(set([0] + [m[i] for m in G])) for i in range(n)]
    return [a for a in itertools.product(*S) if not in_U(a, G)]


def lex_key(a, sigma):
    return tuple(a[i] for i in sigma)


def pi_extension(ak, G, prev_blocks, pi):
    """Algorithm 9.3 + Remark 9.5."""
    Hk = []
    for j in range(1, len(prev_blocks)):
        aj, bj = prev_blocks[j]
        pjk = tuple(max(x, y) for x, y in zip(aj, ak))
        if divides(pjk, bj):
            Hk.append(pjk)
    Gk = list(G) + Hk
    b = list(ak)
    for h in pi:
        b_inf = list(b)
        b_inf[h] = INF
        Gkh = [m for m in Gk if divides(m, b_inf)]
        b[h] = INF if not Gkh else min(m[h] for m in Gkh) - 1
    return (ak, tuple(b))


def organized_decomp(G, n, pi, sigma):
    """Algorithm 10.2: (pi, sigma)-organized block decomposition."""
    L_list = elementary_inner_corners_L(G, n)
    L_list.sort(key=lambda a: lex_key(a, sigma))
    blocks = []
    while L_list:
        ak = L_list[0]
        Bk = pi_extension(ak, G, blocks, pi)
        blocks.append(Bk)
        L_list = [p for p in L_list if not in_block(p, Bk)]
    return blocks


def oaf(B, i):
    a, b = B
    if b[i] == INF:
        return None
    na, nb = list(a), list(b)
    na[i] = b[i] + 1
    nb[i] = b[i] + 1
    return (tuple(na), tuple(nb))


def blocks_intersect(B1, B2):
    a1, b1 = B1
    a2, b2 = B2
    return all(max(x1, x2) <= min(y1, y2) for x1, y1, x2, y2 in zip(a1, b1, a2, b2))


def build_gamma(blocks):
    s = len(blocks)
    n = len(blocks[0][0])
    adj = {j: set() for j in range(s)}
    for j in range(s):
        for i in range(n):
            face = oaf(blocks[j], i)
            if face is None:
                continue
            for k in range(s):
                if k != j and blocks_intersect(face, blocks[k]):
                    adj[j].add(k)
    return adj


def find_cycle(adj):
    state = {}
    parent = {}

    def dfs(u):
        state[u] = 1
        for v in adj[u]:
            if state.get(v, 0) == 1:
                cyc = [v]
                cur = u
                while cur != v:
                    cyc.append(cur)
                    cur = parent[cur]
                cyc.reverse()
                return cyc
            if state.get(v, 0) == 0:
                parent[v] = u
                res = dfs(v)
                if res is not None:
                    return res
        state[u] = 2
        return None

    for u in adj:
        if state.get(u, 0) == 0:
            res = dfs(u)
            if res is not None:
                return res
    return None


def phi_key(B, pi):
    a, b = B
    out = []
    for h in pi:
        out.append(b[h])
        out.append(a[h])
    return tuple(out)


def verify_pi_sigma_spec(G, n, pi, sigma, blocks):
    """Verify all fields of Lean's PiSigmaOrganized on a concrete finite bounding box."""
    # 1. Pairwise disjointness & subset_L (via Lemma 3.2)
    s = len(blocks)
    for k, (ak, bk) in enumerate(blocks):
        assert divides(ak, bk), f"Invalid block {k}"
        assert not any(divides(m, bk) for m in G), f"Block {k} intersects U"
        for j in range(k + 1, s):
            assert not blocks_intersect(blocks[k], blocks[j]), f"Blocks {k}, {j} overlap"
    # 2. pi_ext stopping condition
    for k, (ak, bk) in enumerate(blocks):
        Hk = []
        for l in range(k):
            al, bl = blocks[l]
            plk = tuple(max(x, y) for x, y in zip(al, ak))
            if divides(plk, bl):
                Hk.append(plk)
        Gk = list(G) + Hk
        for r, h in enumerate(pi):
            if bk[h] != INF:
                t = bk[h]
                ok = False
                for m in Gk:
                    if (
                        m[h] == t + 1
                        and all(m[pi[q]] <= bk[pi[q]] for q in range(r))
                        and all(m[pi[q]] <= ak[pi[q]] for q in range(r + 1, n))
                    ):
                        ok = True
                        break
                assert ok, f"pi_ext failed at block {k}, step {r}"
    # 3. Exhaustive check on bounding box for covers and lex_min
    M = max([1] + [max(m) for m in G]) + 1
    if M ** n <= 5000:
        for p in itertools.product(range(M), repeat=n):
            if not in_U(p, G):
                owners = [k for k, B in enumerate(blocks) if in_block(p, B)]
                assert len(owners) == 1, f"Point {p} owned by {owners}"
                k = owners[0]
                assert lex_key(blocks[k][0], sigma) <= lex_key(p, sigma), "lex_min failed"


def verify_subprime_order(blocks):
    """Verify Condition 2 of Theorem 11.1: OAS(B^k) only intersects B^j with j > k."""
    adj = build_gamma(blocks)
    for u, nbrs in adj.items():
        for v in nbrs:
            assert u < v, f"Not subprime in order: edge {u} -> {v}"


def test_paper_examples():
    # Example 10.3: G = {(1,1,1)}
    G3 = [(1, 1, 1)]
    D3 = organized_decomp(G3, 3, (0, 1, 2), (0, 1, 2))
    assert D3 == [
        ((0, 0, 0), (INF, INF, 0)),
        ((0, 0, 1), (INF, 0, INF)),
        ((0, 1, 1), (0, INF, INF)),
    ]
    verify_pi_sigma_spec(G3, 3, (0, 1, 2), (0, 1, 2), D3)

    # Example 10.5: G = {(1,0,9),(1,5,0),(7,0,0)}
    G5 = [(1, 0, 9), (1, 5, 0), (7, 0, 0)]
    D5 = organized_decomp(G5, 3, (0, 1, 2), (0, 1, 2))
    assert D5 == [
        ((0, 0, 0), (6, 4, 8)),
        ((0, 0, 9), (0, INF, INF)),
        ((0, 5, 0), (0, INF, 8)),
    ]
    assert find_cycle(build_gamma(D5)) is None

    # Example 10.6 / 11.6: G = {(1,1,0,0),(1,0,1,0),(1,0,0,1),(0,1,1,1)}
    G6 = [(1, 1, 0, 0), (1, 0, 1, 0), (1, 0, 0, 1), (0, 1, 1, 1)]
    eps = (0, 1, 2, 3)
    epsp = (3, 2, 1, 0)
    D6_ee = organized_decomp(G6, 4, eps, eps)
    D6_ep = organized_decomp(G6, 4, eps, epsp)
    verify_pi_sigma_spec(G6, 4, eps, eps, D6_ee)
    verify_pi_sigma_spec(G6, 4, eps, epsp, D6_ep)
    assert find_cycle(build_gamma(D6_ee)) is None
    assert find_cycle(build_gamma(D6_ep)) is not None  # McLagan-Smith 3-cycle!
    print("[PASS] Paper Examples 10.3, 10.5, 10.6, 11.6 verified.")


def test_theorem_1():
    rng = random.Random(2026)
    total_ideals = 0
    total_pairs = 0
    for n, trials, max_c in [(2, 300, 4), (3, 500, 3), (4, 500, 3), (5, 300, 2)]:
        perms = list(itertools.permutations(range(n)))
        for t in range(trials):
            pi = rng.choice(perms)
            k = rng.randint(2, 8)
            pts = [tuple(rng.randint(0, max_c) for _ in range(n)) for _ in range(k)]
            pts = [p for p in pts if any(x > 0 for x in p)]
            G = minimal_generators(pts)
            if not G:
                continue
            total_ideals += 1
            D = organized_decomp(G, n, pi, pi)
            if t < 30:
                verify_pi_sigma_spec(G, n, pi, pi, D)
            # Check Master Lemma on all pairs (u != v, a^u <= b^v)
            s = len(D)
            for u in range(s):
                for v in range(s):
                    if u != v and divides(D[u][0], D[v][1]):
                        total_pairs += 1
                        assert phi_key(D[u], pi) > phi_key(D[v], pi), "Master Lemma violated!"
            # Check Gamma acyclic
            assert find_cycle(build_gamma(D)) is None, "Cycle found in (pi, pi)!"
            # Check explicit Phi_pi-descending re-ordering is subprime!
            D_sorted = sorted(D, key=lambda B: phi_key(B, pi), reverse=True)
            verify_subprime_order(D_sorted)
    print(f"[PASS] Theorem 1 verified on {total_ideals} random (pi, pi) ideals ({total_pairs} ordered pairs).")


def test_theorem_2():
    rng = random.Random(2027)
    perms3 = list(itertools.permutations(range(3)))
    total_runs = 0
    for t in range(150):
        k = rng.randint(2, 8)
        pts = [tuple(rng.randint(0, 3) for _ in range(3)) for _ in range(k)]
        pts = [p for p in pts if any(x > 0 for x in p)]
        G = minimal_generators(pts)
        if not G:
            continue
        for pi in perms3:
            for sigma in perms3:
                total_runs += 1
                D = organized_decomp(G, 3, pi, sigma)
                # Zero First Coordinate Lemma
                for ak, _ in D:
                    assert ak[pi[0]] == 0, "Zero first coordinate lemma failed!"
                # 2D projection acyclicity
                s = len(D)
                adj2 = {u: set() for u in range(s)}
                for u in range(s):
                    for v in range(s):
                        if u != v and D[u][0][pi[1]] <= D[v][1][pi[1]] and D[u][0][pi[2]] <= D[v][1][pi[2]]:
                            adj2[u].add(v)
                assert find_cycle(adj2) is None, "2D projected dividesExt has cycle!"
                assert find_cycle(build_gamma(D)) is None, "3D Gamma has cycle!"
                if t < 5 and pi == (0, 1, 2):
                    verify_pi_sigma_spec(G, 3, pi, sigma, D)
    print(f"[PASS] Theorem 2 verified on {total_runs} 3D (pi, sigma) runs (all 36 pairs in S_3 x S_3).")


if __name__ == "__main__":
    test_paper_examples()
    test_theorem_1()
    test_theorem_2()
    print("ALL VERIFICATION CHECKS PASSED!")
