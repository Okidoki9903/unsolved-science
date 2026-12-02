#!/usr/bin/env python3
"""Independent verifier for k-gamma_t-critical graphs of order Delta(G)+k.

Stdlib only.  Written independently of the search programs (sat_search.py, structsearch.py, ss.c).

Definitions (Goddard, Haynes, Henning, van der Merwe, Discrete Math. 286 (2004) 255-261;
Sohn, Kim, Kwon, Lee, Discrete Appl. Math. (2010), arXiv:1001.0797):
  * G is a simple graph with no isolated vertex.
  * gamma_t(G) = minimum size of S with N(S) = V(G) (every vertex, including those of S,
    has a neighbour in S).
  * G is k-gamma_t-critical if gamma_t(G) = k and gamma_t(G - v) < k for every vertex v
    that is not adjacent to a leaf (vertex of degree 1).
    For such v, G - v has no isolated vertex (a vertex isolated in G - v would be a leaf of G
    adjacent to v), so gamma_t(G - v) is defined; this is checked explicitly anyway.
  * The open cases of Sohn et al. (Remark at the end of arXiv:1001.0797) are posed for
    graphs with delta(G) >= 2 (their Section 3 assumes delta >= 2 throughout; their
    Lemma 8 shows such graphs are connected).  We check delta >= 2 and connectivity.

gamma_t is computed by TWO independent exact methods which must agree:
  (A) plain exhaustive search over all subsets of size 1, 2, ... (bitmask test), and
  (B) a branch-and-bound search that branches on the neighbours of an undominated vertex.
Lower bounds gamma_t >= k are therefore certified by exhaustive enumeration of all
(k-1)-subsets (method A), cross-checked by method B.
"""
import itertools
import os
import sys
import time

# ----------------------------------------------------------------------------- graphs

class Graph:
    def __init__(self, n, edges, name=""):
        self.n = n
        self.name = name
        self.edges = set()
        self.nb = [0] * n          # open neighbourhood bitmasks
        for (a, b) in edges:
            assert a != b, "loop"
            assert 0 <= a < n and 0 <= b < n, "vertex out of range"
            e = (min(a, b), max(a, b))
            assert e not in self.edges, "duplicate edge %s" % (e,)
            self.edges.add(e)
            self.nb[a] |= 1 << b
            self.nb[b] |= 1 << a

    def deg(self, v):
        return bin(self.nb[v]).count("1")

    def nbrs(self, v):
        return [u for u in range(self.n) if self.nb[v] >> u & 1]


def from_edges(edges, name=""):
    n = 1 + max(max(e) for e in edges)
    return Graph(n, edges, name)


def amalgamate(G1, v1, G2, v2, name=""):
    """Vertex amalgamation (identify v1 in G1 with v2 in G2).  The new vertex keeps label v1;
    vertices of G2 other than v2 are relabelled to G1.n, G1.n+1, ..."""
    lab = {}
    nxt = G1.n
    for u in range(G2.n):
        if u == v2:
            lab[u] = v1
        else:
            lab[u] = nxt
            nxt += 1
    edges = list(G1.edges) + [(lab[a], lab[b]) for (a, b) in G2.edges]
    return Graph(nxt, edges, name)


def cycle(n):
    return Graph(n, [(i, (i + 1) % n) for i in range(n)], "C%d" % n)


# ----------------------------------------------------------------------------- total domination

def totally_dominates(G, S_mask, target_mask):
    dom = 0
    m = S_mask
    while m:
        low = m & -m
        dom |= G.nb[low.bit_length() - 1]
        m ^= low
    return dom & target_mask == target_mask


def mask_of(vs):
    m = 0
    for v in vs:
        m |= 1 << v
    return m


def gt_exhaustive(G, alive_mask, max_size=None):
    """Method A.  Smallest S subset of alive vertices with every alive vertex adjacent (inside
    the subgraph induced by alive) to S.  Returns (size, S) or (None, None).
    Every subset of size < answer is enumerated, so the lower bound is certified."""
    verts = [v for v in range(G.n) if alive_mask >> v & 1]
    nbm = {v: G.nb[v] & alive_mask for v in verts}
    lim = len(verts) if max_size is None else max_size
    for r in range(1, lim + 1):
        for S in itertools.combinations(verts, r):
            dom = 0
            for s in S:
                dom |= nbm[s]
            if dom == alive_mask:
                return r, S
    return None, None


def gt_branch(G, alive_mask):
    """Method B.  Exact branch and bound, independent of method A."""
    verts = [v for v in range(G.n) if alive_mask >> v & 1]
    nbm = [G.nb[v] & alive_mask for v in range(G.n)]
    for v in verts:
        if nbm[v] == 0:
            return None, None          # isolated vertex: no total dominating set
    best = [len(verts) + 1, None]

    def rec(chosen, dom, size):
        if dom == alive_mask:
            if size < best[0]:
                best[0] = size
                best[1] = chosen
            return
        if size + 1 >= best[0]:
            return
        # simple lower bound: each new vertex dominates at most maxdeg undominated vertices
        und = alive_mask & ~dom
        cnt_und = bin(und).count("1")
        maxgain = max(bin(nbm[v] & und).count("1") for v in verts)
        if maxgain == 0:
            return
        need = -(-cnt_und // maxgain)
        if size + need >= best[0]:
            return
        # branch on the undominated vertex with fewest possible dominators
        u_best, c_best = None, None
        m = und
        while m:
            low = m & -m
            u = low.bit_length() - 1
            c = bin(nbm[u]).count("1")
            if c_best is None or c < c_best:
                u_best, c_best = u, c
            m ^= low
        cand = nbm[u_best]
        while cand:
            low = cand & -cand
            w = low.bit_length() - 1
            if not chosen >> w & 1:
                rec(chosen | low, dom | nbm[w], size + 1)
            cand ^= low

    rec(0, 0, 0)
    if best[1] is None:
        return None, None
    return best[0], tuple(v for v in range(G.n) if best[1] >> v & 1)


def gamma_t(G, alive_mask):
    a, Sa = gt_exhaustive(G, alive_mask)
    b, Sb = gt_branch(G, alive_mask)
    assert a == b, "methods disagree: exhaustive=%s branch=%s" % (a, b)
    if a is not None:
        assert totally_dominates(G, mask_of(Sa), alive_mask)
        assert totally_dominates(G, mask_of(Sb), alive_mask)
    return a, Sa


# ----------------------------------------------------------------------------- properties

def connected(G):
    seen = 1
    frontier = 1
    while frontier:
        new = 0
        m = frontier
        while m:
            low = m & -m
            new |= G.nb[low.bit_length() - 1]
            m ^= low
        frontier = new & ~seen
        seen |= new
    return seen == (1 << G.n) - 1


def check_critical(G, k, require_delta2=True, verbose=True, lemma9=True, require_connected=True):
    """Return (ok, report dict)."""
    t0 = time.time()
    n = G.n
    degs = [G.deg(v) for v in range(n)]
    Delta, delta = max(degs), min(degs)
    full = (1 << n) - 1
    rep = {"name": G.name, "n": n, "m": len(G.edges), "Delta": Delta, "delta": delta,
           "degrees": degs}
    ok = True
    reasons = []
    if delta == 0:
        ok = False; reasons.append("isolated vertex")
    rep["connected"] = connected(G)
    if require_connected and not rep["connected"]:
        ok = False; reasons.append("disconnected")
    if require_delta2 and delta < 2:
        ok = False; reasons.append("delta < 2")
    if n != Delta + k:
        ok = False; reasons.append("n != Delta + k")
    g, S = gamma_t(G, full)
    rep["gamma_t"] = g
    rep["gamma_t_set"] = S
    if g != k:
        ok = False; reasons.append("gamma_t = %s != k" % g)
    leaves = [v for v in range(n) if degs[v] == 1]
    support = [v for v in range(n) if any(degs[u] == 1 for u in G.nbrs(v))]
    rep["leaves"], rep["support"] = leaves, support
    rows = []
    for v in range(n):
        if v in support:
            rows.append((v, "exempt (support vertex)", None, None))
            continue
        alive = full & ~(1 << v)
        iso = [u for u in range(n) if u != v and (G.nb[u] & alive) == 0]
        if iso:
            ok = False; reasons.append("G-%d has isolated vertex" % v)
            rows.append((v, "isolated in G-v", iso, None)); continue
        gv, Sv = gamma_t(G, alive)
        if gv is None or not gv < k:
            ok = False; reasons.append("gamma_t(G-%d) = %s not < k" % (v, gv))
        # Lemma 5 of Sohn et al.: a gamma_t(G-v)-set contains no neighbour of v (for critical G)
        rows.append((v, gv, Sv, any(G.nb[v] >> s & 1 for s in Sv)))
    rep["rows"] = rows
    # Lemma 9(3) structure around a maximum degree vertex (informational)
    if lemma9:
        v0 = degs.index(Delta)
        Nv = G.nbrs(v0)
        R = [u for u in range(n) if u != v0 and u not in Nv]
        Rm = mask_of(R)
        comps_ok = all(bin(G.nb[u] & Rm).count("1") == 1 for u in R)
        priv = all(bin(G.nb[x] & Rm).count("1") == 1 for x in Nv)
        rep["lemma9"] = (v0, R, comps_ok, priv)
    rep["ok"], rep["reasons"], rep["time"] = ok, reasons, time.time() - t0
    if verbose:
        print("=" * 78)
        print("%s : k=%d  n=%d  |E|=%d  Delta=%d  delta=%d  connected=%s" %
              (G.name, k, n, len(G.edges), Delta, delta, rep["connected"]))
        print("  degrees:", degs)
        print("  n == Delta + k :", n == Delta + k)
        print("  gamma_t(G) = %s  (exhaustive over all subsets of size < %s, cross-checked by "
              "branch and bound); a minimum TDS: %s" % (g, g, list(S) if S else S))
        print("  leaves:", leaves, " support vertices (exempt):", support)
        for (v, gv, Sv, hit) in rows:
            if isinstance(gv, int):
                print("    gamma_t(G-%2d) = %d   witness %s%s" %
                      (v, gv, list(Sv), "" if not hit else "   [contains a neighbour of v]"))
            else:
                print("    G-%2d : %s %s" % (v, gv, Sv if Sv else ""))
        if lemma9:
            v0, R, c_ok, p_ok = rep["lemma9"]
            print("  Lemma 9 structure at v0=%d: V-N[v0]=%s induces perfect matching: %s; "
                  "every x in N(v0) has exactly one nbr in V-N[v0]: %s" % (v0, R, c_ok, p_ok))
        print("  RESULT: %s %s  (%.1fs)" % ("PASS" if ok else "FAIL", reasons if reasons else "",
                                           rep["time"]))
    return ok, rep


# ----------------------------------------------------------------------------- witnesses

G14_EDGES = [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 2), (1, 3),
             (1, 4), (1, 10), (2, 6), (2, 8), (2, 10), (3, 9), (3, 13), (4, 5), (4, 11), (5, 6),
             (5, 7), (5, 11), (6, 13), (7, 9), (7, 12), (8, 9), (8, 10), (9, 10), (10, 11),
             (12, 13)]
G12_EDGES = [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 4), (1, 7), (1, 11),
             (2, 6), (2, 8), (3, 5), (3, 6), (3, 9), (4, 5), (4, 8), (5, 10), (6, 11), (7, 9),
             (8, 9), (10, 11)]
G16_EDGES = [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 2), (1, 3),
             (1, 4), (1, 11), (2, 5), (2, 12), (3, 13), (4, 6), (4, 15), (5, 10), (6, 9), (6, 14),
             (7, 8), (7, 11), (8, 9), (8, 12), (9, 10), (10, 11), (12, 14), (13, 15)]
G18_EDGES = G14_EDGES + [(0, 14), (14, 15), (15, 16), (16, 17), (0, 17)]


def sohn_3crit_even(Delta):
    """3-gamma_t-critical graph of order Delta+3 for even Delta >= 2 (Sohn et al., proof of
    Theorem 2(2) with m = 3): v1; U, W of size Delta/2; u1 ~ U, w1 ~ W, u1 ~ w1; between U and W
    the graph K_{h,h} minus a perfect matching."""
    h = Delta // 2
    v1, u1, w1 = 0, 1, 2
    U = list(range(3, 3 + h))
    W = list(range(3 + h, 3 + 2 * h))
    E = [(v1, x) for x in U + W] + [(u1, x) for x in U] + [(w1, y) for y in W] + [(u1, w1)]
    E += [(U[i], W[j]) for i in range(h) for j in range(h) if i != j]
    return Graph(3 + 2 * h, E, "Sohn 3-crit Delta=%d" % Delta)


def parse_found_graphs(path):
    """Parse found_graphs.txt so we can confirm it lists the same graphs as this script."""
    import ast
    out = {}
    if not os.path.exists(path):
        return out
    base = None
    for line in open(path):
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        key, _, rest = line.partition(":")
        rest = rest.strip()
        if rest.startswith("k=5 Delta=9 edges +"):
            extra = ast.literal_eval(rest.split("+", 1)[1].strip())
            out[key.strip()] = out["k=5 Delta=9 n=14"] + extra
        elif "edges +" in rest:
            pass
        else:
            out[key.strip()] = ast.literal_eval(rest)
    return out


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    allok = True

    print("#" * 78)
    print("# Part 0: the edge lists checked here agree with found_graphs.txt")
    fg = parse_found_graphs(os.path.join(here, "found_graphs.txt"))
    for key, E in [("k=5 Delta=9 n=14", G14_EDGES), ("k=5 Delta=7 n=12", G12_EDGES),
                   ("k=7 Delta=9 n=16", G16_EDGES)]:
        if key in fg:
            same = set(map(tuple, fg[key])) == set(E)
            print("  %-18s matches found_graphs.txt: %s" % (key, same))
        else:
            print("  %-18s not in found_graphs.txt" % key)
    k18 = [k for k in fg if k.startswith("k=7 Delta=11")]
    if k18:
        print("  %-18s matches found_graphs.txt: %s" %
              ("k=7 Delta=11 n=18", set(map(tuple, fg[k18[0]])) == set(G18_EDGES)))

    print("#" * 78)
    print("# Part 1: positive controls (known gamma_t-critical graphs of order Delta+k)")
    controls = [(cycle(5), 3), (cycle(6), 4), (sohn_3crit_even(4), 3), (sohn_3crit_even(6), 3),
                (sohn_3crit_even(8), 3)]
    for G, k in controls:
        ok, _ = check_critical(G, k, verbose=False)
        print("  %-24s k=%d : %s" % (G.name, k, "PASS" if ok else "FAIL"))
        allok &= ok

    print("# Part 1b: negative controls (must FAIL)")
    negs = [(cycle(7), 4, "C7 (not critical, n != Delta+k)"),
            (cycle(8), 4, "C8"),
            # corona of K3: 3-gamma_t-critical of order Delta+3 with Delta = 3, but has leaves
            (Graph(6, [(0, 1), (1, 2), (0, 2), (0, 3), (1, 4), (2, 5)], "cor(K3)"), 3,
             "cor(K3) (critical but delta=1)")]
    G14 = from_edges(G14_EDGES, "G14")
    for (a, b) in [(1, 2), (7, 12), (0, 9)]:
        E = [e for e in G14_EDGES if e != (a, b)]
        negs.append((Graph(14, E, "G14 minus %d-%d" % (a, b)), 5, "G14 minus edge %d-%d" % (a, b)))
    E = G14_EDGES + [(11, 12)]
    negs.append((Graph(14, E, "G14 plus 11-12"), 5, "G14 plus edge 11-12"))
    for G, k, label in negs:
        ok, rep = check_critical(G, k, verbose=False, lemma9=False)
        print("  %-34s : %s %s" % (label, "PASS(!)" if ok else "FAIL (as expected)",
                                    rep["reasons"]))
        allok &= (not ok)
    ok, rep = check_critical(negs[2][0], 3, require_delta2=False, verbose=False, lemma9=False)
    print("  cor(K3) without the delta>=2 requirement: %s  (shows that delta>=2 is needed to make "
          "the Delta=3 case non-trivial)" % ("PASS" if ok else "FAIL"))
    # G12 + disjoint K2: 7-gamma_t-critical of order Delta+7 with Delta=7 once leaves are allowed
    G12K2 = Graph(14, G12_EDGES + [(12, 13)], "G12 + K2")
    ok, rep = check_critical(G12K2, 7, require_delta2=False, require_connected=False,
                             verbose=False, lemma9=False)
    print("  G12 + K2 (disjoint union, has leaves) as a 7-critical graph of order Delta+7, Delta=7, "
          "if delta>=2 and connectivity are dropped: %s" % ("PASS" if ok else "FAIL"))

    print("#" * 78)
    print("# Part 2: the witnesses")
    results = {}
    G12 = from_edges(G12_EDGES, "G12 (k=5, Delta=7)")
    G16 = from_edges(G16_EDGES, "G16 (k=7, Delta=9)")
    G14.name = "G14 (k=5, Delta=9)"
    G18 = from_edges(G18_EDGES, "G18 = G14 o_0 C5 (k=7, Delta=11)")
    # same graph built by the amalgamation routine (identify G14's vertex 0 with a vertex of C5)
    G18b = amalgamate(G14, 0, cycle(5), 0, "G14 amalgamated with C5 (routine)")
    assert G18b.edges == G18.edges, "amalgamation mismatch"
    print("  G18 edge list equals amalgamate(G14, 0, C5, 0): True")
    # alternative constructions of the k=7 cases from the k=5, Delta=7 graph (Lemma 4 of Sohn et al.)
    G16b = amalgamate(G12, 0, cycle(5), 0, "G12 o C5 (k=7, Delta=9)")
    G18c = amalgamate(G12, 0, sohn_3crit_even(4), 0, "G12 o Sohn3crit(Delta=4) (k=7, Delta=11)")
    for G, k in [(G14, 5), (G12, 5), (G16, 7), (G18, 7), (G16b, 7), (G18c, 7)]:
        ok, rep = check_critical(G, k)
        results[G.name] = ok
        allok &= ok

    print("#" * 78)
    print("SUMMARY")
    for name, ok in results.items():
        print("  %-48s %s" % (name, "PASS" if ok else "FAIL"))
    print("ALL CHECKS PASSED" if allok else "SOME CHECK FAILED")
    return 0 if allok else 1


if __name__ == "__main__":
    sys.exit(main())
