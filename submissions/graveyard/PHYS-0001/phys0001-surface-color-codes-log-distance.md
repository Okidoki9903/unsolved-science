# PHYS-0001 dead end: surface and color codes with check weight ≤ 6 have d = O(log n) at rate ≥ 0.15

**Problem:** PHYS-0001 (check weight ≤ 6, rate k/n ≥ 0.15, distance d ≥ Ω(√n)).

**The approach that fails:** growing hyperbolic surface codes, or 2D color codes, into a family that meets
the target. This includes finite covers of hyperbolic tilings, such as the merged {5,5} voltage-cover
codes [[1320,266,7]], [[2640,530,7]] and [[5280,1058,8]] (`aghilliotti-finite-voltage-cover`).

## Why it fails

**Theorem (Delfosse 2013, arXiv:1301.6588).** Every surface code and every color code satisfies

    k · d² ≤ C · (log k)² · n,

where C depends only on the check weight.

With check weight ≤ 6, C is a fixed constant. If k ≥ 0.15 n, then d² ≤ (C / 0.15) · (log n)², so
**d = O(log n)**. A family with d ≥ Ω(√n) is therefore impossible.

Hyperbolic geometry buys constant rate but only logarithmic distance. Breuckmann and Terhal
(arXiv:1506.04029) construct exactly such families.

## What weight ≤ 6 allows

**Surface codes.** Qubits sit on the edges of a closed surface, X checks on vertices and Z checks on
faces. For a regular {p, q} tiling (faces with p sides, q faces at each vertex), the check weights are q
(X) and p (Z), and the rate tends to 1 − 2/p − 2/q.

| tiling | asymptotic rate | geometry |
|---|---|---|
| {3,6}, {4,4}, {6,3} | 0 | flat (torus) |
| {4,5}, {5,4} | 1/10 | hyperbolic |
| **{4,6}, {6,4}** | **1/6** | hyperbolic |
| **{5,5}** | **1/5** | hyperbolic |
| **{5,6}, {6,5}** | **4/15** | hyperbolic |
| **{6,6}** | **1/3** | hyperbolic |

The bold rows are the regular tilings with check weight ≤ 6 and rate ≥ 0.15. All of them are
hyperbolic, so the theorem applies.

For any tiling, regular or not, with all vertex degrees and face sizes ≤ 6, we have V ≥ E/3 and
F ≥ E/3. So k = 2 − χ ≤ 2 + n/3.

**Color codes.** Qubits sit on the vertices of a trivalent tiling with 3-colorable faces, and every face
carries an X and a Z check whose weight is the face size.

- If every face has ≤ 6 sides, then 2E = Σ|f| ≤ 6F. With 3V = 2E this gives χ = F − E/3 ≥ 0.
- So the surface is a sphere, torus, projective plane or Klein bottle, and k ≤ 4.
- At check weight ≤ 6, color codes therefore cannot even keep a constant rate. Rate ≥ 0.15 is only
  possible for n ≤ 26.

## Consequences for PHYS-0001

- The merged {5,5} voltage-cover codes (rate ≈ 0.2, d = 7, 8) are genuine finite codes. Larger covers
  keep the rate, but their distance can only grow like log n. They cannot become the √n family.
- This complements DEAD-0001, which covers Euclidean 2D layouts via Bravyi–Poulin–Terhal.
  Non-locality that comes only from hyperbolic 2D geometry is not enough.
- **Not excluded:** higher-dimensional hyperbolic manifolds (their check weights are larger) and
  constructions that are not 2D homological codes.

## Independent check of the merged {5,5} covers

`aghilliotti-finite-voltage-cover` certifies its distances by listing every simple cycle up to a
length cutoff. We re-derived them with separate code and a different method, with no cutoff:

1. Rebuild each cover from the stored base tiling and voltages: lifted edge (e, s) joins (u, s) to
   (v, s ⊕ α_e), and each pentagon lifts to D pentagons (all face voltages are trivial).
2. Check the CSS structure directly. Get k from graph components: an incidence matrix over GF(2) has
   rank V − (number of components).
3. Compute the exact shortest homologically nontrivial cycle in both sectors, from BFS trees rooted
   at every vertex. This is Horton's candidate set: for a vertex v on a shortest nontrivial cycle C,
   C is the mod-2 sum of the walks "tree path + edge + tree path", each of length ≤ |C|, and at least
   one of them is nontrivial. A cycle is a stabilizer iff it is a cut of the other graph, that is,
   iff it is orthogonal to every fundamental cycle of that graph.

| cover degree | n | k | k/n | d_X | d_Z | claimed |
|---|---|---|---|---|---|---|
| 4 | 1320 | 266 | 0.2015 | 7 | 7 | 7, 7 ✓ |
| 8 | 2640 | 530 | 0.2008 | 7 | 7 | 7, 7 ✓ |
| 16 | 5280 | 1058 | 0.2004 | 8 | 8 | 8, 8 ✓ |

- All three covers are connected, with rank_X = rank_Z = 132D − 1 and check weight 5.
- The witnesses stored in `degree{4,8,16}.json` are nontrivial logicals of the stated weight.
- The numbers of minimum-length candidates (5796 = 7 · 828, 6496 = 7 · 928, 16128 = 8 · 2016,
  14848 = 8 · 1856) are consistent with the numbers of minimum-weight logical cycles reported there.
- Sanity runs: L₁ × L₂ toric codes give min(L₁, L₂), and the base tiling gives [[330, 68, 6]].
- The total run time is about 20 s.

So the merged codes are sound: check weight 5, rate ≈ 0.2, d = 7 and 8. The open question is only how
their distance grows, and the theorem above says it grows like log n.

<details><summary><code>vcheck.py</code>: run as <code>python3 vcheck.py base.json voltages.json D [degreeD.json]</code>
with the files from <code>submissions/solutions/PHYS-0001/artifacts/aghilliotti-finite-voltage-cover/</code> (needs numpy)</summary>

```python
"""Independent check of the {5,5} voltage-cover codes (aghilliotti, PHYS-0001).

Rebuilds the degree-D cover from base.json + voltages.json with its own code,
checks CSS structure and k, and computes the exact X and Z distances with the
Horton-candidate method (no length cutoff):

  d = min over roots v and edges e=(x,y) of the closed walk
      T_v(v,x) + e + T_v(y,v)   that is homologically nontrivial,

where T_v is a BFS tree.  Every shortest nontrivial cycle C through v is a
mod-2 sum of such walks of length <= |C|, so the minimum is exact.

Nontriviality of an X-type cycle c (a cycle of the face graph) is tested
against the cycle space of the vertex graph: c is a stabilizer iff it is a cut,
iff it is orthogonal to every fundamental cycle of a spanning tree.

usage: vcheck.py BASE_JSON VOLTAGES_JSON DEGREE [CLAIMS_JSON]
"""
import json
import sys
from collections import deque

import numpy as np


def incidence(rows, n):
    ends = [[] for _ in range(n)]
    for r, sup in enumerate(rows):
        assert len(set(sup)) == len(sup)
        for q in sup:
            ends[q].append(r)
    assert all(len(e) == 2 for e in ends), "each qubit must be in exactly two checks"
    return [tuple(e) for e in ends]          # (lower row, higher row)


def build_cover(X, Z, alpha, D):
    """Regular Z_2^m cover (D = 2^m): lifted edge (e,s) joins (u,s) and (v,s^a_e)."""
    assert D & (D - 1) == 0
    m = len(alpha)
    assert all(0 <= a < D for a in alpha)
    ends = incidence(X, m)
    incidence(Z, m)                          # every edge lies on exactly two faces
    n = D * m
    hx = [[] for _ in range(D * len(X))]
    for e, (u, v) in enumerate(ends):
        for s in range(D):
            q = D * e + s
            hx[D * u + s].append(q)
            hx[D * v + (s ^ alpha[e])].append(q)
    hz = []
    for face in Z:
        # cyclic order of the face boundary, found from scratch
        at_vertex = {}
        for e in face:
            for w in ends[e]:
                at_vertex.setdefault(w, []).append(e)
        assert all(len(es) == 2 for es in at_vertex.values())
        w0 = next(iter(at_vertex))
        walk, w, e = [], w0, at_vertex[w0][0]
        for _ in face:
            u, v = ends[e]
            walk.append((e, w == u))
            w = v if w == u else u
            e = at_vertex[w][0] if at_vertex[w][1] == e else at_vertex[w][1]
        assert w == w0 and {e for e, _ in walk} == set(face)
        for s0 in range(D):
            t, row = s0, []
            for e, from_lower in walk:
                row.append(D * e + (t if from_lower else t ^ alpha[e]))
                t ^= alpha[e]
            assert t == s0, "face voltage must be trivial"
            assert len(set(row)) == len(row)
            hz.append(sorted(row))
    return n, hx, hz


def components(nv, ends):
    parent = list(range(nv))

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a
    for u, v in ends:
        ru, rv = find(u), find(v)
        if ru != rv:
            parent[ru] = rv
    return len({find(a) for a in range(nv)})


def adjacency(nv, ends):
    adj = [[] for _ in range(nv)]
    for q, (u, v) in enumerate(ends):
        adj[u].append((v, q))
        adj[v].append((u, q))
    return adj


def bfs(adj, root):
    nv = len(adj)
    depth = [-1] * nv
    pe = [-1] * nv
    par = [-1] * nv
    depth[root] = 0
    order = [root]
    dq = deque([root])
    while dq:
        x = dq.popleft()
        for y, q in adj[x]:
            if depth[y] < 0:
                depth[y] = depth[x] + 1
                pe[y] = q
                par[y] = x
                order.append(y)
                dq.append(y)
    return order, depth, par, pe


def cycle_functionals(nv, ends):
    """M[q] = bitset of fundamental cycles (of a BFS spanning tree) that contain q."""
    adj = adjacency(nv, ends)
    order, depth, par, pe = bfs(adj, 0)
    assert len(order) == nv, "graph must be connected"
    tree = {pe[x] for x in order if pe[x] >= 0}
    nontree = [q for q in range(len(ends)) if q not in tree]
    W = (len(nontree) + 63) // 64
    M = np.zeros((len(ends), W), dtype=np.uint64)
    for j, g in enumerate(nontree):
        word, bit = divmod(j, 64)
        b = np.uint64(1) << np.uint64(bit)
        M[g, word] |= b
        a, c = ends[g]
        while a != c:                      # climb to the LCA, marking tree edges
            if depth[a] >= depth[c]:
                M[pe[a], word] |= b
                a = par[a]
            else:
                M[pe[c], word] |= b
                c = par[c]
    return M, len(nontree)


def is_cut(c_edges, nv, ends):
    """True iff the edge set is a cut (= sum of vertex stars) of the graph."""
    cset = set(c_edges)
    adj = adjacency(nv, ends)
    colour = [-1] * nv
    for s in range(nv):
        if colour[s] >= 0:
            continue
        colour[s] = 0
        dq = deque([s])
        while dq:
            x = dq.popleft()
            for y, q in adj[x]:
                want = colour[x] ^ (q in cset)
                if colour[y] < 0:
                    colour[y] = want
                    dq.append(y)
                elif colour[y] != want:
                    return False
    return True


def exact_distance(own_ends, n_own, opp_ends, n_opp):
    """Shortest cycle of the opposite-check graph that is not a cut of the own-check graph."""
    M, ncyc = cycle_functionals(n_own, own_ends)
    adj = adjacency(n_opp, opp_ends)
    ex = np.array([u for u, _ in opp_ends])
    ey = np.array([v for _, v in opp_ends])
    best, hits, wit = None, 0, None
    for root in range(n_opp):
        order, depth, par, pe = bfs(adj, root)
        P = np.zeros((n_opp, M.shape[1]), dtype=np.uint64)
        dep = np.array(depth)
        # fill potentials level by level
        lv = [[] for _ in range(max(depth) + 1)]
        for x in order[1:]:
            lv[depth[x]].append(x)
        for xs in lv[1:]:
            xs = np.array(xs)
            P[xs] = P[np.array([par[x] for x in xs])] ^ M[np.array([pe[x] for x in xs])]
        syn = P[ex] ^ M ^ P[ey]
        nz = syn.any(axis=1)
        if not nz.any():
            continue
        L = dep[ex] + dep[ey] + 1
        Ln = L[nz]
        m = int(Ln.min())
        if best is None or m < best:
            best, hits = m, 0
            q = int(np.flatnonzero(nz & (L == m))[0])
            wit = (root, q, par, pe)
        if m == best:
            hits += int((Ln == m).sum())
    root, q, par, pe = wit
    walk = [q]
    for x in opp_ends[q]:
        while x != root:
            walk.append(pe[x])
            x = par[x]
    cyc = sorted({e for e in walk if walk.count(e) % 2})
    return best, hits, cyc, ncyc


def in_kernel(vec, rows):
    s = set(vec)
    return all(sum(q in s for q in r) % 2 == 0 for r in rows)


def main():
    base_path, volt_path, D = sys.argv[1], sys.argv[2], int(sys.argv[3])
    claims = json.load(open(sys.argv[4])) if len(sys.argv) > 4 else None
    checks = json.load(open(base_path))["checks"]
    alpha = json.load(open(volt_path))[str(D)]["edge_voltages"]
    n, hx, hz = build_cover(checks["X"], checks["Z"], alpha, D)
    xe, ze = incidence(hx, n), incidence(hz, n)
    # CSS commutation, computed directly
    owner = {}
    for i, r in enumerate(hx):
        for q in r:
            owner.setdefault(q, []).append(i)
    for r in hz:
        cnt = {}
        for q in r:
            for i in owner[q]:
                cnt[i] = cnt.get(i, 0) + 1
        assert all(c % 2 == 0 for c in cnt.values()), "H_X H_Z^T != 0"
    cx, cz = components(len(hx), xe), components(len(hz), ze)
    rx, rz = len(hx) - cx, len(hz) - cz           # GF(2) rank of a graph incidence matrix
    k = n - rx - rz
    wmax = max(map(len, hx + hz))
    out = {"degree": D, "n": n, "k": k, "rank_X": rx, "rank_Z": rz,
           "components_X_graph": cx, "components_Z_graph": cz, "max_check_weight": wmax}
    # X-type logicals: cycles of the Z-check (face) graph that are not cuts of the X-check graph
    dX, hX, wX, ncX = exact_distance(xe, len(hx), ze, len(hz))
    dZ, hZ, wZ, ncZ = exact_distance(ze, len(hz), xe, len(hx))
    assert len(wX) == dX and in_kernel(wX, hz) and not is_cut(wX, len(hx), xe)
    assert len(wZ) == dZ and in_kernel(wZ, hx) and not is_cut(wZ, len(hz), ze)
    out.update({"d_X": dX, "d_Z": dZ, "witness_X": wX, "witness_Z": wZ,
                "min_candidates_X": hX, "min_candidates_Z": hZ})
    if claims:
        for s, rows_k, own_n, own_e in (("X", hz, len(hx), xe), ("Z", hx, len(hz), ze)):
            w = claims["distance"][s]["witness"]
            out[f"claimed_witness_{s}_ok"] = (len(w) == claims["distance"][s]["distance"]
                                              and in_kernel(w, rows_k)
                                              and not is_cut(w, own_n, own_e))
        out["claims_match"] = (claims["n"] == n and claims["k"] == k
                               and claims["rank_X"] == rx and claims["rank_Z"] == rz
                               and claims["distance"]["X"]["distance"] == dX
                               and claims["distance"]["Z"]["distance"] == dZ)
    print(json.dumps(out))


if __name__ == "__main__":
    main()
```

</details>

## References

- N. Delfosse, *Tradeoffs for reliable quantum information storage in surface codes and color codes*, ISIT 2013, arXiv:1301.6588.
- N. P. Breuckmann, B. M. Terhal, *Constructions and noise threshold of hyperbolic surface codes*, IEEE Trans. Inf. Theory 62, 3731 (2016), arXiv:1506.04029.
- N. P. Breuckmann et al., *Hyperbolic and semi-hyperbolic surface codes for quantum storage*, Quantum Sci. Technol. 2, 035007 (2017), arXiv:1703.00590.
