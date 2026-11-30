"""LIFE-20014 (Gavryushkin, Whidden, Matsen 2018, J. Math. Biol. 76:1101, doi:10.1007/s00285-017-1167-9).
Exhaustive test of Conjecture 9 (cluster / split property of shortest paths) in the discrete
time-tree graphs DtT_m (leaves may be sampled at different times) and DtTu_m (ultrametric).

Tree encoding: the 2n-1 nodes sorted by time; position = rank. node[r] is ('L', label) for a leaf or
(c1, c2) = sorted ranks of its children. lens[r] = length of the event interval (r, r+1), in 1..m.
Ultrametric: the n leaves sit together at time 0 and only internal nodes are ranked.
Moves (paper, Sec. 2): length move (+-1 on one interval, staying in 1..m); rank swap of the two nodes
bounding an interval of length 1 when neither is the parent of the other; NNI on an interval of
length 1 whose upper node is the parent of the lower node and the lower node is internal.
Exact BFS on the whole graph; no randomness.
"""
import sys, itertools, json, time
from collections import deque
import numpy as np, scipy.sparse as sp
from scipy.sparse.csgraph import shortest_path, dijkstra

def clusters(t, n_leaf_lead):
    below = {}
    for r, nd in enumerate(t):
        if nd[0] == 'L': below[r] = frozenset([nd[1]])
        else: below[r] = below[nd[0]] | below[nd[1]]
    root = len(t) - 1
    return frozenset(below[r] for r, nd in enumerate(t) if nd[0] != 'L' and r != root)

def relabel_swap(t, i):
    # swap ranks i and i+1 (neither is parent of the other)
    perm = list(range(len(t))); perm[i], perm[i+1] = i+1, i
    new = list(t); new[i], new[i+1] = t[i+1], t[i]
    out = []
    for nd in new:
        if nd[0] == 'L': out.append(nd)
        else: out.append(tuple(sorted((perm[nd[0]], perm[nd[1]]))))
    return tuple(out)

def neighbours(state, m, ultra, n):
    t, lens = state
    lo = n - 1 if ultra else 0       # in ultrametric trees ranks 0..n-1 are the leaves at time 0
    res = []
    for i in range(lo if not ultra else n - 1, len(t) - 1):
        if ultra and i < n - 1: continue
        L = lens[i]
        if m > 1:
            for d in (-1, 1):
                if 1 <= L + d <= m:
                    nl = list(lens); nl[i] = L + d; res.append((t, tuple(nl)))
        if L != 1: continue
        a, b = t[i], t[i+1]
        parent = b[0] != 'L' and i in b
        if not parent:
            if ultra and i == n - 1: continue   # rank n-1 is a leaf slot boundary in ultrametric
            res.append((relabel_swap(t, i), lens))
        elif a[0] != 'L':
            x, y = a; c = b[0] if b[1] == i else b[1]
            for keep, move in ((x, y), (y, x)):
                nt = list(t)
                nt[i] = tuple(sorted((keep, c)))
                nt[i+1] = tuple(sorted((i, move)))
                res.append((tuple(nt), lens))
    return res

def start_tree(n, m, ultra):
    # caterpillar: leaves 0..n-1 first (ranks 0..n-1), then internal nodes
    t = [('L', k) for k in range(n)]
    t.append((0, 1)); prev = n
    for k in range(2, n):
        t.append(tuple(sorted((prev, k)))); prev = len(t) - 1
    lens = tuple([1] * (2 * n - 2))
    return (tuple(t), lens)

def build(n, m, ultra):
    s = start_tree(n, m, ultra)
    idx = {s: 0}; order = [s]; adj = []
    q = deque([s])
    while q:
        v = q.popleft()
        nb = []
        for w in neighbours(v, m, ultra, n):
            if w not in idx:
                idx[w] = len(order); order.append(w); q.append(w); adj.append(None)
            nb.append(idx[w])
        adj_i = idx[v]
        while len(adj) <= adj_i: adj.append(None)
        adj[adj_i] = sorted(set(nb))
    return order, adj

def bfs(adj, s):
    d = [-1] * len(adj); d[s] = 0; q = deque([s])
    while q:
        v = q.popleft()
        for w in adj[v]:
            if d[w] < 0: d[w] = d[v] + 1; q.append(w)
    return d

def show(state):
    t, lens = state
    def nw(r):
        nd = t[r]
        if nd[0] == 'L': return f"{nd[1]}@{r}"
        return f"({nw(nd[0])},{nw(nd[1])})@{r}"
    return nw(len(t) - 1) + ("" if set(lens) == {1} else f" lens={lens}")


def canon_leafperm(state, perm, ultra=False, n=0):
    t, lens = state
    t = tuple(('L', perm[nd[1]]) if nd[0] == 'L' else nd for nd in t)
    if ultra:  # leaves share time 0: put leaf slots back in label order
        slot = {r: t[r][1] for r in range(n)}          # rank -> new label
        newrank = {r: slot[r] for r in range(n)}        # leaf with label k goes to rank k
        newrank.update({r: r for r in range(n, len(t))})
        nt = [None] * len(t)
        for r, nd in enumerate(t):
            nt[newrank[r]] = nd if nd[0] == 'L' else tuple(sorted((newrank[nd[0]], newrank[nd[1]])))
        t = tuple(nt)
    return (t, lens)

def fast_check(n, m, ultra):
    order, adj = build(n, m, ultra)
    N = len(order); idx = {s: i for i, s in enumerate(order)}
    rows = [i for i, nb in enumerate(adj) for _ in nb]; cols = [j for nb in adj for j in nb]
    A = sp.csr_matrix((np.ones(len(rows)), (rows, cols)), shape=(N, N))
    cl = [clusters(t, n) for t, _ in order]
    # orbit representatives under leaf relabelling
    seen = np.zeros(N, bool); reps = []
    for i in range(N):
        if seen[i]: continue
        reps.append(i)
        for p in itertools.permutations(range(n)):
            seen[idx[canon_leafperm(order[i], p, ultra, n)]] = True
    diam = 0; first = None; viol_pairs = 0
    for a in reps:
        da = shortest_path(A, unweighted=True, indices=a)
        diam = max(diam, int(da.max()))
        for C in cl[a]:
            lack = np.array([C not in cl[x] for x in range(N)])
            has = ~lack
            # augmented graph: node N = super source, edges to every x lacking C with weight d(a,x)+1e-9 offset handled exactly
            xs = np.nonzero(lack)[0]
            B = sp.bmat([[A, sp.csr_matrix((N, 1))], [sp.csr_matrix((da[xs] + 1, (np.zeros(len(xs), int), xs)), shape=(1, N)), sp.csr_matrix((1, 1))]]).tocsr()
            dv = dijkstra(B, indices=N)[:N] - 1   # min over x lacking C of d(a,x) + d(x,b)
            bad = np.nonzero(has & (np.abs(dv - da) < 1e-9))[0]
            # b must contain C (shares it with a); a itself trivially excluded since d(a,a)=0 < any via-x path
            if len(bad):
                viol_pairs += len(bad)
                if first is None:
                    b = bad[0]
                    db = shortest_path(A, unweighted=True, indices=b)
                    x = next(x for x in xs if da[x] + db[x] == da[b])
                    first = (a, b, x, int(da[b]), sorted(C))
    return N, len(reps), diam, viol_pairs, first, order


CASES = [  # (n, m, ultrametric)
    (4, 1, True), (5, 1, True), (6, 1, True), (7, 1, True),      # RNNIu: control, proved (Collienne et al. 2021, Thm 2)
    (3, 2, True), (4, 2, True), (5, 2, True), (3, 3, True), (4, 3, True),  # DtTu_m, interval lengths <= m
    (3, 1, False), (4, 1, False), (5, 1, False),                 # RNNI = DtT_1, leaves at different times
    (3, 2, False), (4, 2, False), (3, 3, False),                 # DtT_m
]

if __name__ == "__main__":
    out = []
    for n, m, u in CASES:
        t0 = time.time()
        N, R, diam, vp, first, order = fast_check(n, m, u)
        name = ("DtTu" if u else "DtT") + f"_{m}"
        rec = {"graph": name, "n": n, "m": m, "ultrametric": u, "vertices": N, "orbit_representatives": R,
               "diameter": diam, "cluster_property_violations": vp}
        if first:
            a, b, x, d, C = first
            rec["counterexample"] = {"T": show(order[a]), "R": show(order[b]), "X": show(order[x]), "d": d, "cluster": C}
        out.append(rec)
        print(f"{name:7s} n={n} vertices={N:7d} diameter={diam:3d} violations={vp}  ({time.time()-t0:.0f}s)", flush=True)
    json.dump(out, open("results.json", "w"), indent=1)
