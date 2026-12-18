#!/usr/bin/env python3
"""SAT search: does a k-gamma_t-critical graph of order Delta+k with max degree Delta exist?

Definition (Goddard et al.): G has no isolated vertex, gamma_t(G)=k, and for every vertex v that is
not adjacent to a leaf, gamma_t(G-v) < k.

The encoding fixes vertex 0 with N(0) = {1..Delta} and imposes maximum degree <= Delta (and minimum
degree >= 2 if the third argument is 1).  A solution, if found, is printed and re-checked by brute
force.  This is the search that found G14 (run "5 9", leaves allowed; the graph returned has
minimum degree 2) and G16 (run "7 9 1").  Requires PySAT (pip install python-sat); we used
python-sat 1.9.dev25 with its CaDiCaL 1.5.3 back end ('cadical153').  Other versions may return
different graphs.  None of the claims of the accompanying note depends on this script: the graphs
are verified by verify2.py and chk.py.

Usage: sat_search.py k Delta [mindeg2] [solver]
"""
import sys, itertools, time
from pysat.formula import CNF, IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

k = int(sys.argv[1]); D = int(sys.argv[2])
mindeg2 = len(sys.argv) > 3 and sys.argv[3] == '1'
solvername = sys.argv[4] if len(sys.argv) > 4 else 'cadical153'
n = D + k
pool = IDPool()
def E(i, j):
    if i > j: i, j = j, i
    return pool.id(('e', i, j))
cnf = CNF()
V = range(n)
# vertex 0 has degree D with N(0) = {1..D}
for j in range(1, n):
    cnf.append([E(0, j)] if j <= D else [-E(0, j)])
# max degree <= D, and (optionally) min degree >= 2
for v in V:
    lits = [E(v, u) for u in V if u != v]
    enc = CardEnc.atmost(lits, bound=D, vpool=pool, encoding=EncType.seqcounter)
    cnf.extend(enc.clauses)
    if mindeg2:
        enc = CardEnc.atleast(lits, bound=2, vpool=pool, encoding=EncType.seqcounter)
        cnf.extend(enc.clauses)
# gamma_t(G) >= k : no (k-1)-subset is a total dominating set
for S in itertools.combinations(V, k - 1):
    zs = []
    for y in V:
        z = pool.id(('z', S, y))
        zs.append(z)
        for d in S:
            if d != y:
                cnf.append([-z, -E(y, d)])
    cnf.append(zs)
# leaf / support indicators (only needed if leaves allowed)
if not mindeg2:
    for u in V:
        lits = [E(u, w) for w in V if w != u]
        # leaf_u <-> deg(u) == 1 ; we only need leaf_u -> deg(u) <= 1 (sound direction for exemption)
        L = pool.id(('leaf', u))
        enc = CardEnc.atmost(lits, bound=1, vpool=pool, encoding=EncType.seqcounter)
        for cl in enc.clauses:
            cnf.append([-L] + cl)
    for v in V:
        sup = pool.id(('sup', v))
        ps = []
        for u in V:
            if u == v: continue
            p = pool.id(('sp', v, u))
            cnf.append([-p, E(u, v)]); cnf.append([-p, pool.id(('leaf', u))])
            ps.append(p)
        cnf.append([-sup] + ps)
# criticality: for each v (not a support vertex), G-v has a total dominating set of size <= k-1
for v in V:
    crit = pool.id(('crit', v))
    if mindeg2:
        cnf.append([crit])
    else:
        cnf.append([crit, pool.id(('sup', v))])
    sel = {d: pool.id(('s', v, d)) for d in V if d != v}
    enc = CardEnc.atmost(list(sel.values()), bound=k - 1, vpool=pool, encoding=EncType.seqcounter)
    for cl in enc.clauses:
        cnf.append([-crit] + cl)
    for w in V:
        if w == v: continue
        ts = []
        for d in V:
            if d == v or d == w: continue
            t = pool.id(('t', v, w, d))
            cnf.append([-t, sel[d]]); cnf.append([-t, E(w, d)])
            ts.append(t)
        cnf.append([-crit] + ts)

print(f"k={k} Delta={D} n={n} mindeg2={mindeg2} vars={pool.top} clauses={len(cnf.clauses)}", flush=True)
t0 = time.time()
with Solver(name=solvername, bootstrap_with=cnf.clauses) as s:
    res = s.solve()
    print("SAT" if res else "UNSAT", f"time={time.time()-t0:.1f}s", flush=True)
    if res:
        m = set(l for l in s.get_model() if l > 0)
        edges = [(i, j) for i in V for j in V if i < j and E(i, j) in m]
        print("edges:", edges)
        # independent verification
        adj = {v: set() for v in V}
        for i, j in edges: adj[i].add(j); adj[j].add(i)
        def gt(vs):
            vs = list(vs)
            for r in range(1, len(vs) + 1):
                for S in itertools.combinations(vs, r):
                    Ss = set(S)
                    if all(adj[w] & Ss for w in vs):
                        return r
            return None
        degs = [len(adj[v]) for v in V]
        print("degrees:", degs)
        g = gt(V); print("gamma_t(G) =", g)
        leaves = {v for v in V if degs[v] == 1}
        ok = (g == k and max(degs) == D)
        for v in V:
            if adj[v] & leaves: continue
            gv = gt([u for u in V if u != v])
            ok = ok and (gv is not None and gv < k)
        print("verified k-gamma_t-critical of order Delta+k:", ok)
