#!/usr/bin/env python3
"""
FORM-21714 (Lai & Liu, "Some open problems on cycles") - Erdős Problem 1, exact small values.
Standard library only.  Reproduces every number in the submission.

f(n) = maximum number of edges of a simple graph on n vertices in which no two cycles have the
same length.  N(c) = minimum number of vertices of such a graph with cyclomatic number c.

Reduction (standard): a maximum graph can be taken connected; deleting degree-1 vertices keeps
the cycles and the cyclomatic number c = m - n + 1; for c >= 2 the resulting core is a subdivision
of a unique connected multigraph K (loops / parallel edges allowed) with min degree >= 3 and the
same c.  Cycles of the graph <-> cycles of K, lengths = sums of the path lengths l_e >= 1;
the graph is simple iff every cycle has length >= 3; |V| = |V(K)| + sum(l_e - 1).  Hence
    f(n) = n - 1 + max{ c : N(c) <= n },   and N(c) <= N(c+1) (delete a non-bridge edge).
Kernels with cyclomatic c are generated from those with c-1 by adding an edge between two points
or attaching a loop-on-a-bridge.  Completeness: if K has a non-bridge, non-loop edge e,
deleting e and suppressing degree-2 vertices gives a kernel with cyclomatic c-1, and K is recovered
by adding an edge between two points (vertices or subdivision points, possibly on the same edge).
Otherwise every edge of K is a loop or a bridge; a leaf block either carries >= 2 loops (delete one:
reverse of "edge from a point to itself") or is a vertex with one loop and one bridge (reverse of
attaching a loop-on-a-bridge).  The generated lists are also checked against brute-force enumeration
for c <= 4.  N(c) is found by iterative deepening on n with an
exhaustive branch-and-bound over path lengths.

Checks printed:
  1. generated kernels == brute-force kernels for c = 2, 3, 4  (3, 15, 111 up to isomorphism)
  2. N(c) for c <= 5: 1, 3, 5, 8, 12, 17, each with a witness graph re-checked by an independent
     cycle enumeration (all cycles listed, lengths pairwise distinct, graph simple)
  3. f(n) for n <= 16, cross-checked by direct brute force over edge subsets for n <= 7
  4. comparison with the lower bound quoted as Theorem 1.1 (Shi) in arXiv:1110.1144v3

Usage: python erdos_cycles_exact.py [--cmax 5]
"""
from __future__ import annotations

import argparse
import itertools
import json
import math
import sys
import time


def kernels(c):
    """All connected multigraphs (loops allowed) with min degree >= 3 and cyclomatic number c,
    up to isomorphism. A multigraph is a sorted tuple of (i, j) with i <= j over vertices 0..k-1."""
    out = []
    for k in range(1, 2 * c - 1):          # 2E >= 3k and E = k + c - 1  =>  k <= 2c - 2
        E = k + c - 1
        pairs = [(i, j) for i in range(k) for j in range(i, k)]
        seen = set()
        perms = list(itertools.permutations(range(k)))

        def canon(es):
            return min(tuple(sorted((min(p[a], p[b]), max(p[a], p[b])) for a, b in es)) for p in perms)

        def rec(idx, chosen, deg):
            if len(chosen) == E:
                if min(deg) < 3:
                    return
                # connectivity
                adj = {v: set() for v in range(k)}
                for a, b in chosen:
                    adj[a].add(b); adj[b].add(a)
                st, vis = [0], {0}
                while st:
                    x = st.pop()
                    for y in adj[x]:
                        if y not in vis:
                            vis.add(y); st.append(y)
                if len(vis) != k:
                    return
                cf = canon(chosen)
                if cf not in seen:
                    seen.add(cf)
                    out.append((k, cf))
                return
            if idx == len(pairs):
                return
            # degree feasibility: remaining edges must fix deficits
            rem = E - len(chosen)
            if sum(max(0, 3 - d) for d in deg) > 2 * rem:
                return
            a, b = pairs[idx]
            # choose multiplicity of this pair (0..rem)
            for mult in range(rem, -1, -1):
                nd = deg[:]
                nd[a] += mult if a != b else 2 * mult
                if a != b:
                    nd[b] += mult
                rec(idx + 1, chosen + [(a, b)] * mult, nd)

        rec(0, [], [0] * k)
    return out


def kernel_cycles(k, es):
    """All cycles of the multigraph as frozensets of edge indices."""
    cycles = set()
    E = len(es)
    inc = {v: [] for v in range(k)}
    for idx, (a, b) in enumerate(es):
        if a == b:
            cycles.add(frozenset([idx]))
        else:
            inc[a].append((idx, b)); inc[b].append((idx, a))
    for s in range(k):
        def dfs(x, used_e, used_v):
            for idx, y in inc[x]:
                if idx in used_e:
                    continue
                if y == s and len(used_e) >= 1:
                    cycles.add(frozenset(used_e | {idx}))
                elif y > s and y not in used_v:
                    dfs(y, used_e | {idx}, used_v | {y})
        dfs(s, frozenset(), {s})
    return [c for c in cycles]


def best_assignment(k, es, cyc, limit):
    """Min extra vertices sum(l_e - 1) with all cycle sums distinct and >= 3, below `limit`
    (exclusive). Returns (extra, lengths) or None."""
    E = len(es)
    # order edges by number of cycles they belong to (most constrained first)
    order = sorted(range(E), key=lambda e: -sum(e in c for c in cyc))
    pos = {e: i for i, e in enumerate(order)}
    # a cycle is complete once its last edge (in `order`) is assigned
    last = {}
    for ci, c in enumerate(cyc):
        last.setdefault(max(pos[e] for e in c), []).append(ci)
    best = [None]
    L = [0] * E

    def rec(i, extra, used):
        if best[0] is not None and extra >= best[0][0]:
            return
        if extra >= limit:
            return
        if i == E:
            best[0] = (extra, L[:])
            return
        e = order[i]
        bound = (best[0][0] if best[0] else limit) - extra
        for l in range(1, bound + 1):
            L[e] = l
            ok = True
            new = set()
            for ci in last.get(i, []):
                s = sum(L[x] for x in cyc[ci])
                if s < 3 or s in used or s in new:
                    ok = False
                    break
                new.add(s)
            if ok:
                rec(i + 1, extra + l - 1, used | new)
        L[e] = 0

    rec(0, 0, frozenset())
    return best[0]


def realize(k, es, lengths):
    """Build the simple graph (edge list on 0..n-1) from kernel + path lengths."""
    edges, nxt = [], k
    for (a, b), l in zip(es, lengths):
        path = [a] + list(range(nxt, nxt + l - 1)) + [b]
        nxt += l - 1
        edges += [(min(x, y), max(x, y)) for x, y in zip(path, path[1:])]
    return nxt, sorted(edges)



def refine(k, es):
    deg = [0] * k
    loops = [0] * k
    for a, b in es:
        if a == b:
            deg[a] += 2
            loops[a] += 1
        else:
            deg[a] += 1
            deg[b] += 1
    col = [(deg[v], loops[v]) for v in range(k)]
    for _ in range(k):
        nb = [[] for _ in range(k)]
        for a, b in es:
            if a != b:
                nb[a].append(col[b])
                nb[b].append(col[a])
        new = [(col[v], tuple(sorted(nb[v]))) for v in range(k)]
        # compress
        keys = sorted(set(new))
        new = [keys.index(x) for x in new]
        if len(set(new)) == len(set(col)) and all(
                (col[i] == col[j]) == (new[i] == new[j]) for i in range(k) for j in range(k)):
            col = new
            break
        col = new
    keys = sorted(set(col))
    return [keys.index(x) for x in col]


def canon(k, es):
    col = refine(k, es)
    classes = {}
    for v in range(k):
        classes.setdefault(col[v], []).append(v)
    order = sorted(classes)
    # positions assigned class by class
    slots = []
    for cl in order:
        slots.append(classes[cl])
    best = None
    for combo in itertools.product(*[itertools.permutations(s) for s in slots]):
        # new label: concatenation order
        lab = {}
        i = 0
        for group in combo:
            for v in group:
                lab[v] = i
                i += 1
        form = tuple(sorted((min(lab[a], lab[b]), max(lab[a], lab[b])) for a, b in es))
        if best is None or form < best:
            best = form
    return (k, best)


def extend(k, es):
    """All kernels obtained from (k, es) by operations (a) and (b)."""
    es = list(es)
    E = len(es)
    out = []
    # points: ('v', i) or ('e', idx)
    points = [("v", i) for i in range(k)] + [("e", j) for j in range(E)]

    def subdivide(edges, kk, idx, times):
        """Subdivide edge idx `times` times; return new edges, new k, list of new vertices in order a->b."""
        a, b = edges[idx]
        new_vs = list(range(kk, kk + times))
        path = [a] + new_vs + [b]
        ne = edges[:idx] + edges[idx + 1:] + [(min(x, y), max(x, y)) for x, y in zip(path, path[1:])]
        return ne, kk + times, new_vs

    # (a) edge between two points (unordered, with repetition)
    for p, q in itertools.combinations_with_replacement(points, 2):
        edges, kk = list(es), k
        if p[0] == "v" and q[0] == "v":
            u, v = p[1], q[1]
        elif p[0] == "e" and q[0] == "e" and p[1] == q[1]:
            # two cases on the same edge: loop at one new point, or edge between two new points
            e2, k2, nv = subdivide(edges, kk, p[1], 1)
            out.append((k2, tuple(e2 + [(nv[0], nv[0])])))
            e2, k2, nv = subdivide(edges, kk, p[1], 2)
            out.append((k2, tuple(e2 + [(nv[0], nv[1])])))
            continue
        else:
            # at least one point on an edge; subdivide in descending index order to keep indices valid
            pts = [p, q]
            vs = []
            for pt in pts:
                vs.append(pt)
            # subdivide edges (handle index shift: remove higher index first)
            e_idx = sorted([pt[1] for pt in pts if pt[0] == "e"], reverse=True)
            mapping = {}
            for idx in e_idx:
                edges, kk, nv = subdivide(edges, kk, idx, 1)
                mapping[idx] = nv[0]
            u = mapping[p[1]] if p[0] == "e" else p[1]
            v = mapping[q[1]] if q[0] == "e" else q[1]
        out.append((kk, tuple(edges + [(min(u, v), max(u, v))])))
    # (b) lollipop at a point
    for p in points:
        edges, kk = list(es), k
        if p[0] == "e":
            edges, kk, nv = subdivide(edges, kk, p[1], 1)
            u = nv[0]
        else:
            u = p[1]
        x = kk
        kk += 1
        out.append((kk, tuple(edges + [(min(u, x), max(u, x)), (x, x)])))
    return out


def min_degree_ok(k, es):
    deg = [0] * k
    for a, b in es:
        deg[a] += 1
        deg[b] += 1
    return min(deg) >= 3


def generate(cmax):
    lists = {2: sorted({canon(k, tuple(es)) for k, es in kernels(2)})}
    for c in range(3, cmax + 1):
        t0 = time.time()
        s = set()
        for k, es in lists[c - 1]:
            for kk, ne in extend(k, es):
                if min_degree_ok(kk, ne):
                    s.add(canon(kk, ne))
        lists[c] = sorted(s)
        print(f"c={c}: {len(lists[c])} kernels generated ({time.time() - t0:.1f}s)", flush=True)
    return lists



def cycle_lengths(n, edges):
    """Independent check: enumerate every simple cycle once (smallest vertex first,
    orientation fixed) and return the list of their lengths."""
    adj = {i: set() for i in range(n)}
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    lens = []
    for s in range(n):
        def dfs(x, path, seen):
            for y in adj[x]:
                if y == s and len(path) >= 3 and path[1] < path[-1]:
                    lens.append(len(path))
                elif y > s and y not in seen:
                    seen.add(y)
                    path.append(y)
                    dfs(y, path, seen)
                    path.pop()
                    seen.discard(y)
        dfs(s, [s], {s})
    return lens




def brute_f(n, kmax):
    """Direct brute force: largest k <= kmax such that some k-edge subset has distinct cycle lengths."""
    E = list(itertools.combinations(range(n), 2))
    for k in range(min(len(E), kmax), 0, -1):
        for S in itertools.combinations(E, k):
            L = cycle_lengths(n, S)
            if len(L) == len(set(L)):
                return k
    return 0


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cmax", type=int, default=5)
    a = ap.parse_args()
    C = a.cmax
    t0 = time.time()
    lists = generate(C)
    print("1. kernel generation vs brute force:")
    for c in range(2, min(C, 4) + 1):
        brute = {canon(k, tuple(es)) for k, es in kernels(c)}
        print(f"   c={c}: generated {len(lists[c])}, brute force {len(brute)}, identical: {brute == set(lists[c])}")
    N = {0: 1, 1: 3}
    wit = {1: [(0, 1), (0, 2), (1, 2)]}
    print("2. N(c) by iterative deepening:")
    for c in range(2, C + 1):
        ks = sorted(((k, es, kernel_cycles(k, es)) for k, es in lists[c]), key=lambda x: len(x[2]))
        n_target = max(N[c - 1], 3)
        best = None
        while best is None:
            for k, es, cyc in ks:
                if len(cyc) + 2 > n_target or k > n_target:
                    continue
                res = best_assignment(k, es, cyc, n_target - k + 1)
                if res is not None and k + res[0] <= n_target:
                    best = (k + res[0], k, es, res[1])
                    break
            if best is None:
                n_target += 1
        n_tot, k, es, lengths = best
        nv, g = realize(k, es, lengths)
        L = cycle_lengths(nv, g)
        ok = len(g) - nv + 1 == c and len(L) == len(set(L)) and min(L) >= 3 and len(set(g)) == len(g)
        N[c], wit[c] = n_tot, g
        print(f"   N({c}) = {n_tot}   witness: {len(g)} edges, cycle lengths {sorted(L)}, check {'OK' if ok else 'FAIL'}")
        print(f"      edges = {g}")
    print(f"3. f(n) = n - 1 + max{{c : N(c) <= n}} for n <= N({C}) - 1 = {N[C] - 1} (since N(c) >= N({C}) for c > {C}):")
    nmax = N[C] - 1  # N(C+1) >= N(C) > nmax, so max c is determined for n <= nmax
    f = {n: n - 1 + max(c for c in N if N[c] <= n) for n in range(1, nmax + 1)}
    print("   " + ", ".join(f"f({n})={f[n]}" for n in f))
    for n in range(3, 8):
        b = brute_f(n, f[n] + 2)
        print(f"   brute force n={n}: {b}  {'agrees' if b == f[n] else 'DISAGREES'}")
    print("4. lower bound quoted as 'Theorem 1.1 (Shi) f(n) >= n + [(sqrt(8n-23)+1)/2] for n >= 3':")
    for n in range(3, nmax + 1):
        shi = n + math.floor((math.sqrt(8 * n - 23) + 1) / 2)
        alt = n + math.floor((math.sqrt(8 * n - 15) - 3) / 2)
        print(f"   n={n:>2}: exact f(n)={f[n]:>2}  quoted bound={shi:>2} {'(exceeds f(n): cannot hold)' if shi > f[n] else ''}"
              f"   n+[(sqrt(8n-15)-3)/2]={alt:>2}")
    print(f"done in {time.time() - t0:.0f}s")


if __name__ == "__main__":
    main()
