#!/usr/bin/env python3
"""Exhaustive structured search for k-gamma_t-critical graphs of order Delta+k with delta >= 2,
k odd (stdlib only; independent of sat_search.py and ss.c).

Reduction (Sohn-Kim-Kwon-Lee, arXiv:1001.0797, Lemmas 5 and 9; the proofs are elementary and are
re-proved as Lemma 2.2 of the accompanying note).  Let G be such a graph and v a vertex of degree Delta.  Then
S = V - N[v] has k-1 vertices, G[S] is a perfect matching, every x in N(v) has exactly one
neighbour f(x) in S, and every s in S has at least one neighbour in N(v) (delta >= 2).
Up to isomorphism, G is therefore determined by
  * the class sizes |f^{-1}(s)|, s in S (up to permuting the pairs and swapping inside a pair), and
  * the set of edges inside N(v) (an arbitrary subset of the C(Delta,2) pairs).
For each size vector we treat ALL 2^C(Delta,2) edge sets at once: a set of graphs is a Python
integer used as a bitset indexed by the edge-set code e in [0, 2^m).  The conditions
  (a) no vertex of degree > Delta,
  (b) gamma_t(G) >= k         (no (k-1)-subset is a total dominating set),
  (c) gamma_t(G-u) <= k-1 for every u (some (k-1)-subset of V-u totally dominates G-u)
are each expressed as Boolean combinations of the "edge j present" bitsets.
Every surviving code is decoded and re-checked with verify2.check_critical.

Usage: structsearch.py k Delta
"""
import itertools
import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import verify2  # noqa: E402  (our own independent checker, same directory)


def size_vectors(k, Delta):
    """All ways to give each of the k-1 S-vertices >= 1 private neighbours in N(v), total Delta,
    up to permuting the (k-1)/2 pairs and swapping within a pair."""
    p = (k - 1) // 2
    seen = set()
    out = []
    for comp in itertools.product(range(1, Delta + 1), repeat=k - 1):
        if sum(comp) != Delta:
            continue
        pairs = tuple(sorted((tuple(sorted(comp[2 * i:2 * i + 2], reverse=True))
                              for i in range(p)), reverse=True))
        if pairs not in seen:
            seen.add(pairs)
            out.append(pairs)
    return out


def search(k, Delta, sizes_pairs, verbose=True):
    n = Delta + k
    N = list(range(1, Delta + 1))
    S = list(range(Delta + 1, n))
    sizes = [x for pr in sizes_pairs for x in pr]          # size for S[0], S[1], ...
    partner = {}
    for i in range(0, len(S), 2):
        partner[S[i]] = S[i + 1]
        partner[S[i + 1]] = S[i]
    f = {}
    it = iter(N)
    for s, c in zip(S, sizes):
        for _ in range(c):
            f[next(it)] = s
    fixed = {w: set() for w in range(n)}
    def add(a, b):
        fixed[a].add(b); fixed[b].add(a)
    for x in N:
        add(0, x); add(x, f[x])
    for s in S:
        if s < partner[s]:
            add(s, partner[s])
    # degree of S vertices is fixed
    if any(len(fixed[s]) > Delta for s in S):
        return 0, []
    inner = list(itertools.combinations(N, 2))
    m = len(inner)
    idx = {pr: j for j, pr in enumerate(inner)}
    def eid(a, b):
        return idx[(a, b) if a < b else (b, a)]
    U = 1 << m                         # number of graphs
    FULL = (1 << U) - 1
    Z = []                             # Z[j]: graphs in which inner edge j is ABSENT
    for j in range(m):
        period = 1 << (j + 1)
        unit = (1 << (1 << j)) - 1
        R, width = 1, period               # R = sum_t 2^(t*period), t < U/period
        while width < U:
            R |= R << width
            width *= 2
        Z.append(unit * R)
    none_cache = {}
    def none_of(M):                    # graphs with no edge of M
        M = frozenset(M)
        r = none_cache.get(M)
        if r is None:
            r = FULL
            for j in M:
                r &= Z[j]
            none_cache[M] = r
        return r

    def dom_set(T, u):
        """Bitset of graphs (codes) in which T totally dominates G-u (u=None: G itself)."""
        Tset = set(T)
        TN = [y for y in T if 1 <= y <= Delta]
        r = FULL
        for w in range(n):
            if w == u:
                continue
            if fixed[w] & Tset:
                continue
            if 1 <= w <= Delta:
                M = [eid(w, y) for y in TN if y != w]
                if not M:
                    return 0
                r &= FULL ^ none_of(M)
                if not r:
                    return 0
            else:
                return 0
        return r

    t0 = time.time()
    # (a) degree: inner degree of x <= Delta - 2
    ok = FULL
    for x in N:
        Mx = [eid(x, y) for y in N if y != x]
        if len(Mx) > Delta - 2:
            # popcount over Mx must be <= Delta-2 : dynamic programming over bitsets
            le = [FULL] + [0] * (len(Mx))        # le[c]: graphs with exactly c edges so far
            for j in Mx:
                new = [0] * len(le)
                for c in range(len(le)):
                    if le[c]:
                        new[c] |= le[c] & Z[j]
                        if c + 1 < len(le):
                            new[c + 1] |= le[c] & (FULL ^ Z[j])
                le = new
            allowed = 0
            for c in range(0, Delta - 1):
                allowed |= le[c]
            ok &= allowed
    # (b) gamma_t(G) >= k
    V = list(range(n))
    bad = 0
    for T in itertools.combinations(V, k - 1):
        bad |= dom_set(T, None)
    ok &= FULL ^ bad
    # (c) criticality at every vertex
    for u in V:
        if not ok:
            break
        cu = 0
        for T in itertools.combinations([w for w in V if w != u], k - 1):
            cu |= dom_set(T, u)
        ok &= cu
    cnt = bin(ok).count("1")
    sols = []
    if cnt:
        e = ok
        while e and len(sols) < 2000:
            low = e & -e
            code = low.bit_length() - 1
            sols.append(code)
            e ^= low
    # decode and re-verify with the independent checker
    graphs = []
    for code in sols:
        E = [(a, b) for a in range(n) for b in fixed[a] if a < b]
        E += [inner[j] for j in range(m) if code >> j & 1]
        G = verify2.Graph(n, E, "found")
        good, rep = verify2.check_critical(G, k, verbose=False, lemma9=False)
        assert good, ("decoded graph fails exact check", code, rep["reasons"])
        graphs.append(E)
    if verbose:
        print("  sizes %s : m=%d inner edges, %d labelled solutions (%.1fs)" %
              (sizes_pairs, m, cnt, time.time() - t0), flush=True)
    return cnt, graphs


def canon(n, E):
    """Canonical form by brute force over degree-respecting permutations (small n only)."""
    adj = [set() for _ in range(n)]
    for a, b in E:
        adj[a].add(b); adj[b].add(a)
    # refine by degree sequence of neighbours (cheap invariant) then try all within-class perms
    key = lambda v: (len(adj[v]), sorted(len(adj[u]) for u in adj[v]))
    order = sorted(range(n), key=key)
    classes = []
    for v in order:
        if classes and key(classes[-1][0]) == key(v):
            classes[-1].append(v)
        else:
            classes.append([v])
    best = None
    def rec(i, perm):
        nonlocal best
        if i == len(classes):
            pos = {v: p for p, v in enumerate(perm)}
            code = tuple(sorted((min(pos[a], pos[b]), max(pos[a], pos[b])) for a, b in E))
            if best is None or code < best:
                best = code
            return
        for p in itertools.permutations(classes[i]):
            rec(i + 1, perm + list(p))
    total = 1
    for c in classes:
        for t in range(2, len(c) + 1):
            total *= t
    if total > 200000:
        return None
    rec(0, [])
    return best


def main():
    k, Delta = int(sys.argv[1]), int(sys.argv[2])
    assert k % 2 == 1 and k >= 3
    print("k=%d Delta=%d n=%d (delta>=2): structured exhaustive search" % (k, Delta, Delta + k),
          flush=True)
    total = 0
    iso = set()
    for sp in size_vectors(k, Delta):
        c, graphs = search(k, Delta, sp)
        total += c
        for E in graphs:
            cf = canon(Delta + k, E)
            if cf is not None:
                iso.add(cf)
    print("RESULT k=%d Delta=%d: %s (labelled solutions over all size vectors: %d; "
          "isomorphism classes among decoded: %d)" %
          (k, Delta, "EXISTS" if total else "NONE", total, len(iso)))
    return 0


if __name__ == "__main__":
    sys.exit(main())
