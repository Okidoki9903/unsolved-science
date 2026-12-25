"""Reproduction for FORM-20647 (E-super vertex magic trees). Usage: python esvm_repro.py [N=13] [M=300].
1) checks the explicit comb labelling for p = 2m+1, m <= M; 2) exhaustively classifies all trees of odd order p <= N.
Standard library only."""
import sys

from itertools import count

def canon(adj):
    # canonical form of an unrooted tree via its center(s) (AHU encoding)
    n = len(adj)
    if n == 1: return '()'
    deg = [len(a) for a in adj]; leaves = [v for v in range(n) if deg[v] <= 1]; rem = n
    while rem > 2:
        nl = []
        for v in leaves:
            rem -= 1
            for u in adj[v]:
                deg[u] -= 1
                if deg[u] == 1: nl.append(u)
            deg[v] = 0
        leaves = nl
    def enc(v, par):
        return '(' + ''.join(sorted(enc(u, v) for u in adj[v] if u != par)) + ')'
    return min(enc(c, -1) if len(leaves) == 1 else enc(c, -1) for c in leaves) if len(leaves) == 1 else \
        min(enc(leaves[0], -1), enc(leaves[1], -1)) if False else \
        min(enc(c, -1) for c in leaves) if len(leaves) == 1 else \
        ''.join(sorted([enc(leaves[0], leaves[1]), enc(leaves[1], leaves[0])]))

def trees(nmax):
    level = {canon([[]]): [[]]}
    yield 1, list(level.values())
    for n in range(2, nmax + 1):
        new = {}
        for t in level.values():
            for v in range(len(t)):
                a = [list(x) for x in t] + [[v]]; a[v].append(n - 1)
                c = canon(a)
                if c not in new: new[c] = a
        level = new
        yield n, list(level.values())

def find_labelling(adj):
    p = len(adj); q = p - 1
    edges = [(u, v) for u in range(p) for v in adj[u] if u < v]
    lo, hi = (p - 1) // 2, (3 * p - 3) // 2
    # order edges by BFS so vertices complete early
    order = []; seen = {0}; stack = [0]
    while stack:
        u = stack.pop(0)
        for v in adj[u]:
            if v not in seen:
                seen.add(v); stack.append(v); order.append((u, v))
    remaining = [len(adj[v]) for v in range(p)]
    w = [0] * p; used = [False] * (q + 1); taken = set(); lab = {}
    def rec(i):
        if i == q: return True
        u, v = order[i]
        for L in range(1, q + 1):
            if used[L]: continue
            ok = True; done = []
            for x in (u, v):
                w[x] += L; remaining[x] -= 1
            for x in (u, v):
                if w[x] > hi: ok = False
                if remaining[x] == 0:
                    if w[x] < lo or w[x] in taken: ok = False
            if ok:
                for x in (u, v):
                    if remaining[x] == 0: taken.add(w[x]); done.append(x)
                used[L] = True; lab[(u, v)] = L
                if rec(i + 1): return True
                used[L] = False
                for x in done: taken.discard(w[x])
            for x in (u, v):
                w[x] -= L; remaining[x] += 1
        return False
    return dict(lab) if rec(0) else None

def describe(adj):
    p = len(adj); degs = sorted((len(a) for a in adj), reverse=True)
    leaves = sum(1 for a in adj if len(a) == 1)
    internal = [v for v in range(p) if len(adj[v]) > 1]
    spine_ok = all(sum(1 for u in adj[v] if len(adj[u]) > 1) <= 2 for v in internal)
    return 'deg=%s leaves=%d caterpillar=%s' % (degs, leaves, spine_ok)

def check(m):
    q, p, k = 2*m, 2*m+1, 5*m+1
    A = lambda i: i if i < m-1 else (i-(m-1) if i < 2*m-1 else 0)
    B = lambda i: i+1 if i < m-1 else (i-(m-1)+m if i < 2*m-1 else 2*m)
    def E(i):
        if i < m-1: return i+1
        if i < 2*m-1:
            j = i-(m-1)
            return m if j == 0 else (m+2 if j == m-1 else 2*m+1-j)
        return m+1
    labs = [E(i) for i in range(q)]
    w = [0]*p; deg = [0]*p
    for i in range(q):
        for v in (A(i), B(i)): w[v] += E(i); deg[v] += 1
    assert sorted(labs) == list(range(1, q+1)), ('edge labels', m)
    assert sorted(k - x for x in w) == list(range(q+1, q+p+1)), ('vertex labels', m)
    assert sum(1 for d in deg if d == 1) == m+1 and len({(min(A(i),B(i)),max(A(i),B(i))) for i in range(q)}) == q
    # tree check: connected with q = p-1 edges
    adj = [[] for _ in range(p)]
    for i in range(q): adj[A(i)].append(B(i)); adj[B(i)].append(A(i))
    seen = {0}; st = [0]
    while st:
        u = st.pop()
        for x in adj[u]:
            if x not in seen: seen.add(x); st.append(x)
    assert len(seen) == p

if __name__ == '__main__':
    import sys, json
    from collections import Counter
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 13
    M = int(sys.argv[2]) if len(sys.argv) > 2 else 300
    for m in range(1, M + 1): check(m)
    print('comb formula verified for m = 1..%d (p = 3..%d)' % (M, 2 * M + 1))
    for n, ts in trees(N):
        if n % 2 == 0 or n < 3: continue
        byleaves = Counter(); yesby = Counter()
        for t in ts:
            L = sum(1 for a in t if len(a) == 1)
            byleaves[L] += 1
            if find_labelling(t) is not None: yesby[L] += 1
        print('p=%d trees=%d E-super VM=%d satisfy leaf bound=%d by leaves {L: [trees, E-super VM]}=%s' % (
            n, len(ts), sum(yesby.values()), sum(c for L, c in byleaves.items() if 2 * L <= n + 1),
            {L: [byleaves[L], yesby[L]] for L in sorted(byleaves)}), flush=True)
