#!/usr/bin/env python3
"""Qubit-permutation equivalence test for two CSS codes given as verifier payloads (JSON with H_X, H_Z).

usage: python3 equiv.py A.json B.json

Method. For each code take the canonical check set E_X = all words of weight <= 6 in rowspace(H_X) and
E_Z likewise (meet-in-the-middle enumeration of ker(H_Z) resp. ker(H_X), keeping the words that lie in the
row space). A qubit permutation maps code A onto code B (S_X -> S_X', S_Z -> S_Z', or with the sectors swapped)
iff it maps these canonical sets onto each other, provided they span the stabiliser spaces (checked).
The search is individualisation + colour refinement on the tripartite graph qubits / E_X / E_Z.
Any permutation printed is then verified directly by linear algebra (ranks), independently of the search:
"VERIFIED" lines do not depend on the search being correct. "no isomorphism" does depend on it.
"""
import sys, json, itertools

def ech(vs):
    b = {}
    for v in vs:
        while v:
            l = v.bit_length() - 1
            if l in b: v ^= b[l]
            else: b[l] = v; break
    return b
def red(b, v):
    while v:
        l = v.bit_length() - 1
        if l in b: v ^= b[l]
        else: return v
    return 0
def load(p):
    d = json.load(open(p)); f = lambda M: [sum(1 << i for i, x in enumerate(r) if x) for r in M]
    return f(d["H_X"]), f(d["H_Z"]), len(d["H_X"][0])
def lowker(H, n, wmax=6):
    H = list(ech(H).values())
    cols = [sum(((H[i] >> j) & 1) << i for i in range(len(H))) for j in range(n)]
    tab = {}
    for w in range(4):
        for c in itertools.combinations(range(n), w):
            s = m = 0
            for j in c: s ^= cols[j]; m |= 1 << j
            tab.setdefault(s, []).append(m)
    out = set()
    for L in tab.values():
        for i in range(len(L)):
            for j in range(i):
                v = L[i] ^ L[j]
                if bin(v).count("1") <= wmax: out.add(v)
    return out
def canon(HX, HZ, n):
    bx = ech(HX); bz = ech(HZ)
    EX = sorted(w for w in lowker(HZ, n) if red(bx, w) == 0)
    EZ = sorted(w for w in lowker(HX, n) if red(bz, w) == 0)
    assert len(ech(EX)) == len(bx) and len(ech(EZ)) == len(bz), "low-weight words do not span the stabilisers"
    return EX, EZ
def graph(EX, EZ, n):
    N = n + len(EX) + len(EZ); adj = [[] for _ in range(N)]; col = [0] * n + [1] * len(EX) + [2] * len(EZ)
    for k, w in enumerate(EX + EZ):
        for q in range(n):
            if w >> q & 1: adj[q].append(n + k); adj[n + k].append(q)
    return adj, col
def refine2(adj1, c1, adj2, c2):
    """joint refinement with a shared colour naming; returns (c1, c2) or None if histograms differ"""
    while True:
        s1 = [(c1[v], tuple(sorted(c1[u] for u in adj1[v]))) for v in range(len(adj1))]
        s2 = [(c2[v], tuple(sorted(c2[u] for u in adj2[v]))) for v in range(len(adj2))]
        names = {s: i for i, s in enumerate(sorted(set(s1) | set(s2)))}
        n1 = [names[s] for s in s1]; n2 = [names[s] for s in s2]
        if sorted(n1) != sorted(n2): return None
        if len(set(n1)) == len(set(c1)): return n1, n2
        c1, c2 = n1, n2
def iso(adj1, c1, adj2, c2, nodes=[0]):
    r = refine2(adj1, c1, adj2, c2)
    if r is None: return None
    c1, c2 = r
    cells = {}
    for v, c in enumerate(c1): cells.setdefault(c, []).append(v)
    big = [c for c, vs in cells.items() if len(vs) > 1]
    if not big:
        inv = {c: v for v, c in enumerate(c2)}
        return [inv[c1[v]] for v in range(len(c1))]
    c = min(big, key=lambda c: len(cells[c])); v = cells[c][0]
    new = max(max(c1), max(c2)) + 1
    for w in [u for u in range(len(c2)) if c2[u] == c]:
        nodes[0] += 1
        d1 = list(c1); d2 = list(c2); d1[v] = new; d2[w] = new
        m = iso(adj1, d1, adj2, d2)
        if m is not None: return m
    return None
def verify(pi, A, B, n, swap):
    HXa, HZa = A; HXb, HZb = B
    if swap: HXb, HZb = HZb, HXb
    mp = lambda w: sum(1 << pi[q] for q in range(n) if w >> q & 1)
    ok = True
    for Ha, Hb in ((HXa, HXb), (HZa, HZb)):
        ia = ech([mp(w) for w in Ha]); b = ech(Hb)
        ok &= len(ia) == len(b) and all(red(b, w) == 0 for w in ia.values())
    return ok
if __name__ == "__main__":
    pa, pb = sys.argv[1], sys.argv[2]
    HXa, HZa, n = load(pa); HXb, HZb, n2 = load(pb); assert n == n2
    EXa, EZa = canon(HXa, HZa, n); EXb, EZb = canon(HXb, HZb, n)
    print("A: |E_X| %d |E_Z| %d   B: |E_X| %d |E_Z| %d" % (len(EXa), len(EZa), len(EXb), len(EZb)))
    found = False
    for swap in (False, True):
        ga = graph(EXa, EZa, n); gb = graph(EZb, EXb, n) if swap else graph(EXb, EZb, n)
        m = iso(ga[0], ga[1], gb[0], gb[1]) if (len(EXa), len(EZa)) == ((len(EZb), len(EXb)) if swap else (len(EXb), len(EZb))) else None
        if m is None:
            print("sector swap %s: no isomorphism" % swap); continue
        pi = m[:n]; assert sorted(pi) == list(range(n))
        ok = verify(pi, (HXa, HZa), (HXb, HZb), n, swap)
        print("sector swap %s: permutation found, %s" % (swap, "VERIFIED (maps S_X, S_Z of A onto those of B)" if ok else "FAILED verification"))
        print("  pi =", pi)
        found |= ok
    print("RESULT:", "EQUIVALENT up to qubit permutation" if found else "NOT equivalent (no permutation found by exhaustive refinement search)")
