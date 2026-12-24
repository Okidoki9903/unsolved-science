#!/usr/bin/env python3
"""Are the twelve [[72,14,6]] payloads equivalent to each other?

For each payload (JSON with H_X, H_Z) this prints
  - n, k, ranks, check weights, qubit degree profile (per sector),
  - the number of weight-<=6 words in ker H_X outside rowspace H_Z (Z-type logical words) by weight,
    and the same with X and Z exchanged; these numbers depend only on the code (the two stabiliser
    spaces), not on the chosen generators, and are invariant under qubit permutations,
  - if pynauty is installed: a canonical form of the Tanner graph (qubits / X checks / Z checks
    coloured), with and without exchanging the two check colours. Equal canonical forms mean the
    payloads are the same code up to a permutation of qubits (and of checks); with the colours
    exchanged, up to a permutation plus the X<->Z swap.
Tanner-graph isomorphism of the given generating sets is sufficient for code equivalence, not
necessary; the invariants are necessary, not sufficient. Pure Python except for the optional pynauty.
"""
import sys, json, itertools, hashlib, collections


def ech(vs):
    b = {}
    for v in vs:
        while v:
            l = v.bit_length() - 1
            if l in b:
                v ^= b[l]
            else:
                b[l] = v
                break
    return b


def red(b, v):
    while v:
        l = v.bit_length() - 1
        if l in b:
            v ^= b[l]
        else:
            return v
    return 0


def lowker(H, n, wmax=6):
    cols = [sum(((H[i] >> j) & 1) << i for i in range(len(H))) for j in range(n)]
    tab = {}
    for w in range(4):
        for c in itertools.combinations(range(n), w):
            s = m = 0
            for j in c:
                s ^= cols[j]
                m |= 1 << j
            tab.setdefault(s, []).append(m)
    out = set()
    for L in tab.values():
        for i in range(len(L)):
            for j in range(i):
                v = L[i] ^ L[j]
                if bin(v).count("1") <= wmax:
                    out.add(v)
    return out


def logical_profile(Hc, Hs, n):
    b = ech(Hs)
    cnt = collections.Counter()
    for v in lowker(Hc, n):
        if red(b, v):
            cnt[bin(v).count("1")] += 1
    return dict(sorted(cnt.items()))


def canon(HX, HZ, n, swap):
    import pynauty
    A, B = (HZ, HX) if swap else (HX, HZ)
    adj = {i: [] for i in range(n + len(A) + len(B))}
    for r, row in enumerate(A):
        adj[n + r] = [j for j in range(n) if row >> j & 1]
    for r, row in enumerate(B):
        adj[n + len(A) + r] = [j for j in range(n) if row >> j & 1]
    g = pynauty.Graph(n + len(A) + len(B), directed=False, adjacency_dict=adj,
                      vertex_coloring=[set(range(n)), set(range(n, n + len(A))), set(range(n + len(A), n + len(A) + len(B)))])
    lab = pynauty.canon_label(g)
    pos = {v: i for i, v in enumerate(lab)}
    edges = sorted((min(pos[a], pos[b]), max(pos[a], pos[b])) for a in adj for b in adj[a])
    return hashlib.sha256(repr(edges).encode()).hexdigest()[:12], pynauty.autgrp(g)[1:3]


try:
    import pynauty  # noqa
    HAVE = True
except Exception:
    HAVE = False
    print("pynauty not available: invariants only")

groups = collections.defaultdict(list)
inv_groups = collections.defaultdict(list)
for p in sys.argv[1:]:
    d = json.load(open(p))
    f = lambda M: [sum(1 << i for i, x in enumerate(r) if x) for r in M]
    HX, HZ, n = f(d["H_X"]), f(d["H_Z"]), len(d["H_X"][0])
    rx, rz = len(ech(HX)), len(ech(HZ))
    degX = tuple(sorted(collections.Counter(sum(r >> j & 1 for r in HX) for j in range(n)).items()))
    degZ = tuple(sorted(collections.Counter(sum(r >> j & 1 for r in HZ) for j in range(n)).items()))
    zl = logical_profile(HX, HZ, n)
    xl = logical_profile(HZ, HX, n)
    name = p.split("/")[-1]
    line = "%s n=%d k=%d rk=%d+%d degX=%s degZ=%s Zlog_words_by_weight=%s Xlog_words_by_weight=%s" % (
        name, n, n - rx - rz, rx, rz, dict(degX), dict(degZ), zl, xl)
    inv_groups[(repr(zl), repr(xl))].append(name)
    if HAVE:
        c0, a0 = canon(HX, HZ, n, False)
        c1, _ = canon(HX, HZ, n, True)
        line += " canon=%s canon_swapped=%s aut_order=%g" % (c0, c1, a0[0] * 10 ** a0[1])
        groups[c0].append(name)
    print(line, flush=True)
print("classes by invariants (Z profile, X profile):", len(inv_groups))
for k, v in inv_groups.items():
    print("  ", k, v)
if HAVE:
    print("classes by Tanner-graph isomorphism (colour-preserving):", len(groups))
    for k, v in groups.items():
        print("  ", k, v)
