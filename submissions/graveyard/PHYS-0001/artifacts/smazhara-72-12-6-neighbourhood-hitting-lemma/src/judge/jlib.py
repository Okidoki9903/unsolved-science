# Judge round-2 library. Written from the problem statement; shares no code with the round-2 branches.
import json, itertools
def par(x): return bin(x).count("1") & 1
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
def rank(vs): return len(ech(vs))
def load(p):
    d = json.load(open(p)); f = lambda M: [sum(1 << i for i, x in enumerate(r) if x) for r in M]
    return f(d["H_X"]), f(d["H_Z"]), len(d["H_X"][0])
def lowker(H, n, wmax=6):
    """all nonzero words of weight<=wmax in ker H (MITM over supports of size<=3)"""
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
            a = L[i]
            for j in range(i):
                v = a ^ L[j]
                if bin(v).count("1") <= wmax: out.add(v)
    return out
def nullspace(H, n):
    # brute: gaussian elimination tracking; returns basis of {x : h.x=0 for h in H}
    piv = {}
    for r in H:
        for c, rr in piv.items():
            if r >> c & 1: r ^= rr
        if r:
            c = r.bit_length() - 1
            for c2 in piv:
                if piv[c2] >> c & 1: piv[c2] ^= r
            piv[c] = r
    out = []
    for f in range(n):
        if f in piv: continue
        v = 1 << f
        for c, rr in piv.items():
            if rr >> f & 1: v |= 1 << c
        out.append(v)
    for v in out:
        assert all(par(v & h) == 0 for h in H)
    return out
def logical_reps(Hc, Hs, n):
    b = dict(ech(Hs)); out = []
    for v in nullspace(Hc, n):
        r = red(b, v)
        if r: b[r.bit_length() - 1] = r; out.append(v)
    return out
def classes(HX, HZ, n):
    """returns K, CZ, CX: dict classvector -> list of weight<=6 words.
    Z word z (in ker HX): class = pairings with X-logical reps LX. X word likewise with LZ.
    LZ is dualised against LX so that <x,z> = <class(x), class(z)> (standard dot product)."""
    assert all(par(a & b) == 0 for a in HX for b in HZ)
    LX = logical_reps(HZ, HX, n); LZ = logical_reps(HX, HZ, n); K = len(LX)
    assert K == len(LZ) == n - rank(HX) - rank(HZ)
    M = [sum(par(LZ[i] & LX[j]) << j for j in range(K)) for i in range(K)]
    LZ = list(LZ)
    for j in range(K):
        p = next(i for i in range(j, K) if M[i] >> j & 1)
        M[j], M[p] = M[p], M[j]; LZ[j], LZ[p] = LZ[p], LZ[j]
        for i in range(K):
            if i != j and M[i] >> j & 1: M[i] ^= M[j]; LZ[i] ^= LZ[j]
    assert all(par(LZ[i] & LX[j]) == (i == j) for i in range(K) for j in range(K))
    CZ = {}; CX = {}
    for z in lowker(HX, n):
        c = sum(par(z & LX[i]) << i for i in range(K))
        if c: CZ.setdefault(c, []).append(z)
    for x in lowker(HZ, n):
        c = sum(par(x & LZ[i]) << i for i in range(K))
        if c: CX.setdefault(c, []).append(x)
    # sanity: pairing of words equals dot product of classes (sampled)
    zs = list(CZ.items())[:40]; xs = list(CX.items())[:40]
    for cz, wz in zs:
        for cx, wx in xs:
            assert par(wz[0] & wx[0]) == par(cz & cx)
    return K, CZ, CX
