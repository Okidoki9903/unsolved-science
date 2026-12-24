# Independent decision procedure for gauge-fixing (shares no code with the search programs).
# For a base CSS code (HX,HZ) with K logical qubits, decide whether some weight<=6-generated CSS code
# containing the base stabilisers has k>=KT and no logical of weight<=6, when (K-KT)//2 <= 2.
import sys, json, itertools, re

def rref(rows):
    piv = {}
    for r in rows:
        for b, v in piv.items():
            if r >> b & 1: r ^= v
        if r:
            b = r.bit_length() - 1
            for k in piv:
                if piv[k] >> b & 1: piv[k] ^= r
            piv[b] = r
    return piv

def rank(rows): return len(rref(rows))

def kernel_basis(H, n):
    # nullspace of H (rows as ints over n bits)
    piv = rref(H)
    pcols = set(piv)
    free = [j for j in range(n) if j not in pcols]
    out = []
    for f in free:
        v = 1 << f
        for b, r in piv.items():
            if r >> f & 1: v |= 1 << b
        out.append(v)
    return out

def lowwords(H, n, wmax=6):
    cols = [sum(((H[i] >> j) & 1) << i for i in range(len(H))) for j in range(n)]
    tab = {}
    for w in range(0, 4):
        for c in itertools.combinations(range(n), w):
            s = 0; m = 0
            for j in c: s ^= cols[j]; m |= 1 << j
            tab.setdefault(s, []).append(m)
    res = set()
    for L in tab.values():
        if len(L) < 2: continue
        for a, b in itertools.combinations(L, 2):
            v = a ^ b
            if v and bin(v).count("1") <= wmax: res.add(v)
    return res

def par(x): return bin(x).count("1") & 1

def logical_complement(Hc, Hs, n):
    # vectors completing rowspace(Hs) to ker(Hc)
    piv = dict(rref(Hs)); out = []
    for v in kernel_basis(Hc, n):
        r = v
        while r:
            b = r.bit_length() - 1
            if b not in piv: break
            r ^= piv[b]
        if r:
            piv[r.bit_length() - 1] = r; out.append(v)
    return out

def classes(words, Lother):
    # class vector of a word = pairings with the other sector's logical representatives
    d = {}
    for w in words:
        c = sum(par(w & l) << i for i, l in enumerate(Lother))
        if c and c not in d: d[c] = w
    return d

def decide(HX, HZ, n, KT, tag):
    for a in HX:
        for b in HZ: assert par(a & b) == 0
    K = n - rank(HX) - rank(HZ)
    LZ = logical_complement(HX, HZ, n)   # Z-type logicals: in ker HX, mod rowspace HZ
    LX = logical_complement(HZ, HX, n)
    assert len(LZ) == K == len(LX)
    WZ = lowwords(HX, n); WX = lowwords(HZ, n)
    CZ = classes(WZ, LX); CX = classes(WX, LZ)
    budget = K - KT; m = budget // 2
    assert m <= 2
    hits = 0; tested = 0
    for (CA, CB, name) in ((CX, CZ, "X-small"), (CZ, CX, "Z-small")):
        ca = list(CA.items()); cb = list(CB.items())
        # orth[i] = bitmask over cb of classes commuting with ca[i]
        orth = [sum((1 ^ par(w & v)) << j for j, (_, v) in enumerate(cb)) for (_, w) in ca]
        orthB = [sum((1 ^ par(w & v)) << i for i, (_, w) in enumerate(ca)) for (_, v) in cb]
        allB = (1 << len(cb)) - 1; allA = (1 << len(ca)) - 1
        seenS = set()
        subsets = [()] + [(i,) for i in range(len(ca))] + list(itertools.combinations(range(len(ca)), 2))
        for S in subsets:
            if len(S) > m: continue
            sv = [ca[i][0] for i in S]
            dS = rank(sv)
            if dS < len(S): continue
            tested += 1
            mask = allB
            for i in S: mask &= orth[i]
            # A_other = span of cb classes in mask; need dim <= budget - dS
            piv = []; dim = 0; ok = True; mm = mask
            basis = {}
            while mm:
                j = (mm & -mm).bit_length() - 1; mm &= mm - 1
                r = cb[j][0]
                while r:
                    b = r.bit_length() - 1
                    if b not in basis: basis[b] = r; dim += 1; break
                    r ^= basis[b]
                if dim > budget - dS: ok = False; break
            if not ok: continue
            # closure back: classes of CA commuting with all of mask
            back = allA; mm = mask
            while mm:
                j = (mm & -mm).bit_length() - 1; mm &= mm - 1
                back &= orthB[j]
            bv = [ca[i][0] for i in range(len(ca)) if back >> i & 1]
            dback = rank(bv)
            # closed pair iff span(back) == span(S)
            if dback == dS and rank(bv + sv) == dS:
                key = (name, tuple(sorted(rref(sv).values())))
                if key in seenS: continue
                seenS.add(key); hits += 1
                print("  HIT", tag, name, "dimSmall", dS, "dimOther", dim, "k", K - dS - dim, flush=True)
    print("RES", tag, "K=%d" % K, "NZ=%d NX=%d" % (len(CZ), len(CX)), "KT=%d m=%d tested=%d hits=%d" % (KT, m, tested, hits), flush=True)
    return hits

def bb(a, b, A, B):
    N = a * b
    def sh(s, g):
        x, y = divmod(g, b); u, v = divmod(s, b)
        return ((x + u) % a) * b + (y + v) % b
    def ng(s):
        u, v = divmod(s, b); return ((-u) % a) * b + (-v) % b
    HX = [sum(1 << sh(s, g) for s in A) | sum(1 << (N + sh(s, g)) for s in B) for g in range(N)]
    HZ = [sum(1 << sh(ng(s), g) for s in B) | sum(1 << (N + sh(ng(s), g)) for s in A) for g in range(N)]
    return HX, HZ, 2 * N

if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "bb":
        for name in sys.argv[2:]:
            mo = re.match(r"Z(\d+)xZ(\d+)_A([\d-]+)_B([\d-]+)", name)
            a, b = int(mo.group(1)), int(mo.group(2))
            A = list(map(int, mo.group(3).split("-"))); B = list(map(int, mo.group(4).split("-")))
            HX, HZ, n = bb(a, b, A, B)
            decide(HX, HZ, n, 12, name)
    elif mode == "control":
        # drop generators from a known d>=7 code so that K rises by 4; the original must come back as a HIT
        d = json.load(open(sys.argv[2])); KT = int(sys.argv[3])
        f = lambda M: [sum(bit << i for i, bit in enumerate(r)) for r in M]
        HX = list(rref(f(d["H_X"])).values()); HZ = list(rref(f(d["H_Z"])).values()); n = len(d["H_X"][0])
        # use original (weight<=6) rows: pick independent subset, then drop 2 from each
        def indep(M):
            piv = {}; keep = []
            for r0 in M:
                r = r0
                while r:
                    bb_ = r.bit_length() - 1
                    if bb_ not in piv: piv[bb_] = r; keep.append(r0); break
                    r ^= piv[bb_]
            return keep
        HX = indep(f(d["H_X"])); HZ = indep(f(d["H_Z"]))
        decide(HX[2:], HZ[2:], n, KT, "control_drop2+2")
