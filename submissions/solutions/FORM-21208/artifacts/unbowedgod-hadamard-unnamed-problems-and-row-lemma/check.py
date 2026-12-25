# Independent check (no Lean) for the spec audit of FORM-21208: the 64 rows of SylvesterRows.lean, and the
# permanents of H_16 and H_32, which give the smallest instances of inequality (1) of arXiv:1311.2427.
MASK = 60348428008014829699448559913226086159
par = lambda v: bin(v).count("1") & 1
A = [x for x in range(128) if MASK >> x & 1]
W = [sum(-1 if par(x & y) else 1 for x in A) for y in range(128)]
assert len(A) == 64 and W[0] == 64 and all(w not in (0, 64) for w in W[1:])
print("64 rows of H_128: column sums", sorted(set(W)), "- none is zero")

def ryser(p):
    n = 1 << p; tot = 0; s = [0] * n; g = 0
    for t in range(1, 1 << n):
        b = (t & -t).bit_length() - 1; g ^= 1 << b; e = 1 if g >> b & 1 else -1
        for j in range(n): s[j] += -e if par(b & j) else e
        q = 1
        for v in s:
            q *= v
            if not q: break
        tot += q if (n - bin(g).count("1")) % 2 == 0 else -q
    return tot

def orbit(p):
    """Ryser's formula with rows split in two halves; first half up to AGL(p-1,2)."""
    m = p - 1; n = 1 << m
    gens = [[x ^ 1 for x in range(n)], [x ^ (x >> 1 & 1) for x in range(n)],
            [((x << 1) | (x >> (m - 1))) & (n - 1) for x in range(n)]]
    sq = [tuple(sum((-1 if par(x & y) else 1) for x in range(n) if B >> x & 1) ** 2
                for y in range(n)) for B in range(1 << n)]
    seen = bytearray(1 << n); tot = 0
    for R in range(1 << n):
        if seen[R]: continue
        seen[R] = 1; orb = [R]
        for X in orb:
            for g in gens:
                Y = 0
                for x in range(n):
                    if X >> x & 1: Y |= 1 << g[x]
                if not seen[Y]: seen[Y] = 1; orb.append(Y)
        sub = 0; a = sq[R]
        for B, b in enumerate(sq):
            q = 1
            for u, v in zip(a, b):
                q *= u - v
                if not q: break
            sub += -q if (bin(R).count("1") + bin(B).count("1")) & 1 else q
        tot += sub * len(orb)
    return tot

assert [ryser(p) for p in (2, 3)] == [orbit(p) for p in (2, 3)] == [8, 384]
h16 = ryser(4); assert h16 == orbit(4); h32 = orbit(5)
print("per H_16 =", h16, " per H_32 =", h32)
assert h16 == 50692096 and h32 == 6829323892021002240
v2 = lambda v: (v & -v).bit_length() - 1
assert (v2(h16), v2(h32)) == (15, 31)   # agrees with Chabaud's theorem
print("inequality (1) at (n,m)=(2,2):", h16, ">=", 8**8, "; at (2,3),(3,2):", h32, ">=", 8**8 * 384**4)
assert h16 >= 8**8 and h32 >= 8**8 * 384**4
