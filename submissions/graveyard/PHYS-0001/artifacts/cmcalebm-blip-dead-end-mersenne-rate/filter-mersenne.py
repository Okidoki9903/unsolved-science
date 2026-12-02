#!/usr/bin/env python3
"""Independent verification of Neon's Mersenne/Frobenius computation for
PHYS-0001 M3 Path 2.

Families (1x1 scalar 2BGA, generating trinomials, check weight <= 6):
  (a) G = C7  |><|_2 C3, |G| = 21,  n = 42
  (b) G = C73 |><|_8 C3, |G| = 219, n = 438
  (c) G = C31 |><|_2 C5, |G| = 155, n = 310

Neon's claims under test (UNVERIFIED until reproduced here):
  generating trinomials: 168 / 21,024 / 11,160
  nullity maxima: 6 / 18 / 30, second class 5 / 11 / 25
  max k: 6 (14.29%) / 12 (2.74%) / 14 (4.52%); 15% NOT reached anywhere
  (a) C7 Class B activates the abelian F4 block -> k = 6, all k=6 pairs d = 2
  (b) C73: 18 = 3*3*(1+1) from TWO of eight M3(F8) blocks (f = 3)
  (c) C31: Class B nu = 2 on one M5(F2) block, k = 14 = 2*(4+1+1+1)

Method: direct binary linear algebra throughout (full matrices). The
Wedderburn block-nullity formula k = 2*sum_i f_i nu_i(a) nu_i(b) is used
only for the pair search, and is cross-checked against full H_X / H_Z
ranks on max-k pairs and random samples. Stdlib only.
"""

import sys
import random
from math import comb

# ---------------------------------------------------------------- GF(2) rank
def gf2_rank(rows):
    """Rank of a list of bitmask rows over F2 (dict-of-pivots elimination)."""
    basis = {}
    r = 0
    for row in rows:
        x = row
        while x:
            p = x.bit_length() - 1
            b = basis.get(p)
            if b is None:
                basis[p] = x
                r += 1
                break
            x ^= b
    return r

# ------------------------------------------------------- GF(2) polynomials
# Polynomials over F2 as ints (bit j = coefficient of t^j).

def pmul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        b >>= 1
    return r

def pmod(a, p):
    dp = p.bit_length() - 1
    while a and a.bit_length() - 1 >= dp:
        a ^= p << (a.bit_length() - 1 - dp)
    return a

def pmulmod(a, b, p):
    return pmod(pmul(a, b), p)

def ppowmod(base, e, p):
    r = 1
    while e:
        if e & 1:
            r = pmulmod(r, base, p)
        base = pmulmod(base, base, p)
        e >>= 1
    return r

def monic_irreds_upto(dmax):
    """All monic irreducible polys over F2 of degree 1..dmax (as ints)."""
    irr = {1: [0b10, 0b11]}
    for d in range(2, dmax + 1):
        lst = []
        for low in range(1, 1 << d, 2):  # odd constant term
            p = (1 << d) | low
            ok = True
            for e in range(1, d // 2 + 1):
                for q in irr[e]:
                    if pmod(p, q) == 0:
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                lst.append(p)
        irr[d] = lst
    return irr

def factor_cyclotomic(q, d, irr):
    """Factor Phi_q(t) = (t^q+1)/(t+1) over F2 into degree-d irreducibles.
    Returns the list of factors; asserts the factorisation is complete."""
    target = (1 << q) | 1  # t^q + 1  (== t^q - 1 in char 2)
    # divide by (t+1) to get Phi_q = t^{q-1} + ... + 1
    quo = 0
    rem = target
    while rem and rem.bit_length() - 1 >= 1:
        s = rem.bit_length() - 2
        quo ^= 1 << s
        rem ^= 0b11 << s
    assert rem == 0, "t^q+1 not divisible by t+1"
    assert pmul(quo, 0b11) == target
    factors = []
    rest = quo
    for f in irr[d]:
        while rest != 1 and pmod(rest, f) == 0:
            factors.append(f)
            # divide rest by f
            new = 0
            r2 = rest
            df = f.bit_length() - 1
            while r2 and r2.bit_length() - 1 >= df:
                s = r2.bit_length() - 1 - df
                new ^= 1 << s
                r2 ^= f << s
            assert r2 == 0
            rest = new
    assert rest == 1, "cyclotomic did not split into degree-%d factors" % d
    assert len(factors) == (q - 1) // d, (len(factors), (q - 1) // d)
    return factors

# ------------------------------------------------------------- Frobenius group
class FrobeniusGroup:
    """G = C_q |><|_r C_m, elements (x, y), x in Z_q, y in Z_m.
    (x1,y1)(x2,y2) = (x1 + x2*r^y1 mod q, y1+y2 mod m).
    Element index: y*q + x. Identity = 0."""

    def __init__(self, q, m, r):
        self.q, self.m, self.r = q, m, r
        self.N = q * m
        assert pow(r, m, q) == 1 and all(pow(r, k, q) != 1 for k in range(1, m)), \
            "r must have order m mod q"
        self.mul = [[0] * self.N for _ in range(self.N)]
        for y1 in range(m):
            rp = pow(r, y1, q)
            for x1 in range(q):
                i = y1 * q + x1
                row = self.mul[i]
                for y2 in range(m):
                    y = (y1 + y2) % m
                    base = y * q
                    for x2 in range(q):
                        row[y2 * q + x2] = base + (x1 + x2 * rp) % q
        rinv = pow(r, -1, q)
        self.inv = [0] * self.N
        for y in range(m):
            for x in range(q):
                xi = (-x * pow(rinv, y, q)) % q
                self.inv[y * q + x] = ((-y) % m) * q + xi
        # sanity: inverses
        for g in range(self.N):
            assert self.mul[g][self.inv[g]] == 0
            assert self.mul[self.inv[g]][g] == 0

    def xy(self, g):
        return g % self.q, g // self.q

    def t_of(self, y):
        """t(y) = (r^y - 1)/(r - 1) mod q; t(0) = 0."""
        if y == 0:
            return 0
        return (pow(self.r, y, self.q) - 1) * pow(self.r - 1, -1, self.q) % self.q

    def generates(self, u, v):
        """Maximal-subgroup test. Proper subgroups of G are C_q and the q
        conjugates of C_m (orders q, m are prime)."""
        q = self.q
        yu, yv = u // q, v // q
        if yu == 0 and yv == 0:
            return False  # both in C_q
        if yu == 0 or yv == 0:
            return True  # the C_q element is in no C_m conjugate
        tu, tv = self.t_of(yu), self.t_of(yv)
        su = (u % q) * pow(tu, -1, q) % q
        sv = (v % q) * pow(tv, -1, q) % q
        return su != sv

    def generates_bfs(self, u, v):
        seen = {0}
        frontier = [0]
        while frontier:
            nxt = []
            for g in frontier:
                for h in (u, v):
                    k = self.mul[g][h]
                    if k not in seen:
                        seen.add(k)
                        nxt.append(k)
            frontier = nxt
        return len(seen) == self.N

    # --- ranks ------------------------------------------------------------
    def rank_L_nullity(self, u, v):
        """nu(1+u+v) = N - rank_F2(L(1+u+v)), direct full-matrix rank."""
        iu, iv = self.inv[u], self.inv[v]
        mul = self.mul
        rows = []
        for g in range(self.N):
            rows.append((1 << g) | (1 << mul[iu][g]) | (1 << mul[iv][g]))
        return self.N - gf2_rank(rows)

    def hx_rows(self, au, av, bu, bv):
        """Rows of H_X = [L(a) | R(b)] as 2N-bit ints."""
        iau, iav = self.inv[au], self.inv[av]
        ibu, ibv = self.inv[bu], self.inv[bv]
        mul = self.mul
        N = self.N
        rows = []
        for g in range(N):
            left = (1 << g) | (1 << mul[iau][g]) | (1 << mul[iav][g])
            right = (1 << g) | (1 << mul[g][ibu]) | (1 << mul[g][ibv])
            rows.append(left | (right << N))
        return rows

    def hz_rows(self, au, av, bu, bv):
        """Rows of H_Z = [R(b)^T | L(a)^T] as 2N-bit ints."""
        mul = self.mul
        N = self.N
        rows = []
        for g in range(N):
            left = (1 << g) | (1 << mul[g][bu]) | (1 << mul[g][bv])
            right = (1 << g) | (1 << mul[au][g]) | (1 << mul[av][g])
            rows.append(left | (right << N))
        return rows

    def k_full(self, au, av, bu, bv):
        """k = 2N - rank(H_X) - rank(H_Z), direct full-matrix ranks."""
        return (2 * self.N - gf2_rank(self.hx_rows(au, av, bu, bv))
                - gf2_rank(self.hz_rows(au, av, bu, bv)))

    def hx_cols(self, au, av, bu, bv):
        """Columns of H_X as N-bit syndrome ints (2N columns)."""
        mul = self.mul
        cols = []
        for j in range(self.N):
            cols.append((1 << j) | (1 << mul[au][j]) | (1 << mul[av][j]))
        for h in range(self.N):
            cols.append((1 << h) | (1 << mul[h][bu]) | (1 << mul[h][bv]))
        return cols

    def hz_cols(self, au, av, bu, bv):
        """Columns of H_Z as N-bit syndrome ints (2N columns).
        Computed by TRANSPOSING hz_rows (rows are authoritative).
        BUGFIX 2026-12-01: the previous direct construction built the
        columns of [R(b)|L(a)] instead of H_Z = [R(b)^T|L(a)^T] (rows
        differed from hz_rows on every row). sector_distances' d_Z was
        unaffected (it uses hx_cols + hz_rows), but d_X was unreliable
        in both directions (spurious and missed X-logicals)."""
        rows = self.hz_rows(au, av, bu, bv)
        cols = [0] * (2 * self.N)
        for g, row in enumerate(rows):
            r = row
            while r:
                lsb = r & -r
                h = lsb.bit_length() - 1
                cols[h] |= (1 << g)
                r ^= lsb
        return cols

    # --- canonical form under Aut(G) --------------------------------------
    def canon_aut(self, u, v):
        """Canonical representative of trinomial 1+u+v under Aut(G).
        Aut(G) = {(x,y) -> (alpha*x + c*t(y), y)}; y-parts are preserved,
        so sort the two terms by (y, x) first."""
        (x1, y1), (x2, y2) = sorted([(u % self.q, u // self.q),
                                    (v % self.q, v // self.q)],
                                   key=lambda p: (p[1], p[0]))
        q = self.q
        if y1 == y2:
            if y1 == 0:
                if x1 != 0:
                    return (y1, y2, 1, x2 * pow(x1, -1, q) % q)
                return (y1, y2, 0, 1)
            d = (x2 - x1) % q
            return (y1, y2, 0, 0) if d == 0 else (y1, y2, 0, 1)
        # y1 < y2
        t1, t2 = self.t_of(y1), self.t_of(y2)
        if y1 == 0:
            return (y1, y2, 1, 0) if x1 != 0 else (y1, y2, 0, 0)
        w = (t2 * x1 - t1 * x2) % q
        return (y1, y2, 0, 0) if w == 0 else (y1, y2, 0, 1)

    def shift_trinomial(self, u, v, which):
        """Left-multiply 1+u+v by u^{-1} (which=0) or v^{-1} (which=1);
        returns the normalized trinomial (u', v') as element indices."""
        g = u if which == 0 else v
        gi = self.inv[g]
        other = v if which == 0 else u
        a = gi
        b = self.mul[gi][other]
        return (a, b) if a < b else (b, a)

# ------------------------------------------------------------ distance sieve
def rref_pivots(rows):
    piv = {}
    for row in rows:
        x = row
        while x:
            p = x.bit_length() - 1
            if p in piv:
                x ^= piv[p]
            else:
                piv[p] = x
                break
    return piv

def in_rowspan(v, piv):
    x = v
    while x:
        p = x.bit_length() - 1
        if p in piv:
            x ^= piv[p]
        else:
            return False
    return True

def sieve(H_cols, S_rows, n):
    """Exact min weight of v in ker(H) \\ rowspan(S), weights 1..4.
    Returns (w, witness_tuple) or (None, None) if no logical of weight <= 4
    (i.e. d >= 5 on this sector)."""
    piv = rref_pivots(S_rows)
    # weight 1: zero column
    for j, c in enumerate(H_cols):
        if c == 0:
            if not in_rowspan(1 << j, piv):
                return 1, (j,)
    # weight 2: equal columns
    by_syn = {}
    for j, c in enumerate(H_cols):
        by_syn.setdefault(c, []).append(j)
    for c, js in by_syn.items():
        for a in range(len(js)):
            for b in range(a + 1, len(js)):
                v = (1 << js[a]) | (1 << js[b])
                if not in_rowspan(v, piv):
                    return 2, (js[a], js[b])
    colmap = by_syn
    # weight 3: c_i ^ c_j = c_l
    for i in range(n):
        ci = H_cols[i]
        for j in range(i + 1, n):
            s = ci ^ H_cols[j]
            for l in colmap.get(s, ()):
                if l > j:
                    v = (1 << i) | (1 << j) | (1 << l)
                    if not in_rowspan(v, piv):
                        return 3, (i, j, l)
    # weight 4: meet-in-the-middle on pair syndromes
    pairmap = {}
    for i in range(n):
        ci = H_cols[i]
        for j in range(i + 1, n):
            pairmap.setdefault(ci ^ H_cols[j], []).append((i, j))
    for s, pairs in pairmap.items():
        for a in range(len(pairs)):
            i, j = pairs[a]
            for b in range(a + 1, len(pairs)):
                l, t = pairs[b]
                if len({i, j, l, t}) < 4:
                    continue
                v = (1 << i) | (1 << j) | (1 << l) | (1 << t)
                if not in_rowspan(v, piv):
                    return 4, (i, j, l, t)
    return None, None

# ------------------------------------------------------------- block nullities
def abelian_nullity(m, y1, y2):
    """Nullity of 1 + s^y1 + s^y2 on F2[C_m] (m x m binary circulant).
    XOR (not OR): repeated terms cancel in characteristic 2, e.g.
    y1 == y2 gives 1 + s + s = 1 (nullity 0), y2 == 0 gives s^y1."""
    rows = []
    for j in range(m):
        rows.append((1 << j) ^ (1 << ((j + y1) % m)) ^ (1 << ((j + y2) % m)))
    return m - gf2_rank(rows)

class BlockData:
    """Wedderburn block data for one family: irreducible factors of Phi_q,
    per-factor sigma tables, and per-trinomial block nullities."""

    def __init__(self, G, d, irr):
        self.G = G
        self.d = d
        self.q, self.m, self.r = G.q, G.m, G.r
        self.f = d // self.m  # fixed-field degree; block is M_m(F_{2^f})
        self.factors = factor_cyclotomic(self.q, d, irr)
        assert len(self.factors) == (self.q - 1) // d
        # per-factor tables: pow_t[x] = t^x mod p; sig[y][j] = sigma^y(t^j)
        self.pow_t = []
        self.sig = []
        for p in self.factors:
            pt = [ppowmod(0b10, x, p) for x in range(self.q)]
            self.pow_t.append(pt)
            # sigma(z) = z(t^r) mod p
            def sigma(z, p=p):
                s = ppowmod(0b10, self.r, p)
                res = 0
                for j in range(z.bit_length() - 1, -1, -1):
                    res = pmulmod(res, s, p)
                    if (z >> j) & 1:
                        res ^= 1
                return res
            sig_y = []
            for y in range(self.m):
                row = []
                for j in range(d):
                    z = 1 << j
                    for _ in range(y):
                        z = sigma(z)
                    row.append(z)
                sig_y.append(row)
            self.sig.append(sig_y)

    def block_nu(self, u, v):
        """nu_i per non-abelian block: F2-nullity c_i of the twisted map
        divided by f. Returns list of nu_i (ints in 0..m)."""
        (x1, y1), (x2, y2) = self.G.xy(u), self.G.xy(v)
        out = []
        for fi, p in enumerate(self.factors):
            pt, sg = self.pow_t[fi], self.sig[fi]
            cols = []
            for j in range(self.d):
                img = 1 << j
                img ^= pmulmod(pt[x1], sg[y1][j], p)
                img ^= pmulmod(pt[x2], sg[y2][j], p)
                cols.append(img)
            c = self.d - gf2_rank(cols)
            assert c % self.f == 0, "block nullity not divisible by f"
            out.append(c // self.f)
        return out

# ------------------------------------------------------------------- driver
def run_family(q, m, r, d, irr, rng):
    G = FrobeniusGroup(q, m, r)
    N = G.N
    n = 2 * N
    kmin = (3 * n + 19) // 20  # ceil(0.15*n)
    print("=" * 70)
    print("FAMILY: C%d |><|_%d C%d   |G|=%d  n=%d  15%% bar: k>=%d"
          % (q, r, m, N, n, kmin))
    print("  ord_q(2) = %d, f = d/m = %d, #non-abelian blocks = %d"
          % (d, d // m, (q - 1) // d))
    # --- enumeration
    gen = []
    for u in range(1, N):
        for v in range(u + 1, N):
            if G.generates(u, v):
                gen.append((u, v))
    total = comb(N - 1, 2)
    print("  total unordered pairs C(%d,2) = %d; generating = %d"
          % (N - 1, total, len(gen)))
    # --- BFS cross-check of the generating test
    if N <= 160:
        bad = [(u, v) for (u, v) in gen if not G.generates_bfs(u, v)]
        bad2 = [(u, v) for u in range(1, N) for v in range(u + 1, N)
                if not G.generates(u, v) and G.generates_bfs(u, v)]
        print("  BFS cross-check (all pairs): %d false-positive, %d false-negative"
              % (len(bad), len(bad2)))
        assert not bad and not bad2
    else:
        sample = rng.sample(gen, 300)
        bad = [(u, v) for (u, v) in sample if not G.generates_bfs(u, v)]
        nongen = [(u, v) for u in range(1, N) for v in range(u + 1, N)
                  if not G.generates(u, v)]
        bad2 = [(u, v) for (u, v) in rng.sample(nongen, 300)
                if G.generates_bfs(u, v)]
        print("  BFS cross-check (300+300 sampled pairs): %d false-positive, "
              "%d false-negative" % (len(bad), len(bad2)))
        assert not bad and not bad2
    # --- orbits under Aut(G) + left-shift
    canon_count = {}
    for (u, v) in gen:
        c = G.canon_aut(u, v)
        canon_count[c] = canon_count.get(c, 0) + 1
    print("  Aut(G)-orbits of generating trinomials: %d" % len(canon_count))
    # union-find over canonical forms via left-shifts
    reps = {}
    for (u, v) in gen:
        reps.setdefault(G.canon_aut(u, v), (u, v))
    parent = {c: c for c in reps}
    def find(c):
        while parent[c] != c:
            parent[c] = parent[parent[c]]
            c = parent[c]
        return c
    for c, (u, v) in reps.items():
        for which in (0, 1):
            a, b = G.shift_trinomial(u, v, which)
            c2 = G.canon_aut(a, b)
            ra, rb = find(c), find(c2)
            if ra != rb:
                parent[ra] = rb
    comp_size = {}
    for c in reps:
        comp_size[find(c)] = comp_size.get(find(c), 0) + canon_count[c]
    print("  combined Aut+left-shift orbits: %d, sizes %s"
          % (len(comp_size), sorted(comp_size.values(), reverse=True)))
    # --- block data + nullities
    bd = BlockData(G, d, irr)
    nu_hist = {}
    nuvec_hist = {}
    nu_direct = {}
    mismatch = 0
    for (u, v) in gen:
        (x1, y1), (x2, y2) = G.xy(u), G.xy(v)
        ab = abelian_nullity(m, y1, y2)
        bnu = bd.block_nu(u, v)
        total_nu = ab + (d // m) * m * sum(bnu)
        nd = G.rank_L_nullity(u, v)
        if total_nu != nd:
            mismatch += 1
        nu_direct[(u, v)] = nd
        nu_hist[nd] = nu_hist.get(nd, 0) + 1
        key = (ab, tuple(bnu))
        nuvec_hist[key] = nuvec_hist.get(key, 0) + 1
    print("  Wedderburn total vs direct rank mismatches: %d / %d"
          % (mismatch, len(gen)))
    assert mismatch == 0
    print("  nullity histogram (nu: count): %s"
          % dict(sorted(nu_hist.items())))
    print("  max single-trinomial nullity: %d" % max(nu_hist))
    print("  nu-vector classes (abelian_nu, block_nu tuple): count")
    for key, cnt in sorted(nuvec_hist.items(), key=lambda kv: -kv[1]):
        print("    %s : %d" % (key, cnt))
    # --- pair search via the block formula
    # k(a,b) = 2 * [ f_ab*nu_ab(a)*nu_ab(b) + sum_i f*nu_i(a)*nu_i(b) ]
    # f_ab = ord_m(2) (2 for m=3, 4 for m=5); abelian nu is 0/1 per block.
    f_ab = 2 if m == 3 else 4
    # rebuild nu-vectors keyed by trinomial (abelian 0/1, block tuple)
    def nuvec(u, v):
        (x1, y1), (x2, y2) = G.xy(u), G.xy(v)
        ab_tot = abelian_nullity(m, y1, y2)
        ab = ab_tot // f_ab
        assert ab * f_ab == ab_tot
        return (ab, tuple(bd.block_nu(u, v)))
    vecs = {}
    for (u, v) in gen:
        vecs[(u, v)] = nuvec(u, v)
    # bucket b's by nu-vector
    buckets = {}
    for t, vec in vecs.items():
        buckets.setdefault(vec, []).append(t)
    def k_formula(va, vb):
        s = f_ab * va[0] * vb[0]
        s += (d // m) * sum(a * b for a, b in zip(va[1], vb[1]))
        return 2 * s
    # Count ordered pairs achieving max k from bucket sizes only.
    # (Materializing the pair list costs 62M entries on C73 -- never do it.)
    vec_counts = {}
    for vec in vecs.values():
        vec_counts[vec] = vec_counts.get(vec, 0) + 1
    maxk = -1
    for va in vec_counts:
        for vb in vec_counts:
            k = k_formula(va, vb)
            if k > maxk:
                maxk = k
    maxpair_count = 0
    for va, ca in vec_counts.items():
        for vb, cb in vec_counts.items():
            if k_formula(va, vb) == maxk:
                maxpair_count += ca * cb

    def aligned_bs(a):
        """All b with k(a,b) == maxk, fetched from nu-vector buckets."""
        va = vecs[a]
        out = []
        for vb, blist in buckets.items():
            if k_formula(va, vb) == maxk:
                out.extend(blist)
        return out
    print("  max k over all ordered pairs (formula): %d  (rate %.2f%%, n=%d)"
          % (maxk, 100.0 * maxk / n, n))
    print("  ordered pairs achieving max k: %d (counted from bucket sizes)"
          % maxpair_count)
    print("  15%% bar (k>=%d) reached: %s" % (kmin, maxk >= kmin))
    # --- verify formula by full rank: all max-k b's for one rep per
    #     nu-vector class + 40 random ordered pairs
    reps_by_vec = {}
    for t, vec in vecs.items():
        reps_by_vec.setdefault(vec, t)
    verify_pairs = set()
    for vec, rep in reps_by_vec.items():
        for b in aligned_bs(rep):
            verify_pairs.add((rep, b))
    rand_pairs = [(rng.choice(gen), rng.choice(gen)) for _ in range(40)]
    bad_formula = 0
    for (a, b) in list(verify_pairs) + rand_pairs:
        kf = k_full_check(G, a, b)
        kc = k_formula(vecs[a], vecs[b])
        if kf != kc:
            bad_formula += 1
            print("    FORMULA MISMATCH pair %s: full=%d formula=%d" % ((a, b), kf, kc))
    print("  formula-vs-full-rank checks: %d pairs, %d mismatches"
          % (len(verify_pairs) + len(rand_pairs), bad_formula))
    assert bad_formula == 0
    # full-rank confirmation of max k on the verified pairs
    full_max = max(k_full_check(G, a, b) for (a, b) in verify_pairs) \
        if verify_pairs else None
    print("  max k confirmed by full H_X/H_Z rank on rep pairs: %s" % full_max)
    return {
        "G": G, "bd": bd, "gen": gen, "nu_direct": nu_direct, "vecs": vecs,
        "buckets": buckets, "k_formula": k_formula, "maxk": maxk,
        "maxpair_count": maxpair_count, "aligned_bs": aligned_bs,
        "nu_hist": nu_hist, "nuvec_hist": nuvec_hist,
        "n": n, "kmin": kmin, "rng": rng,
    }

def k_full_check(G, a, b):
    return G.k_full(a[0], a[1], b[0], b[1])

def sector_distances(G, a, b):
    """(d_X, d_Z) exact up to weight 4; None means >= 5 on that sector."""
    hx_rows = G.hx_rows(a[0], a[1], b[0], b[1])
    hz_rows = G.hz_rows(a[0], a[1], b[0], b[1])
    hx_cols = G.hx_cols(a[0], a[1], b[0], b[1])
    hz_cols = G.hz_cols(a[0], a[1], b[0], b[1])
    n = 2 * G.N
    wz, _ = sieve(hx_cols, hz_rows, n)   # Z-logicals: ker(H_X) mod rowspan(H_Z)
    wx, _ = sieve(hz_cols, hx_rows, n)   # X-logicals: ker(H_Z) mod rowspan(H_X)
    return wx, wz

def main():
    rng = random.Random(20261130)
    irr = monic_irreds_upto(9)
    # (a) C7 |><|_2 C3 : d = ord_7(2) = 3
    ra = run_family(7, 3, 2, 3, irr, rng)
    # (b) C73 |><|_8 C3 : d = ord_73(2) = 9
    rb = run_family(73, 3, 8, 9, irr, rng)
    # (c) C31 |><|_2 C5 : d = ord_31(2) = 5
    rc = run_family(31, 5, 2, 5, irr, rng)

    print("=" * 70)
    print("DISTANCE SIEVES")
    # --- C7: k=6 pairs (Class B rep) and k=4 pairs (each Class A rep)
    G = ra["G"]
    vecs = ra["vecs"]
    # Class B = abelian nu 1; Class A = abelian nu 0
    classB = [t for t in ra["gen"] if vecs[t][0] == 1]
    classA = [t for t in ra["gen"] if vecs[t][0] == 0]
    print("C7: Class A (ab=0) = %d trinomials, Class B (ab=1) = %d"
          % (len(classA), len(classB)))
    # one Class B rep: count aligned b's with k=6, sieve them all
    repB = classB[0]
    k6 = [b for b in classB if ra["k_formula"](vecs[repB], vecs[b]) == 6]
    print("C7: for Class B rep %s, b's with k=6: %d" % (repB, len(k6)))
    d6 = {}
    for b in k6:
        wx, wz = sector_distances(G, repB, b)
        d6[(wx, wz)] = d6.get((wx, wz), 0) + 1
        kf = G.k_full(repB[0], repB[1], b[0], b[1])
        assert kf == 6
    print("C7: k=6 pairs (d_X, d_Z) distribution: %s" % d6)
    # Class A reps: one per combined orbit among Class A; sieve all k=4 b's
    # find distinct combined-orbit reps via canon_aut
    seen_canon = {}
    for t in classA:
        seen_canon.setdefault(G.canon_aut(*t), t)
    print("C7: Class A Aut-orbits: %d" % len(seen_canon))
    d4_total = {}
    for c, repA in sorted(seen_canon.items()):
        k4 = [b for b in classA if ra["k_formula"](vecs[repA], vecs[b]) == 4]
        d4 = {}
        for b in k4:
            wx, wz = sector_distances(G, repA, b)
            d4[(wx, wz)] = d4.get((wx, wz), 0) + 1
        print("C7: Class A rep %s: %d k=4 b's, (d_X,d_Z) dist %s"
              % (repA, len(k4), d4))
        for k_, v_ in d4.items():
            d4_total[k_] = d4_total.get(k_, 0) + v_
    print("C7: k=4 pairs total (d_X, d_Z) distribution over all Class A reps: %s"
          % d4_total)
    # --- C73 / C31: sieve max-k pairs for one rep per nu-vector class
    #     + a random sample of 30 max-k pairs overall
    for name, res in (("C73", rb), ("C31", rc)):
        G = res["G"]
        vecs = res["vecs"]
        reps_by_vec = {}
        for t, vec in vecs.items():
            reps_by_vec.setdefault(vec, t)
        done = set()
        dist = {}
        for vec, rep in reps_by_vec.items():
            # Cap: a full per-rep sieve is 3,942 pairs at n=438 and most
            # pairs need the full weight-4 MITM (~0.56 s each) -- sieve a
            # fixed-seed random sample of 150 aligned b's per rep instead.
            bs_all = res["aligned_bs"](rep)
            if len(bs_all) > 150:
                bs = rng.sample(bs_all, 150)
            else:
                bs = bs_all
            dist_rep = {}
            for b in bs:
                if (rep, b) in done:
                    continue
                done.add((rep, b))
                wx, wz = sector_distances(G, rep, b)
                dist[(wx, wz)] = dist.get((wx, wz), 0) + 1
                dist_rep[(wx, wz)] = dist_rep.get((wx, wz), 0) + 1
                kf = G.k_full(rep[0], rep[1], b[0], b[1])
                assert kf == res["maxk"], (kf, res["maxk"])
            print("%s: rep %s: sieved %d of %d aligned max-k b's, "
                  "(d_X,d_Z) dist %s"
                  % (name, rep, len(bs), len(bs_all), dist_rep))
        print("%s: max-k pairs sieved for one rep per nu-class: %d pairs, "
              "(d_X,d_Z) dist %s" % (name, len(done), dist))
        samp = []
        tries = 0
        while len(samp) < 30 and tries < 300:
            tries += 1
            a = rng.choice(res["gen"])
            cands = res["aligned_bs"](a)
            if cands:
                samp.append((a, rng.choice(cands)))
        dist2 = {}
        for (a, b) in samp:
            wx, wz = sector_distances(G, a, b)
            dist2[(wx, wz)] = dist2.get((wx, wz), 0) + 1
        print("%s: random sample of %d max-k pairs, (d_X,d_Z) dist %s"
              % (name, len(samp), dist2))

    print("=" * 70)
    print("HEADLINE")
    for name, res, claim_k, claim_nu in (
            ("C7", ra, 6, 6), ("C73", rb, 12, 18), ("C31", rc, 14, 30)):
        print("%s: generating=%d (Neon claims %s); max nu=%d (Neon %d); "
              "max k=%d (Neon %d); rate=%.2f%%; 15%% reached: %s"
              % (name, len(res["gen"]),
                 { "C7": 168, "C73": 21024, "C31": 11160 }[name],
                 max(res["nu_hist"]), claim_nu, res["maxk"], claim_k,
                 100.0 * res["maxk"] / res["n"], res["maxk"] >= res["kmin"]))
    print("DONE")

if __name__ == "__main__":
    main()
