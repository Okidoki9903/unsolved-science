#!/usr/bin/env python3
"""Even-order M3 filter (PHYS-0001 M3 Path 2) — reconstruction of the
even_order.py design from even-order-astra-answer.md (the script itself
never arrived as a file).

Groups: G(p,h,t) = <r,s | r^p = s^h = 1, s r s^-1 = r^t>, elements (i,j),
(i,j)(i',j') = (i + t^j i' mod p, j+j' mod h). Encode as i + p*j.
Families:
  * Dihedral D_{2p} = C_p ⋊_{-1} C_2 (h=2, t=-1) — PROVEN closed for
    p>3 (every generating trinomial a unit); p=3 exceptional.
  * Central double cover C_p ⋊_{-1} C_4 (h=4, t=-1) — PROVEN closed
    for p>3; p=3 exceptional.
  * Faithful C_p ⋊ C_4 (h=4, t of exact order 4 mod p) — open beyond
    p=5, 13 (Astra-reported, reproduced here as checks).
Method: fully direct (BFS generation, direct binary rank nullity,
full H_X/H_Z ranks with the proven pruning bound k <= 2*min(nu(a),nu(b))),
plus Astra's generation shortcut cross-checked against BFS on ALL pairs
(shortcut: u,v generate iff at least one s-exponent is odd and uv != vu).
Distance sieve (exact weights 1..4, both sectors) on max-k pairs.
Stdlib only. Deterministic, seed 20261130.
"""
import importlib.util
import random
from math import comb

spec = importlib.util.spec_from_file_location(
    "filter_mersenne", "/home/hatch/workspace/phys-0001-m3-path2/filter-mersenne.py")
fm = importlib.util.module_from_spec(spec)
spec.loader.exec_module(fm)
gf2_rank = fm.gf2_rank


# ------------------------------------------------- bit linear algebra (from filter-psl27.py)
def rref(rows):
    """Reduced row-echelon form of bitset ints; dict pivot_col -> row."""
    basis = {}
    for row in rows:
        x = row
        while x:
            p = (x & -x).bit_length() - 1
            if p in basis:
                x ^= basis[p]
            else:
                basis[p] = x
                break
    for p in sorted(basis, reverse=True):
        row = basis[p]
        for q in sorted(basis):
            if q < p and ((basis[q] >> p) & 1):
                basis[q] ^= row
    return basis


def nullspace(rows, ncols):
    """Basis (list of bitset ints) for the nullspace of the matrix with given rows."""
    piv = rref(rows)
    pivot_cols = set(piv)
    basis = []
    for f in range(ncols):
        if f in pivot_cols:
            continue
        v = 1 << f
        for p, row in piv.items():
            if (row >> f) & 1:
                v |= 1 << p
        basis.append(v)
    return basis


def inter_dim(basis_u, basis_v):
    """dim(U intersect V) = dim U + dim V - dim(U + V)."""
    return len(basis_u) + len(basis_v) - len(rref(list(basis_u) + list(basis_v)))


_INTER_CACHE = {}
_CACHE_HITS = [0]
_CACHE_MISSES = [0]


def inter_dim_cached(u, v):
    key = (u, v)
    hit = _INTER_CACHE.get(key)
    if hit is None:
        _CACHE_MISSES[0] += 1
        hit = inter_dim(list(u), list(v))
        _INTER_CACHE[key] = hit
    else:
        _CACHE_HITS[0] += 1
    return hit


class MetacyclicGroup:
    """G(p,h,t) as above. N = p*h."""

    def __init__(self, p, h, t):
        self.p, self.h, self.t = p, h, t % p
        self.N = p * h
        assert pow(self.t, h, p) == 1, "t^h must be 1 mod p"
        self.mul = [[0] * self.N for _ in range(self.N)]
        for j1 in range(h):
            tp = pow(self.t, j1, p)
            for i1 in range(p):
                idx = i1 + p * j1
                row = self.mul[idx]
                for j2 in range(h):
                    j = (j1 + j2) % h
                    base = p * j
                    for i2 in range(p):
                        row[i2 + p * j2] = base + (i1 + i2 * tp) % p
        tinv = pow(self.t, -1, p)
        self.inv = [0] * self.N
        for j in range(h):
            for i in range(p):
                # (i,j)^{-1} = (-t^{-j} i, -j)
                xi = (-i * pow(tinv, j, p)) % p
                self.inv[i + p * j] = xi + p * ((-j) % h)
        for g in range(self.N):
            assert self.mul[g][self.inv[g]] == 0
            assert self.mul[self.inv[g]][g] == 0

    def ij(self, g):
        return g % self.p, g // self.p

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

    def generates_shortcut(self, u, v):
        """Astra's shortcut: at least one s-exponent odd and uv != vu."""
        _, j1 = self.ij(u)
        _, j2 = self.ij(v)
        if j1 % 2 == 0 and j2 % 2 == 0:
            return False
        return self.mul[u][v] != self.mul[v][u]

    def rank_L_nullity(self, u, v):
        iu, iv = self.inv[u], self.inv[v]
        mul = self.mul
        rows = []
        for g in range(self.N):
            rows.append((1 << g) | (1 << mul[iu][g]) | (1 << mul[iv][g]))
        return self.N - gf2_rank(rows)

    def left_rows(self, u, v):
        """Rows of L(1+u+v), PSL27 convention: row g has bits at g, u*g, v*g."""
        mul = self.mul
        return [(1 << g) | (1 << mul[u][g]) | (1 << mul[v][g])
                for g in range(self.N)]

    def right_rows(self, u, v):
        """Rows of R(1+u+v): row g has bits at g, g*u, g*v."""
        mul = self.mul
        return [(1 << g) | (1 << mul[g][u]) | (1 << mul[g][v])
                for g in range(self.N)]

    def hx_rows(self, au, av, bu, bv):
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
        mul = self.mul
        N = self.N
        rows = []
        for g in range(N):
            left = (1 << g) | (1 << mul[g][bu]) | (1 << mul[g][bv])
            right = (1 << g) | (1 << mul[au][g]) | (1 << mul[av][g])
            rows.append(left | (right << N))
        return rows

    def k_full(self, au, av, bu, bv):
        return (2 * self.N - gf2_rank(self.hx_rows(au, av, bu, bv))
                - gf2_rank(self.hz_rows(au, av, bu, bv)))

    def hx_cols(self, au, av, bu, bv):
        mul = self.mul
        cols = []
        for j in range(self.N):
            cols.append((1 << j) | (1 << mul[au][j]) | (1 << mul[av][j]))
        for h in range(self.N):
            cols.append((1 << h) | (1 << mul[h][bu]) | (1 << mul[h][bv]))
        return cols

    def hz_cols(self, au, av, bu, bv):
        """Columns of H_Z, by transposing hz_rows (rows are authoritative).
        BUGFIX 2026-12-01: the previous direct construction built the
        columns of [R(b)|L(a)] instead of H_Z = [R(b)^T|L(a)^T]."""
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


def run_family(p, h, t, rng, label, exp_gen=None, exp_nu_hist=None,
               exp_maxk=None, sieve_maxk=True):
    G = MetacyclicGroup(p, h, t)
    N = G.N
    nn = 2 * N
    kmin = (3 * nn + 19) // 20
    print("=" * 70)
    print("FAMILY: %s  |G|=%d  n=%d  15%% bar: k>=%d" % (label, N, nn, kmin))
    # generation: BFS (exact) + shortcut cross-check on ALL pairs
    gen = []
    fp = fn = 0
    for u in range(1, N):
        for v in range(u + 1, N):
            b = G.generates_bfs(u, v)
            s = G.generates_shortcut(u, v)
            if b and not s:
                fn += 1
            if s and not b:
                fp += 1
            if b:
                gen.append((u, v))
    print("  total unordered pairs C(%d,2) = %d; generating = %d"
          % (N - 1, comb(N - 1, 2), len(gen)))
    print("  shortcut vs BFS (all pairs): %d false-positive, %d false-negative"
          % (fp, fn))
    assert fp == 0 and fn == 0, "generation shortcut disagrees with BFS"
    if exp_gen is not None:
        assert len(gen) == exp_gen, (len(gen), exp_gen)
    nu = {}
    nu_hist = {}
    for (u, v) in gen:
        d = G.rank_L_nullity(u, v)
        nu[(u, v)] = d
        nu_hist[d] = nu_hist.get(d, 0) + 1
    print("  nullity histogram (nu: count): %s" % dict(sorted(nu_hist.items())))
    print("  max single-trinomial nullity: %d" % (max(nu_hist) if nu_hist else 0))
    if exp_nu_hist is not None:
        assert nu_hist == exp_nu_hist, (nu_hist, exp_nu_hist)
    if not gen:
        print("  no generating trinomials; max k = 0; 15%% reached: False")
        return {"G": G, "gen": gen, "nu": nu, "maxk": 0,
                "best_pairs": [], "n": nn, "kmin": kmin}
    # pruning-rule check on random pairs
    bad_prune = 0
    for _ in range(200):
        a = rng.choice(gen)
        b = rng.choice(gen)
        kf = G.k_full(a[0], a[1], b[0], b[1])
        if kf > 2 * min(nu[a], nu[b]):
            bad_prune += 1
    print("  pruning-rule check (200 random pairs): %d violations" % bad_prune)
    assert bad_prune == 0
    # --- kernel-intersection pair search (filter-psl27.py method) ---
    # KER_L/R per trinomial (PSL27 convention); STAR maps (u,v)->(u^-1,v^-1).
    gen_index = {g: i for i, g in enumerate(gen)}
    KER_L = []
    KER_R = []
    for (u, v) in gen:
        kl = nullspace(G.left_rows(u, v), N)
        kr = nullspace(G.right_rows(u, v), N)
        assert len(kl) == len(kr) == nu[(u, v)], "kernel dim != nullity"
        KER_L.append(tuple(kl))
        KER_R.append(tuple(kr))
    STAR = [gen_index[(a, b) if a < b else (b, a)]
            for (u, v) in gen
            for (a, b) in [(G.inv[u], G.inv[v])]]

    def pair_k(ia, ib):
        d1 = inter_dim_cached(KER_L[STAR[ia]], KER_R[STAR[ib]])
        d2 = inter_dim_cached(KER_R[ib], KER_L[ia])
        return d1 + d2

    # validate the kernel formula against direct full rank (200 random pairs)
    bad_formula = 0
    asym = 0
    for _ in range(200):
        ia = rng.randrange(len(gen))
        ib = rng.randrange(len(gen))
        a, b = gen[ia], gen[ib]
        kf = G.k_full(a[0], a[1], b[0], b[1])
        if pair_k(ia, ib) != kf:
            bad_formula += 1
        if pair_k(ia, ib) != pair_k(ib, ia):
            asym += 1
    print("  kernel-formula validation (200 random pairs): %d mismatches, "
          "%d asymmetric" % (bad_formula, asym))
    assert bad_formula == 0 and asym == 0
    # signature grouping: pair_k depends only on the 4-tuple of kernels
    sigs = {}
    for i, (u, v) in enumerate(gen):
        s = (KER_L[i], KER_R[i], KER_L[STAR[i]], KER_R[STAR[i]])
        sigs.setdefault(s, []).append(i)
    sig_list = list(sigs)
    print("  distinct kernel signatures: %d (from %d generating trinomials)"
          % (len(sig_list), len(gen)))
    best = -1
    best_sig_pairs = []  # (sig_a, sig_b, ordered count)
    # signature pairs in decreasing-bound order (bound = 2*min(nu_a, nu_b));
    # pair_k is symmetric (inversion argument, corroborated by the check
    # above), so unordered signature pairs suffice.
    nu_of = [len(s[0]) for s in sig_list]
    order = sorted(range(len(sig_list)), key=lambda i: -nu_of[i])
    class_pairs = []
    for ii, si in enumerate(order):
        for sj in order[ii:]:
            class_pairs.append((2 * min(nu_of[si], nu_of[sj]), si, sj))
    class_pairs.sort(reverse=True)
    completed_all = True
    for (bound, si, sj) in class_pairs:
        if bound <= best:
            completed_all = False
            break
        sa, sb = sig_list[si], sig_list[sj]
        k = (inter_dim_cached(sa[2], sb[3])
             + inter_dim_cached(sb[1], sa[0]))
        cnt = len(sigs[sa]) * len(sigs[sb])
        if si != sj:
            cnt *= 2  # both directions, k symmetric
        if k > best:
            best = k
            best_sig_pairs = [(sa, sb, cnt)]
        elif k == best:
            best_sig_pairs.append((sa, sb, cnt))
    ordered_max = sum(c for (_, _, c) in best_sig_pairs)
    print("  pair search (kernel signatures): max k = %d (rate %.2f%%); "
          "ordered pairs achieving max k: %d%s"
          % (best, 100.0 * best / nn, ordered_max,
             "" if completed_all else " (lower bound; search stopped early)"))
    print("  inter_dim cache: %d hits, %d misses"
          % (_CACHE_HITS[0], _CACHE_MISSES[0]))
    print("  15%% bar (k>=%d) reached: %s" % (kmin, best >= kmin))
    if exp_maxk is not None:
        assert best == exp_maxk, (best, exp_maxk)
    dist = None
    best_pairs = None
    if best == 0:
        # No logical operators exist at all when k = 0 (proved: full-rank
        # validation + nullity argument), so the distance sieve is vacuous.
        print("  max k = 0: no logical operators exist; distance sieve vacuous")
    elif sieve_maxk and best_sig_pairs:
        # sample up to 2000 actual max-k pairs from the signature groups
        pairs = []
        tries = 0
        while len(pairs) < 2000 and tries < 20000:
            tries += 1
            sa, sb, _ = rng.choice(best_sig_pairs)
            a = gen[rng.choice(sigs[sa])]
            b = gen[rng.choice(sigs[sb])]
            key = (a, b) if a <= b else (b, a)
            if key not in pairs:
                pairs.append(key)
        dist = {}
        for (a, b) in pairs:
            wx, wz = fm.sector_distances(G, a, b)
            dist[(wx, wz)] = dist.get((wx, wz), 0) + 1
        print("  max-k pairs sieved: %d sampled of %d ordered, (d_X,d_Z) dist %s"
              % (len(pairs), ordered_max, dist))
        best_pairs = pairs
    return {"G": G, "gen": gen, "nu": nu, "maxk": best,
            "best_pairs": best_pairs, "n": nn, "kmin": kmin, "dist": dist}


def main():
    rng = random.Random(20261130)
    print("REPRODUCTION CHECKS (Astra's computed table, even-order-astra-answer.md)")
    # p=3 dihedral: 9 generating trinomials, all nu=2, all 81 ordered pairs k=2
    run_family(3, 2, 2, rng, "Dihedral C3 (D6) [repro]",
               exp_gen=9, exp_nu_hist={2: 9}, exp_maxk=2)
    # p=3 double cover: 36 generating, nu {2:18, 4:18}, max k=4, all k=4 d<=4
    r = run_family(3, 4, 2, rng, "Double cover C3 x C4 [repro]",
                   exp_gen=36, exp_nu_hist={2: 18, 4: 18}, exp_maxk=4)
    assert all((d is not None and d[0] is not None and d[0] <= 4
                and d[1] is not None and d[1] <= 4)
               for d in r["dist"]), "p=3 double-cover k=4 pair with d>4"
    print("  p=3 double cover: all max-k pairs have d<=4 on both sectors [repro OK]")
    # p=5 faithful: every pair k=2
    run_family(5, 4, 2, rng, "Faithful C5 x C4 [repro]",
               exp_nu_hist={4: 120}, exp_maxk=2)
    # p=13 faithful: empty single filter (all nu=0)
    run_family(13, 4, 5, rng, "Faithful C13 x C4 [repro]",
               exp_nu_hist={0: 936})
    print("REPRODUCTION CHECKS PASSED")
    print()
    print("PROOF CHECKS (dihedral / double-cover exclusion, p > 3: all nu = 0)")
    for p in (5, 7, 11):
        r = run_family(p, 2, p - 1, rng, "Dihedral D_%d" % (2 * p),
                       sieve_maxk=False)
        assert max(r["nu"].values()) == 0, "dihedral p=%d has a non-unit" % p
        print("  D_%d: all %d generating trinomials are units (nu=0) [proof OK]"
              % (2 * p, len(r["gen"])))
    for p in (5, 7):
        r = run_family(p, 4, p - 1, rng, "Double cover C%d x C4" % p,
                       sieve_maxk=False)
        assert max(r["nu"].values()) == 0, "double cover p=%d has a non-unit" % p
        print("  Double cover C%d: all %d generating trinomials are units (nu=0) [proof OK]"
              % (p, len(r["gen"])))
    print()
    print("FAITHFUL C_p x C_4, p > 13 (open family)")
    for p, t in ((17, 4), (29, 12), (37, 6), (41, 9)):
        assert pow(t, 2, p) == p - 1 and pow(t, 4, p) == 1, "t must have order 4"
        run_family(p, 4, t, rng, "Faithful C%d x C4" % p)
    print("=" * 70)
    print("DONE")


if __name__ == "__main__":
    main()
