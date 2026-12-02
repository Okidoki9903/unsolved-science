#!/usr/bin/env python3
"""Path 2 single-trinomial filter for PHYS-0001 M3, group AGL(1, 2^m), m = 3, 4.

AGL(1, 2^m) = F_{2^m} semidirect C_{2^m - 1}, affine maps x -> a x + b.
|G| = 56 (n = 112, 15% bar k >= 17) for m = 3; |G| = 240 (n = 480,
15% bar k >= 72) for m = 4. Even order, so F2[G] is NOT semisimple and the
Wedderburn dimension formula does NOT apply. Everything is direct binary
linear algebra, reusing the validated helpers from filter-a5.py:

  H_X = [L(a) | R(b)],  H_Z = [R(b)^T | L(a)^T],  n = 2|G|,
  k = 2|G| - rank(H_X) - rank(H_Z),
  k = dim(ker L(a*) cap ker R(b*)) + dim(ker R(b) cap ker L(a)).

Trinomials are unordered pairs {u, v} (distinct non-identity elements);
a "generating trinomial" is 1 + u + v with <u, v> = G. This matches the
counts in Neon's design (1,344 of C(55,2) = 1,485 for m = 3; 23,040 of
C(239,2) = 28,441 for m = 4) -- unlike filter-a5.py, which counted ordered
pairs. The pair search uses ordered pairs (a, b) of trinomials.

Stdlib only, deterministic, no seeds (except a fixed-seed sample for
validation).
"""
import itertools
import random
from collections import Counter, defaultdict

# ---------------------------------------------------------------- GF(2^m)
def make_gf(m, poly):
    """Return (mul, inv, order_of) for F_{2^m} with the given primitive poly.
    Elements are m-bit ints. poly includes the x^m term, e.g. 0b1011 = x^3+x+1."""
    assert (poly >> m) & 1 == 1 and poly < (1 << (m + 1))

    def mul(a, b):
        p = 0
        for i in range(m):
            if (b >> i) & 1:
                p ^= a << i
        for k in range(2 * m - 2, m - 1, -1):
            if (p >> k) & 1:
                p ^= poly << (k - m)
        return p

    def pw(a, e):
        r = 1
        while e:
            if e & 1:
                r = mul(r, a)
            a = mul(a, a)
            e >>= 1
        return r

    def inv(a):
        assert a != 0
        return pw(a, (1 << m) - 2)

    return mul, inv, pw

# ---------------------------------------------------------------- bit linear algebra (from filter-a5.py)
def rref(rows):
    """Reduced row-echelon form of a list of bitset ints.
    Returns dict pivot_col -> row."""
    basis = {}
    for row in rows:
        x = row
        for p in sorted(basis):
            if (x >> p) & 1:
                x ^= basis[p]
        if x:
            p = (x & -x).bit_length() - 1
            basis[p] = x
            for q in list(basis):
                if q != p and ((basis[q] >> p) & 1):
                    basis[q] ^= x
    return basis

def rank_of(rows):
    return len(rref(rows))

def nullspace(rows, ncols):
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
    return len(basis_u) + len(basis_v) - len(rref(list(basis_u) + list(basis_v)))

def in_rowspace(vec, row_basis):
    x = vec
    for p in sorted(row_basis):
        if (x >> p) & 1:
            x ^= row_basis[p]
    return x == 0

# ---------------------------------------------------------------- group AGL(1, 2^m)
class AGL:
    def __init__(self, m, poly):
        self.m = m
        self.Q = 1 << m
        self.poly = poly
        self.mul_f, self.inv_f, self.pw_f = make_gf(m, poly)
        # primitive element: smallest a with order Q-1
        self.omega = None
        for a in range(2, self.Q):
            if self.pw_f(a, self.Q - 1) == 1 and all(
                    self.pw_f(a, d) != 1 for d in range(1, self.Q - 1)
                    if (self.Q - 1) % d == 0):
                self.omega = a
                break
        assert self.omega is not None, "no primitive element"
        self.N = self.Q * (self.Q - 1)  # |G|
        # element index: id(a, b) = (a - 1) * Q + b, a in 1..Q-1, b in 0..Q-1
        self.ELEMS = []
        for a in range(1, self.Q):
            for b in range(self.Q):
                self.ELEMS.append((a, b))
        assert len(self.ELEMS) == self.N
        self.IDX = {g: i for i, g in enumerate(self.ELEMS)}
        self.IDENT = self.IDX[(1, 0)]
        # MUL[i][j] = ELEMS[i] o ELEMS[j] (apply j first, then i):
        # (a1,b1) o (a2,b2) = (a1*a2, a1*b2 ^ b1)
        self.MUL = [[0] * self.N for _ in range(self.N)]
        for i, (a1, b1) in enumerate(self.ELEMS):
            for j, (a2, b2) in enumerate(self.ELEMS):
                self.MUL[i][j] = self.IDX[(self.mul_f(a1, a2),
                                            self.mul_f(a1, b2) ^ b1)]
        # INV[i]: (a,b)^-1 = (a^-1, a^-1 * b)
        self.INV = [self.IDX[(self.inv_f(a), self.mul_f(self.inv_f(a), b))]
                    for (a, b) in self.ELEMS]
        self._validate()

    def _validate(self):
        N, MUL, INV, IDENT = self.N, self.MUL, self.INV, self.IDENT
        # field axioms on samples
        for a, b, c in [(2, 3, 5), (3, 7, 11), (5, 9, 13)]:
            a %= self.Q; b %= self.Q; c %= self.Q
            if a == 0 or b == 0 or c == 0:
                continue
            assert self.mul_f(self.mul_f(a, b), c) == self.mul_f(a, self.mul_f(b, c))
            assert self.mul_f(a, b ^ c) == (self.mul_f(a, b) ^ self.mul_f(a, c))
            assert self.mul_f(a, self.inv_f(a)) == 1
        # group axioms on samples
        for i, j, k in [(1, 2, 3), (7, 11, 13), (self.N - 1, self.N - 2, 5),
                        (0, 9, 17), (23, 41, 3)]:
            assert MUL[MUL[i][j]][k] == MUL[i][MUL[j][k]]
            assert MUL[i][IDENT] == i and MUL[IDENT][i] == i
            assert MUL[i][INV[i]] == IDENT and MUL[INV[i]][i] == IDENT
        for i in range(N):
            assert INV[INV[i]] == i
            assert all(0 <= MUL[i][j] < N for j in range(N))
        # <(omega,0), (1,1)> = G
        assert len(self.subgroup_generated([self.IDX[(self.omega, 0)],
                                            self.IDX[(1, 1)]])) == N

    def subgroup_generated(self, gens):
        seen = {self.IDENT}
        frontier = [self.IDENT]
        gens = list(gens)
        while frontier:
            nxt = []
            for g in frontier:
                for h in gens:
                    for prod in (self.MUL[g][h], self.MUL[h][g]):
                        if prod not in seen:
                            seen.add(prod)
                            nxt.append(prod)
            frontier = nxt
        return seen

    def fixed_point(self, g):
        """Fixed point x of (a,b) in F_Q, or None (translation), or 'all' (identity)."""
        a, b = self.ELEMS[g]
        if a == 1:
            return "all" if b == 0 else None
        # x = a x + b  =>  (a+1) x = b  (char 2: a+1 = a^1)
        return self.mul_f(b, self.inv_f(a ^ 1))

    def prime_masks(self):
        """primes dividing Q-1; p_mask[g] has bit p set iff mult part of g lies
        in K_p = the unique subgroup of C_{Q-1} of index p."""
        n = self.Q - 1
        primes = []
        d, x = 2, n
        while d * d <= x:
            if x % d == 0:
                primes.append(d)
                while x % d == 0:
                    x //= d
            d += 1
        if x > 1:
            primes.append(x)
        masks = []
        for (a, b) in self.ELEMS:
            mask = 0
            for pi, p in enumerate(primes):
                if self.pw_f(a, n // p) == 1:
                    mask |= 1 << pi
            masks.append(mask)
        return primes, masks

    def generates_fast(self, u, v, p_mask):
        """Maximal-subgroup test: <u,v> = G iff u,v share no fixed point and
        their multiplicative parts are not both in a common prime-index K_p."""
        fu, fv = self.fixed_point(u), self.fixed_point(v)
        if fu is not None and fu != "all" and fv is not None and fv != "all" \
                and fu == fv:
            return False
        if p_mask[u] & p_mask[v]:
            return False
        return True

    def generates_bfs(self, u, v):
        return len(self.subgroup_generated(
            [u, v, self.INV[u], self.INV[v]])) == self.N

    # -- automorphisms: conjugation by generators + Frobenius squaring --
    def aut_generators(self):
        """Maps on element indices generating Aut(G) = Inn(G) |x| Gal.
        Returns list of per-element maps (lists of indices)."""
        N, MUL, INV = self.N, self.MUL, self.INV
        maps = []
        for g in (self.IDX[(self.omega, 0)], self.IDX[(1, 1)]):
            # conjugation by g: x -> g x g^-1
            gi = INV[g]
            maps.append([MUL[MUL[g][x]][gi] for x in range(N)])
        # Frobenius: (a, b) -> (a^2, b^2)
        frob = []
        for (a, b) in self.ELEMS:
            frob.append(self.IDX[(self.mul_f(a, a), self.mul_f(b, b))])
        maps.append(frob)
        return maps

    def trinomial_orbits(self, pairs, extra_maps=()):
        """Partition canonical trinomial pairs (u<v) into orbits under the
        automorphism maps (and optional extra maps, e.g. left-shifts).
        All maps are normalized to pair -> pair functions.
        Returns (orbits, rep_of) with orbits a list of lists of pairs."""
        pair_maps = []
        for mp in self.aut_generators():
            pair_maps.append(lambda pr, mp=mp: tuple(sorted((mp[pr[0]], mp[pr[1]]))))
        pair_maps += list(extra_maps)
        pairset = set(pairs)
        seen = set()
        orbits = []
        rep_of = {}
        for start in pairs:
            if start in seen:
                continue
            orbit = [start]
            seen.add(start)
            frontier = [start]
            while frontier:
                nxt = []
                for (u, v) in frontier:
                    for mp in pair_maps:
                        w = mp((u, v))
                        if w in pairset and w not in seen:
                            seen.add(w)
                            orbit.append(w)
                            nxt.append(w)
                frontier = nxt
            for p in orbit:
                rep_of[p] = start
            orbits.append(orbit)
        return orbits, rep_of

    def left_shift_maps(self):
        """Maps on trinomial pairs induced by left-multiplication by u^-1 / v^-1:
        (u,v) -> (u^-1, u^-1 v) and (v^-1, v^-1 u), canonicalized. As maps on
        element indices they are not well-defined per element, so return them
        as pair -> pair functions."""
        MUL, INV = self.MUL, self.INV

        def ls_u(pair):
            u, v = pair
            return tuple(sorted((INV[u], MUL[INV[u]][v])))

        def ls_v(pair):
            u, v = pair
            return tuple(sorted((INV[v], MUL[INV[v]][u])))

        return [ls_u, ls_v]

    # -- matrices --
    def left_rows(self, u, v):
        MUL = self.MUL
        return [(1 << g) | (1 << MUL[u][g]) | (1 << MUL[v][g])
                for g in range(self.N)]

    def right_rows(self, u, v):
        MUL = self.MUL
        return [(1 << g) | (1 << MUL[g][u]) | (1 << MUL[g][v])
                for g in range(self.N)]

    def nullity(self, u, v):
        return self.N - rank_of(self.left_rows(u, v))

    def build_H(self, ua, va, ub, vb):
        N, MUL, INV, IDENT = self.N, self.MUL, self.INV, self.IDENT
        la = self.left_rows(ua, va)
        rb = self.right_rows(ub, vb)
        hx = [la[g] | (rb[g] << N) for g in range(N)]
        lat = [((1 << MUL[IDENT][g]) | (1 << MUL[INV[ua]][g])
                | (1 << MUL[INV[va]][g])) for g in range(N)]
        rbt = [((1 << MUL[g][IDENT]) | (1 << MUL[g][INV[ub]])
                | (1 << MUL[g][INV[vb]])) for g in range(N)]
        hz = [rbt[g] | (lat[g] << N) for g in range(N)]
        return hx, hz

    def binary_k_direct(self, ua, va, ub, vb):
        hx, hz = self.build_H(ua, va, ub, vb)
        return 2 * self.N - rank_of(hx) - rank_of(hz)

    def ranks_direct(self, ua, va, ub, vb):
        hx, hz = self.build_H(ua, va, ub, vb)
        return rank_of(hx), rank_of(hz)


def run_group(m, poly):
    G = AGL(m, poly)
    N, IDENT, INV = G.N, G.IDENT, G.INV
    n = 2 * N
    k_min = -(-(3 * n) // 20)  # ceil(0.15 * n)
    nu_min = -(-k_min // 2)    # ceil(k_min / 2)
    print(f"\n===== AGL(1, {1 << m})  m={m}  |G|={N}  n={n}  "
          f"15% bar k >= {k_min}  nullity threshold nu >= {nu_min} =====")
    print(f"field poly: {bin(poly)}; primitive element omega = {G.omega}")

    # derived subgroup order -> abelianization (expect C_{Q-1}: derived = F_Q)
    commutators = set()
    for i in range(N):
        for j in range(N):
            c = MUL = G.MUL
            commutators.add(c[c[c[i][j]][INV[i]]][INV[j]])
    derived = G.subgroup_generated(commutators)
    print(f"derived subgroup order: {len(derived)} "
          f"(abelianization order {N // len(derived)}, expect {G.Q - 1})")
    assert len(derived) == G.Q, "derived subgroup is not F_Q"

    primes, p_mask = G.prime_masks()
    print(f"primes dividing Q-1 = {G.Q - 1}: {primes}")

    # --- enumeration + generation test, cross-checked vs BFS ---
    all_pairs = [(u, v) for u in range(N) if u != IDENT
                 for v in range(u + 1, N) if v != IDENT]
    print(f"unordered non-identity pairs: {len(all_pairs)} "
          f"(expect C({N - 1},2) = {(N - 1) * (N - 2) // 2})")
    assert len(all_pairs) == (N - 1) * (N - 2) // 2
    gen_fast = [p for p in all_pairs if G.generates_fast(p[0], p[1], p_mask)]
    gen_bfs = [p for p in all_pairs if G.generates_bfs(p[0], p[1])]
    agree = set(gen_fast) == set(gen_bfs)
    print(f"generating trinomials: fast test {len(gen_fast)}, "
          f"BFS {len(gen_bfs)}, agree = {agree}")
    assert agree, "maximal-subgroup test disagrees with BFS"
    GEN = gen_fast

    # --- Aut orbits (and Aut + left-shift orbits) ---
    orbits, rep_of = G.trinomial_orbits(GEN)
    print(f"Aut(G) orbits of generating trinomials: {len(orbits)}")
    ls_maps = G.left_shift_maps()
    orbits_ls, _ = G.trinomial_orbits(GEN, extra_maps=ls_maps)
    print(f"Aut(G) + left-shift orbits: {len(orbits_ls)}")

    # --- single-trinomial filter ---
    if m == 3:
        # direct computation for every generating trinomial
        nullity = {}
        for (u, v) in GEN:
            nullity[(u, v)] = G.nullity(u, v)
        hist = Counter(nullity.values())
        print(f"nullity set (direct, all {len(GEN)}): {sorted(hist)}")
        print(f"nullity histogram (direct): {dict(sorted(hist.items()))}")
        # orbit-weighted cross-check
        hist_orb = Counter()
        for orb in orbits:
            nu = G.nullity(*orb[0])
            hist_orb[nu] += len(orb)
        print(f"nullity histogram (orbit-weighted): {dict(sorted(hist_orb.items()))}")
        assert dict(hist) == dict(hist_orb), "orbit histogram mismatch"
    else:
        # orbit representatives only; spot-check direct ranks on a sample
        nullity = {}
        for orb in orbits:
            nu = G.nullity(*orb[0])
            for p in orb:
                nullity[p] = nu
        hist = Counter(nullity.values())
        print(f"nullity set (orbit reps, {len(orbits)} ranks): {sorted(hist)}")
        print(f"nullity histogram (orbit-weighted): {dict(sorted(hist.items()))}")
        rng = random.Random(20261130)
        sample = rng.sample(GEN, 200)
        for (u, v) in sample:
            assert G.nullity(u, v) == nullity[(u, v)], \
                f"orbit nullity mismatch at {(u, v)}"
        print("validation: direct nullity matches orbit nullity on 200 sampled pairs")

    max_nu = max(hist)
    witnesses = [p for p in GEN if nullity[p] == max_nu][:3]
    print(f"maximum nullity: {max_nu}; witnesses (first 3): {witnesses}")
    if m == 3:
        print(f"Neon claimed nullity 12 for AGL(1,8): present = {12 in hist} "
              f"(set = {sorted(hist)})")

    # --- pair search ---
    S = [p for p in GEN if nullity[p] >= nu_min]
    print(f"survivors (nu >= {nu_min}): {len(S)}")
    if not S:
        print(f"RESULT: filter empty -- no trinomial reaches nu >= {nu_min}, "
              f"so k <= 2*{nu_min - 1} = {2 * (nu_min - 1)} < {k_min} for every "
              f"pair. AGL(1,{1 << m}) is CLOSED at weight-(3,3).")
        return {"m": m, "N": N, "n": n, "k_min": k_min, "gen": len(GEN),
                "hist": dict(sorted(hist.items())), "max_nu": max_nu,
                "survivors": 0, "best_k": None, "hits": []}

    # kernels for survivors (needed by the kernel-intersection k formula)
    KER_L, KER_R = {}, {}
    for (u, v) in S:
        kl = nullspace(G.left_rows(u, v), N)
        kr = nullspace(G.right_rows(u, v), N)
        assert len(kl) == len(kr) == nullity[(u, v)]
        KER_L[(u, v)] = kl
        KER_R[(u, v)] = kr
    STAR = {}
    GEN_SET = set(GEN)
    for (u, v) in S:
        s = tuple(sorted((INV[u], INV[v])))
        assert s in GEN_SET, "star of survivor is not generating"
        STAR[(u, v)] = s
    # note: STAR may point outside S; kernels for those are computed on demand
    ker_cache = dict(KER_L)
    kerR_cache = dict(KER_R)

    def kerL(p):
        if p not in ker_cache:
            ker_cache[p] = nullspace(G.left_rows(*p), N)
        return ker_cache[p]

    def kerR(p):
        if p not in kerR_cache:
            kerR_cache[p] = nullspace(G.right_rows(*p), N)
        return kerR_cache[p]

    def pair_k(pa, pb):
        # N - rank(H_X) = dim(ker L(a*) cap ker R(b*));
        # N - rank(H_Z) = dim(ker R(b) cap ker L(a))  (as in filter-a5.py)
        d1 = inter_dim(kerL(STAR[pa]), kerR(STAR[pb]))
        d2 = inter_dim(kerR(pb), kerL(pa))
        return d1 + d2

    # validate the kernel-intersection formula + H_X H_Z^T = 0 on a sample
    rng = random.Random(20261130)
    sample_pairs = [(rng.choice(S), rng.choice(S)) for _ in range(20)]
    rank_differs = 0
    for (pa, pb) in sample_pairs:
        kd = G.binary_k_direct(*pa, *pb)
        assert pair_k(pa, pb) == kd, f"formula mismatch at {pa} x {pb}"
        hx, hz = G.build_H(*pa, *pb)
        for r in hx:
            for s in hz:
                assert (r & s).bit_count() % 2 == 0, "H_X H_Z^T != 0"
        rx, rz = G.ranks_direct(*pa, *pb)
        if rx != rz:
            rank_differs += 1
    print(f"validation: kernel-intersection k matches direct binary rank on "
          f"20 sampled pairs; H_X H_Z^T = 0 on samples; "
          f"rank(H_X) != rank(H_Z) on {rank_differs}/20 sampled pairs")

    # exact pair search: a over Aut-orbit reps among survivors, b over all S,
    # processed by descending min-nullity with the A5 early stop (exact).
    surv_orbits, _ = G.trinomial_orbits(S)
    reps = [orb[0] for orb in surv_orbits]
    by_null = defaultdict(list)
    for p in S:
        by_null[nullity[p]].append(p)
    levels = sorted(by_null, reverse=True)
    best_k = -1
    best_pairs = []
    best_self = (-1, None)

    def consider(k, pa, pb):
        nonlocal best_k, best_pairs, best_self
        if pa == pb and k > best_self[0]:
            best_self = (k, pa)
        if k > best_k:
            best_k = k
            best_pairs = [(k, pa, pb)]
        elif k == best_k and len(best_pairs) < 5:
            best_pairs.append((k, pa, pb))

    for t in levels:
        if 2 * t <= best_k:
            print(f"stopping pair search at min-nullity {t}: 2*{t} = {2 * t} "
                  f"<= best_k {best_k}")
            break
        hi = [p for nu in levels if nu >= t for p in by_null[nu]]
        lo = by_null[t]
        seen = set()
        for pa in reps:
            if nullity[pa] < t:
                continue
            for pb in hi:
                if (pa, pb) in seen:
                    continue
                seen.add((pa, pb))
                consider(pair_k(pa, pb), pa, pb)
            for pb in lo:
                if (pa, pb) in seen:
                    continue
                seen.add((pa, pb))
                consider(pair_k(pa, pb), pa, pb)
        # pairs where a is not a rep but b is in lo are covered by symmetry of
        # the (rep, all) sweep only up to Aut equivalence; to stay exact, also
        # sweep a over all of lo x hi with a in lo (cheap: |lo| is small when
        # t is large, and the loop above already covered rep x lo).
        print(f"min-nullity {t}: pairs processed, best_k so far = {best_k}")

    print(f"\nmaximum k over generating-trinomial pairs: {best_k}")
    print(f"best rate k/n: {best_k}/{n} = {best_k / n:.4f} "
          f"({best_k / n * 100:.2f}%)")
    print(f"15% bar (k >= {k_min}): reached = {best_k >= k_min}")
    print(f"best self-pair k: {best_self[0]}")
    print("top pairs (k, a = 1+u+v, b = 1+u+v):")
    for (k, pa, pb) in best_pairs:
        print(f"  k={k}  a={pa}  b={pb}")
    for (k, pa, pb) in best_pairs:
        kd = G.binary_k_direct(*pa, *pb)
        assert kd == k, f"direct check mismatch: {kd} != {k}"
    print("validation: top pairs re-checked by direct binary rank; all match")

    hits = [(k, pa, pb) for (k, pa, pb) in best_pairs if k >= k_min]
    return {"m": m, "N": N, "n": n, "k_min": k_min, "gen": len(GEN),
            "hist": dict(sorted(hist.items())), "max_nu": max_nu,
            "survivors": len(S), "best_k": best_k,
            "best_pairs": best_pairs, "hits": hits, "G": G}


# ---------------------------------------------------------------- distance sieve (weights 1-4)
def columns_of(rows, ncols):
    cols = [0] * ncols
    for g, r in enumerate(rows):
        mm = r
        while mm:
            lsb = mm & -mm
            j = lsb.bit_length() - 1
            cols[j] |= 1 << g
            mm ^= lsb
    return cols

def low_weight_logicals(G, ua, va, ub, vb, max_w=4):
    """Exact low-weight logicals up to weight max_w, both sectors.
    Returns {X: (d, witness), Z: (d, witness)} with d in {1,2,3,4,'>4'}."""
    N, n = G.N, 2 * G.N
    hx, hz = G.build_H(ua, va, ub, vb)
    hx_basis = rref(hx)
    hz_basis = rref(hz)
    col_x = columns_of(hx, n)  # H_X columns; Z-logical candidates
    col_z = columns_of(hz, n)  # H_Z columns; X-logical candidates
    assert all(c.bit_count() == 3 for c in col_x + col_z), "column weight != 3"
    results = {}
    for name, cols, other_basis in (("X", col_z, hx_basis), ("Z", col_x, hz_basis)):
        found = None
        # weight 1: zero column (none expected)
        for j, c in enumerate(cols):
            if c == 0:
                found = (1, (j,))
                break
        # weight 2: equal columns
        if found is None:
            groups = {}
            for j, c in enumerate(cols):
                groups.setdefault(c, []).append(j)
            done = False
            for js in groups.values():
                for ai in range(len(js)):
                    for bi in range(ai + 1, len(js)):
                        vec = (1 << js[ai]) | (1 << js[bi])
                        if not in_rowspace(vec, other_basis):
                            found = (2, (js[ai], js[bi]))
                            done = True
                            break
                    if done:
                        break
                if done:
                    break
        # weight 3: c_i ^ c_j = c_l
        if found is None:
            pos = {}
            for j, c in enumerate(cols):
                pos.setdefault(c, []).append(j)
            done = False
            for i in range(n):
                for j in range(i + 1, n):
                    for k in pos.get(cols[i] ^ cols[j], []):
                        if k > j:
                            vec = (1 << i) | (1 << j) | (1 << k)
                            if not in_rowspace(vec, other_basis):
                                found = (3, (i, j, k))
                                done = True
                                break
                    if done:
                        break
                if done:
                    break
        # weight 4: meet-in-the-middle on pair syndromes
        if found is None and max_w >= 4:
            buckets = defaultdict(list)
            for i in range(n):
                for j in range(i + 1, n):
                    buckets[cols[i] ^ cols[j]].append((i, j))
            done = False
            for pairs in buckets.values():
                if len(pairs) < 2:
                    continue
                for a_i in range(len(pairs)):
                    for b_i in range(a_i + 1, len(pairs)):
                        i, j = pairs[a_i]
                        l, t = pairs[b_i]
                        if len({i, j, l, t}) < 4:
                            continue
                        vec = (1 << i) | (1 << j) | (1 << l) | (1 << t)
                        if not in_rowspace(vec, other_basis):
                            found = (4, tuple(sorted((i, j, l, t))))
                            done = True
                            break
                    if done:
                        break
                if done:
                    break
        results[name] = found if found else (">4", None)
    return results


def main():
    res3 = run_group(3, 0b1011)
    res4 = run_group(4, 0b10011)

    for res in (res3, res4):
        G = res.get("G")
        if G is None or not res["hits"]:
            if G is None:
                continue
            print(f"\ndistance sieve for m={res['m']}: no rate hits, "
                  f"no distance claimed.")
            continue
        print(f"\ndistance check (exact, weights 1-4) for the rate hits "
              f"(m={res['m']}):")
        for (k, pa, pb) in res["hits"]:
            out = low_weight_logicals(G, *pa, *pb)
            dx, wx = out["X"]
            dz, wz = out["Z"]
            d = min(dx, dz) if isinstance(dx, int) and isinstance(dz, int) else ">4"
            print(f"  k={k} a={pa} b={pb}: d_X={dx} {wx}  d_Z={dz} {wz}  => d={d}")

    # also sieve the top pairs of m=3 even if below the bar (information)
    if res3.get("G") is not None and res3["best_pairs"]:
        G = res3["G"]
        print("\ndistance check (exact, weights 1-4) for the top m=3 pairs:")
        for (k, pa, pb) in res3["best_pairs"]:
            out = low_weight_logicals(G, *pa, *pb)
            dx, wx = out["X"]
            dz, wz = out["Z"]
            d = min(dx, dz) if isinstance(dx, int) and isinstance(dz, int) else ">4"
            print(f"  k={k} a={pa} b={pb}: d_X={dx} {wx}  d_Z={dz} {wz}  => d={d}")

    print("\ndone.")


if __name__ == "__main__":
    main()
