#!/usr/bin/env python3
"""C21 |><|_4 C3 filter (PHYS-0001 M3 Path 2).

G = C21 semidirect C3, r=4 (order 3 mod 21); |G|=63, n=126, bar k>=19.
q=21 is COMPOSITE, so the Frobenius/Wedderburn machinery of
filter-mersenne.py does not apply (no prime-order cyclotomic blocks,
no prime maximal-subgroup test). This script is fully direct:
  * group as a general cyclic-by-cyclic semidirect product
  * generation by exact BFS subgroup closure
  * single-trinomial nullity by direct full-matrix binary rank
  * pair search by full H_X/H_Z ranks with the proven pruning bound
    k <= 2*min(nu(a), nu(b)) (rank(H_X), rank(H_Z) >= N - min(nu(a),nu(b)))
  * distance sieve (exact weights 1..4, both sectors) on max-k pairs
Self-test: the same code path on C7 |><|_2 C3 must reproduce the known
Mersenne result (generating=168, max nu=6, max k=6).
Stdlib only. Deterministic, seed 20261130.
"""
import importlib.util
import random

spec = importlib.util.spec_from_file_location(
    "filter_mersenne", "/home/hatch/workspace/phys-0001-m3-path2/filter-mersenne.py")
fm = importlib.util.module_from_spec(spec)
spec.loader.exec_module(fm)
gf2_rank = fm.gf2_rank


class SemidirectGroup:
    """G = C_n |><|_r C_m, elements (x, y), x in Z_n, y in Z_m.
    (x1,y1)(x2,y2) = (x1 + x2*r^y1 mod n, y1+y2 mod m).
    Element index: y*n + x. Identity = 0."""

    def __init__(self, n, m, r):
        self.n, self.m, self.r = n, m, r
        self.N = n * m
        assert pow(r, m, n) == 1, "r must have order dividing m mod n"
        self.mul = [[0] * self.N for _ in range(self.N)]
        for y1 in range(m):
            rp = pow(r, y1, n)
            for x1 in range(n):
                i = y1 * n + x1
                row = self.mul[i]
                for y2 in range(m):
                    y = (y1 + y2) % m
                    base = y * n
                    for x2 in range(n):
                        row[y2 * n + x2] = base + (x1 + x2 * rp) % n
        rinv = pow(r, -1, n)
        self.inv = [0] * self.N
        for y in range(m):
            for x in range(n):
                xi = (-x * pow(rinv, y, n)) % n
                self.inv[y * n + x] = ((-y) % m) * n + xi
        for g in range(self.N):
            assert self.mul[g][self.inv[g]] == 0
            assert self.mul[self.inv[g]][g] == 0

    def xy(self, g):
        return g % self.n, g // self.n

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

    def rank_L_nullity(self, u, v):
        iu, iv = self.inv[u], self.inv[v]
        mul = self.mul
        rows = []
        for g in range(self.N):
            rows.append((1 << g) | (1 << mul[iu][g]) | (1 << mul[iv][g]))
        return self.N - gf2_rank(rows)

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


def run_direct(n, m, r, rng, label, exp_gen=None, exp_nu=None, exp_k=None):
    G = SemidirectGroup(n, m, r)
    N = G.N
    nn = 2 * N
    kmin = (3 * nn + 19) // 20  # ceil(0.15*n)
    print("=" * 70)
    print("FAMILY: %s  |G|=%d  n=%d  15%% bar: k>=%d" % (label, N, nn, kmin))
    gen = []
    for u in range(1, N):
        for v in range(u + 1, N):
            if G.generates_bfs(u, v):
                gen.append((u, v))
    from math import comb
    print("  total unordered pairs C(%d,2) = %d; generating = %d"
          % (N - 1, comb(N - 1, 2), len(gen)))
    if exp_gen is not None:
        assert len(gen) == exp_gen, (len(gen), exp_gen)
        print("  generating count matches expected %d" % exp_gen)
    # nullities (direct rank, every generating trinomial)
    nu = {}
    nu_hist = {}
    for (u, v) in gen:
        d = G.rank_L_nullity(u, v)
        nu[(u, v)] = d
        nu_hist[d] = nu_hist.get(d, 0) + 1
    print("  nullity histogram (nu: count): %s" % dict(sorted(nu_hist.items())))
    print("  max single-trinomial nullity: %d" % max(nu_hist))
    if exp_nu is not None:
        assert max(nu_hist) == exp_nu, (max(nu_hist), exp_nu)
    # empirical pruning-rule check on random pairs: k <= 2*min(nu(a),nu(b))
    bad_prune = 0
    for _ in range(200):
        a = rng.choice(gen)
        b = rng.choice(gen)
        kf = G.k_full(a[0], a[1], b[0], b[1])
        if kf > 2 * min(nu[a], nu[b]):
            bad_prune += 1
    print("  pruning-rule check (200 random pairs): %d violations" % bad_prune)
    assert bad_prune == 0
    # CSS orthogonality spot check: H_X * H_Z^T == 0 on 20 random pairs
    for _ in range(20):
        a = rng.choice(gen)
        b = rng.choice(gen)
        hx = G.hx_rows(a[0], a[1], b[0], b[1])
        hz = G.hz_rows(a[0], a[1], b[0], b[1])
        for rowx in hx:
            for rowz in hz:
                assert bin(rowx & rowz).count("1") % 2 == 0
    print("  CSS orthogonality spot check (20 pairs): PASS")
    # pair search with pruning: class-pairs in decreasing bound order
    by_nu = {}
    for t, d in nu.items():
        by_nu.setdefault(d, []).append(t)
    nu_vals = sorted(by_nu, reverse=True)
    class_pairs = []
    for i1, n1 in enumerate(nu_vals):
        for n2 in nu_vals[i1:]:
            class_pairs.append((2 * min(n1, n2), n1, n2))
    class_pairs.sort(reverse=True)
    best = -1
    best_pairs = []
    checked = 0
    for (bound, n1, n2) in class_pairs:
        if bound <= best:
            break
        A = by_nu[n1]
        B = by_nu[n2]
        if n1 == n2:
            pairs = [(A[i], A[j]) for i in range(len(A))
                     for j in range(i, len(A))]
        else:
            pairs = [(a, b) for a in A for b in B]
        for (a, b) in pairs:
            kf = G.k_full(a[0], a[1], b[0], b[1])
            checked += 1
            if kf > best:
                best = kf
                best_pairs = [(a, b)]
            elif kf == best:
                best_pairs.append((a, b))
    print("  pair search: %d full-rank pair checks; max k = %d (rate %.2f%%)"
          % (checked, best, 100.0 * best / nn))
    print("  unordered pairs achieving max k: %d" % len(best_pairs))
    print("  15%% bar (k>=%d) reached: %s" % (kmin, best >= kmin))
    if exp_k is not None:
        assert best == exp_k, (best, exp_k)
        print("  max k matches expected %d" % exp_k)
    return {"G": G, "gen": gen, "nu": nu, "nu_hist": nu_hist,
            "maxk": best, "best_pairs": best_pairs, "n": nn, "kmin": kmin}


def main():
    rng = random.Random(20261130)
    # --- self-test on the known Mersenne case C7 |><|_2 C3
    print("SELF-TEST: C7 |><|_2 C3 (expect generating=168, max nu=6, max k=6)")
    run_direct(7, 3, 2, rng, "C7 |><|_2 C3", exp_gen=168, exp_nu=6, exp_k=6)
    print("SELF-TEST PASSED")
    # --- target: C21 |><|_4 C3
    res = run_direct(21, 3, 4, rng, "C21 |><|_4 C3")
    print("=" * 70)
    print("DISTANCE SIEVES (C21, max-k pairs)")
    G = res["G"]
    pairs = res["best_pairs"]
    if len(pairs) > 2000:
        pairs = rng.sample(pairs, 2000)
        print("  sampled 2000 of %d max-k pairs" % len(res["best_pairs"]))
    dist = {}
    for (a, b) in pairs:
        wx, wz = fm.sector_distances(G, a, b)
        dist[(wx, wz)] = dist.get((wx, wz), 0) + 1
        kf = G.k_full(a[0], a[1], b[0], b[1])
        assert kf == res["maxk"]
    print("C21: %d max-k pairs sieved, (d_X,d_Z) dist %s" % (len(pairs), dist))
    print("=" * 70)
    print("HEADLINE")
    print("C21: generating=%d; max nu=%d; max k=%d; rate=%.2f%%; 15%% reached: %s"
          % (len(res["gen"]), max(res["nu_hist"]), res["maxk"],
             100.0 * res["maxk"] / res["n"], res["maxk"] >= res["kmin"]))
    print("DONE")


if __name__ == "__main__":
    main()
