#!/usr/bin/env python3
"""verify.py -- re-checks every computational claim made in solution.md.

Interpreter: plain python3 (3.10 or later for int.bit_count; tested with 3.13), standard library
only.  Runtime about 1 minute.

None of the theorems of solution.md depends on this script (their proofs are by hand); the
script is an independent sanity check.  All arithmetic is exact (Python integers used as
bitsets over the set of all edge sets inside N(v)); no floating-point value is used anywhere.

IMPORTANT SCOPE NOTE.  Every graph tested in [1]-[4] already has the structure of Lemma 2.2
(SKKL's structure lemma): v adjacent to all of N(v), G[S] a perfect matching, every vertex of
N(v) with exactly one neighbour in S, all other edges inside N(v).  So these exhaustive checks
cover the reduced search space and rely on Lemma 2.2 (which is proved by hand in solution.md).

Sections:
  [1] Reduced model (good sets, Lemmas 3.1/3.2 of solution.md) for k = 3, 5, 7: exhaustively over
      all graphs H on N(v), there is no H with  C0 and C1 and C2.
  [2] Direct model on the SKKL-structured graphs: for k = 3, 5, 7, EVERY class-size composition
      and EVERY edge set inside N(v), the 2k-vertex graph is tested against the definition of
      k-gamma_t-criticality (all (k-1)-subsets as candidate total dominating sets of G and of every
      G-u).  No solution.  For the normalised composition the bitsets coincide with those of the
      reduced model: Lemma 3.1 and 3.2 exactly, Lemma 3.3 on all graphs.  The number of graphs
      passing the degree filter is compared with the preprint's ss.out.
  [3] Controls of the direct model against the preprint's counts, per composition
      (structsearch.out gives counts per composition type, ss.out totals over all compositions).
  [4] The steps of the proof of Theorem 1 as stand-alone combinatorial lemmas (they do not assume
      C0): (a) explicit per-graph implementation, k = 5, all graphs; (b) bitset implementation,
      k = 3, 5, 7, ALL graphs H and ALL admissible pairs (A1, A2); its counters must equal (a) for
      k = 5; plus a check that the chain of the proof always produces a good set.
  [5] The graphs G_k of Theorem 2 (k = 9, 11, 13): order 2k, Delta = k, delta = 2,
      gamma_t(G_k) = k and gamma_t(G_k - u) = k-1 for every u, by an exact branching search;
      also the explicit witness sets of the hand proof.
"""
import itertools
import sys
import time

T0 = time.time()
FAILS = []


def check(cond, msg):
    if not cond:
        FAILS.append(msg)
        print("  FAIL:", msg, flush=True)
    return cond


def popcount(x):
    return x.bit_count()


# ---------------------------------------------------------------------------------------------
# bitset-over-graphs machinery: a set of graphs H (edge sets on a fixed list of m vertex pairs) is
# a Python integer with bit e set iff the graph with edge-set code e belongs to the set.
# ---------------------------------------------------------------------------------------------
def edge_bitsets(m):
    U = 1 << m
    E = []
    for j in range(m):
        period = 1 << (j + 1)
        unit = ((1 << (1 << j)) - 1) << (1 << j)        # codes whose bit j is set
        R, w = 1, period
        while w < U:
            R |= R << w
            w *= 2
        E.append(unit * R)
    return E, (1 << U) - 1


# ---------------------------------------------------------------------------------------------
# [1] reduced model.  N(v) = [x1, x2, y, z1, w1, z2, w2, ...] (indices 0..k-1)
# pi(x1)=pi(x2)={y}, pi(y)={x1,x2}, pi(z_t)={w_t}, pi(w_t)={z_t}
# ---------------------------------------------------------------------------------------------
def reduced_model(k):
    p = (k - 1) // 2
    n = k
    pi = {0: {2}, 1: {2}, 2: {0, 1}}
    for t in range(p - 1):
        z = 3 + 2 * t
        pi[z] = {z + 1}
        pi[z + 1] = {z}
    return n, pi


def reduced_bitsets(k):
    n, pi = reduced_model(k)
    pairs = list(itertools.combinations(range(n), 2))
    eidx = {pr: j for j, pr in enumerate(pairs)}
    E, FULL = edge_bitsets(len(pairs))

    def e(a, b):
        return E[eidx[(min(a, b), max(a, b))]]

    def closed(A, u):
        if not (pi[u] & A):
            return FULL
        r = 0
        for a in A:
            if a != u:
                r |= e(u, a)
        return r

    good = 0
    for r in range(1, n + 1):
        for A in itertools.combinations(range(n), r):
            A = set(A)
            if {0, 1} <= A:
                continue
            g = FULL
            for u in range(n):
                g &= closed(A, u)
                if not g:
                    break
            good |= g
    C0 = FULL ^ good
    C = []
    for i in (0, 1):
        others = [u for u in range(n) if u not in (i, 2)]
        acc = 0
        for r in range(len(others) + 1):
            for B in itertools.combinations(others, r):
                A = set(B) | {2}
                g = FULL
                for a in A:
                    g &= FULL ^ e(i, a)
                for u in range(n):
                    if u != i:
                        g &= closed(A, u)
                        if not g:
                            break
                acc |= g
        C.append(acc)
    return C0, C[0], C[1], FULL


# ---------------------------------------------------------------------------------------------
# [2]/[3] direct model: order Delta + k, v = 0, N(v) = 1..Delta, S = Delta+1 .. Delta+k-1 with
# matching (Delta+1,Delta+2), ...; comp[i] = number of N(v)-vertices whose S-neighbour is S[i]
# (assigned in increasing order).  Everything is tested against the definition of total domination.
# ---------------------------------------------------------------------------------------------
def compositions(total, parts):
    for c in itertools.product(range(1, total + 1), repeat=parts):
        if sum(c) == total:
            yield c


def comp_type(comp):
    """composition type up to permuting the pairs of S and swapping inside a pair (the
    normalisation of the preprint's structsearch.py)."""
    p = len(comp) // 2
    return tuple(sorted((tuple(sorted(comp[2 * i:2 * i + 2], reverse=True)) for i in range(p)),
                        reverse=True))


def direct_model(k, D, comp, want_avoid=False):
    n = D + k
    N = list(range(1, D + 1))
    S = list(range(D + 1, n))
    cls = {}
    it = iter(N)
    for s, c in zip(S, comp):
        for _ in range(c):
            cls[next(it)] = s
    fixed = [set() for _ in range(n)]

    def add(a, b):
        fixed[a].add(b)
        fixed[b].add(a)
    for x in N:
        add(0, x)
        add(x, cls[x])
    for i in range(0, len(S), 2):
        add(S[i], S[i + 1])
    pairs = list(itertools.combinations(N, 2))
    eidx = {pr: j for j, pr in enumerate(pairs)}
    E, FULL = edge_bitsets(len(pairs))
    cache = {}

    def or_edges(w, ts):
        key = (w, ts)
        r = cache.get(key)
        if r is None:
            r = 0
            for t in ts:
                r |= E[eidx[(min(w, t), max(w, t))]]
            cache[key] = r
        return r

    def dom(X, u):
        """graphs in which X (a subset of V-u) totally dominates G-u (u=None: G)."""
        Xs = set(X)
        XN = tuple(t for t in X if 1 <= t <= D)
        r = FULL
        for w in range(n):
            if w == u or (fixed[w] & Xs):
                continue
            if 1 <= w <= D:
                ts = tuple(t for t in XN if t != w)
                if not ts:
                    return 0
                r &= or_edges(w, ts)
                if not r:
                    return 0
            else:
                return 0
        return r

    V = list(range(n))
    has = 0
    for X in itertools.combinations(V, k - 1):
        has |= dom(X, None)
    noTDS = FULL ^ has                    # gamma_t(G) >= k
    crit = []
    for u in V:                           # gamma_t(G-u) <= k-1
        c = 0
        for X in itertools.combinations([w for w in V if w != u], k - 1):
            c |= dom(X, u)
        crit.append(c)
    # degree condition: every N(v)-vertex has at most D-2 neighbours inside N(v)
    # (S-vertices have degree 1 + class size <= D automatically; all degrees are >= 2)
    degok = FULL
    for x in N:
        Mx = [E[eidx[(min(x, y), max(x, y))]] for y in N if y != x]
        if len(Mx) > D - 2:
            cnt = [FULL] + [0] * len(Mx)
            for Ej in Mx:
                new = [0] * len(cnt)
                for c in range(len(cnt)):
                    if cnt[c]:
                        new[c] |= cnt[c] & (FULL ^ Ej)
                        if c + 1 < len(cnt):
                            new[c + 1] |= cnt[c] & Ej
                cnt = new
            allowed = 0
            for c in range(D - 1):
                allowed |= cnt[c]
            degok &= allowed
    out = {"noTDS": noTDS, "crit": crit, "degok": degok, "FULL": FULL, "cls": cls, "fixed": fixed}
    if want_avoid:
        # for u in N(v): TDS of G-u of size k-1 containing no neighbour of u
        avoid = {}
        for u in N:
            c = 0
            for X in itertools.combinations([w for w in V if w != u], k - 1):
                if any(w in fixed[u] for w in X):
                    continue
                g = dom(X, u)
                for w in X:
                    if 1 <= w <= D and g:
                        g &= FULL ^ E[eidx[(min(u, w), max(u, w))]]
                c |= g
            avoid[u] = c
        out["avoid"] = avoid
    return out


def solutions(res):
    s = res["noTDS"] & res["degok"]
    for c in res["crit"]:
        s &= c
    return s


# ---------------------------------------------------------------------------------------------
# [4a] explicit (per-graph) reduced model
# ---------------------------------------------------------------------------------------------
class RH:
    """graph H on the reduced vertex set, from an edge code."""

    def __init__(self, k, code):
        self.k = k
        self.n, self.pi = reduced_model(k)
        pairs = list(itertools.combinations(range(self.n), 2))
        self.adj = [set() for _ in range(self.n)]
        for j, (a, b) in enumerate(pairs):
            if code >> j & 1:
                self.adj[a].add(b)
                self.adj[b].add(a)
        self.Q = list(range(3, self.n))

    def bar(self, q):
        return q + 1 if (q - 3) % 2 == 0 else q - 1

    def closed(self, A, u):
        return not (self.pi[u] & A) or bool(self.adj[u] & A)

    def good(self, A):
        return bool(A) and not ({0, 1} <= A) and all(self.closed(A, u) for u in range(self.n))

    def fam(self, i):
        """all A_i of Lemma 3.2 for x_i (i = 0 or 1)."""
        others = [u for u in range(self.n) if u not in (i, 2)]
        out = []
        for r in range(len(others) + 1):
            for B in itertools.combinations(others, r):
                A = set(B) | {2}
                if A & self.adj[i]:
                    continue
                if all(self.closed(A, u) for u in range(self.n) if u != i):
                    out.append(frozenset(A))
        return out


STAT_KEYS = ("pairs", "step2_pairs", "step2_fail_points", "step34", "step5", "F")


def step_checks(H, STAT):
    """The steps of the proof of Theorem 1 as implications that do not assume C0."""
    x1, x2, y = 0, 1, 2
    Qs = set(H.Q)
    # (F) if y ~ x_i then {x_i} is good
    for i in (0, 1):
        if y in H.adj[i]:
            STAT["F"] += 1
            check(H.good({i}), "F: {x_i} good when y~x_i")
    F1, F2 = H.fam(0), H.fam(1)
    for A1 in F1:
        # Step 5 as a lemma: q in Q, q ~ x1, qbar has a neighbour in A1+{q}  =>  A1+{q} good
        for q in H.Q:
            if x1 in H.adj[q] and H.adj[H.bar(q)] & (set(A1) | {q}):
                STAT["step5"] += 1
                check(H.good(set(A1) | {q}), "step 5 lemma")
        for A2 in F2:
            STAT["pairs"] += 1
            U = set(A1) | set(A2)
            # Step 1: union closed at every u
            check(all(H.closed(U, u) for u in range(H.n)), "step 1: union closed")
            if x2 in A1 and x1 in A2:
                STAT["step2_pairs"] += 1
                R1, R2 = set(A1) & Qs, set(A2) & Qs
                B, Bp = set(A1) | R2, set(A2) | R1
                fails, failsp = [], []
                for u in range(H.n):
                    if not H.closed(B, u):
                        ok = (u in Qs and H.bar(u) in R2 - R1 and x1 in H.adj[u]
                              and not (H.adj[u] & B))
                        check(ok, "step 2: failure locus of A1 u R2")
                        fails.append(u)
                    if not H.closed(Bp, u):
                        ok = (u in Qs and H.bar(u) in R1 - R2 and x2 in H.adj[u]
                              and not (H.adj[u] & Bp))
                        check(ok, "step 2': failure locus of A2 u R1")
                        failsp.append(u)
                STAT["step2_fail_points"] += len(fails)
                # Steps 3 and 4 as lemmas
                for q in fails:
                    for qp in failsp:
                        STAT["step34"] += 1
                        check(qp != q and qp != H.bar(q), "step 3: different pairs")
                        if H.k == 7 and y not in H.adj[x1]:
                            check(H.bar(q) in H.adj[y], "step 4: y ~ qbar")


# ---------------------------------------------------------------------------------------------
# [4b] the same step lemmas, exhaustively over ALL graphs H at once (bitsets over graphs)
# ---------------------------------------------------------------------------------------------
def step_bitsets(k, C1ref=None, C2ref=None):
    n, pi = reduced_model(k)
    pairs = list(itertools.combinations(range(n), 2))
    eidx = {pr: j for j, pr in enumerate(pairs)}
    E, FULL = edge_bitsets(len(pairs))
    x1, x2, y = 0, 1, 2
    Q = list(range(3, n))
    Qs = frozenset(Q)

    def bar(q):
        return q + 1 if (q - 3) % 2 == 0 else q - 1

    def e(a, b):
        return E[eidx[(min(a, b), max(a, b))]]

    def nb_any(u, A):          # graphs in which u has an H-neighbour in A
        r = 0
        for a in A:
            if a != u:
                r |= e(u, a)
        return r

    def closed(A, u):          # graphs in which A is closed at u
        return FULL if not (pi[u] & A) else nb_any(u, A)

    closedall = {}             # A -> graphs in which A is closed at every u
    for mask in range(1 << n):
        A = frozenset(i for i in range(n) if mask >> i & 1)
        g = FULL
        for u in range(n):
            g &= closed(A, u)
            if not g:
                break
        closedall[A] = g

    def good(A):
        A = frozenset(A)
        return closedall[A] if A and not ({x1, x2} <= A) else 0

    adm = []                   # adm[i][A] = graphs in which A is an admissible A_i (Lemma 3.2)
    for i in (0, 1):
        others = [u for u in range(n) if u not in (i, 2)]
        d = {}
        for r in range(len(others) + 1):
            for B in itertools.combinations(others, r):
                A = frozenset(B) | {y}
                g = FULL
                for a in A:
                    g &= FULL ^ e(i, a)
                for u in range(n):
                    if u != i:
                        g &= closed(A, u)
                d[A] = g
        adm.append(d)
    if C1ref is not None:
        u1 = 0
        for g in adm[0].values():
            u1 |= g
        u2 = 0
        for g in adm[1].values():
            u2 |= g
        check(u1 == C1ref and u2 == C2ref, "[4b] admissible families reproduce C1, C2 (k=%d)" % k)

    ST = {key: 0 for key in STAT_KEYS}
    ST["step4"] = 0          # instances of Step 4 with y not adjacent to x1 (k = 7 only)
    ST["misses_without_step5"] = 0   # negative control (k = 7 only), must be > 0
    ST["chain_fail"] = 0
    # Fact F
    for i in (0, 1):
        c = e(y, i)
        ST["F"] += popcount(c)
        check(c & (FULL ^ good({i})) == 0, "F (bitset) k=%d" % k)
    # Step 5 lemma
    for A1, g1 in adm[0].items():
        for q in Q:
            c = g1 & e(q, x1) & nb_any(bar(q), A1 | {q})
            if c:
                ST["step5"] += popcount(c)
                check(c & (FULL ^ good(A1 | {q})) == 0, "step 5 lemma (bitset) k=%d" % k)
    # pairs (A1, A2)
    for A1, g1 in adm[0].items():
        for A2, g2 in adm[1].items():
            a = g1 & g2
            if not a:
                continue
            ST["pairs"] += popcount(a)
            U = A1 | A2
            # Step 1: A1 u A2 is closed at every u
            check(a & (FULL ^ closedall[U]) == 0, "step 1 (bitset) k=%d" % k)
            if x2 in A1 and x1 in A2:
                ST["step2_pairs"] += popcount(a)
                R1, R2 = A1 & Qs, A2 & Qs
                B, Bp = A1 | R2, A2 | R1
                failB, failBp = {}, {}
                for u in range(n):
                    f = a & (FULL ^ closed(B, u))
                    if f:
                        if u in Qs and bar(u) in (R2 - R1):
                            check(f & (FULL ^ e(u, x1)) == 0 and f & nb_any(u, B) == 0,
                                  "step 2 (bitset) k=%d" % k)
                        else:
                            check(False, "step 2 (bitset): failure outside Q k=%d" % k)
                        ST["step2_fail_points"] += popcount(f)
                        failB[u] = f
                    f = a & (FULL ^ closed(Bp, u))
                    if f:
                        if u in Qs and bar(u) in (R1 - R2):
                            check(f & (FULL ^ e(u, x2)) == 0 and f & nb_any(u, Bp) == 0,
                                  "step 2' (bitset) k=%d" % k)
                        else:
                            check(False, "step 2' (bitset): failure outside Q k=%d" % k)
                        failBp[u] = f
                for q, f in failB.items():
                    for qp, fp in failBp.items():
                        both = f & fp
                        if not both:
                            continue
                        ST["step34"] += popcount(both)
                        check(qp != q and qp != bar(q), "step 3 (bitset) k=%d" % k)
                        if k == 7:
                            nx = both & (FULL ^ e(y, x1))
                            ST["step4"] += popcount(nx)
                            check(nx & (FULL ^ e(y, bar(q))) == 0, "step 4 (bitset) k=%d" % k)
                # the chain of the proof: one of these sets is good
                chain = good(U) | good(B) | good(Bp)
                if k == 7:
                    chain |= good({x1})
                    # negative control: without the sets of Step 5 the chain must leave gaps
                    ST["misses_without_step5"] += popcount(a & (FULL ^ chain))
                    for q in Q:
                        chain |= good(A1 | {q})
            else:
                chain = good(U)   # {x1, x2} is not contained in U
            miss = a & (FULL ^ chain)
            ST["chain_fail"] += popcount(miss)
            check(miss == 0, "proof chain produces a good set (k=%d)" % k)
    return ST


# ---------------------------------------------------------------------------------------------
# [5] exact total domination by branching
# ---------------------------------------------------------------------------------------------
def has_tds_at_most(nb, alive, r):
    """Is there a set D within alive, |D| <= r, totally dominating the graph induced on alive?"""
    def rec(dommask, size):
        und = alive & ~dommask
        if not und:
            return True
        if size == r:
            return False
        best, bestc = None, None
        m = und
        while m:
            low = m & -m
            w = low.bit_length() - 1
            m ^= low
            c = nb[w] & alive
            if best is None or popcount(c) < popcount(bestc):
                best, bestc = w, c
                if popcount(c) <= 1:
                    break
        c = bestc
        while c:
            low = c & -c
            t = low.bit_length() - 1
            c ^= low
            if rec(dommask | (nb[t] & alive), size + 1):
                return True
        return False
    return rec(0, 0)


def gamma_t(nb, alive):
    r = 1
    while not has_tds_at_most(nb, alive, r):
        r += 1
    return r


def build_Gk(k):
    """G_k of Theorem 2 (k odd >= 9).  Returns names, adjacency bitmasks."""
    p = (k - 1) // 2
    names = ["v", "x1", "x2", "y", "a", "a'"]
    for t in range(1, p):
        names += ["z%d" % t, "w%d" % t, "b%d" % t, "b%d'" % t]
    idx = {s: i for i, s in enumerate(names)}
    E = []

    def e(a, b):
        E.append((idx[a], idx[b]))
    for s in ["x1", "x2", "y"] + ["%s%d" % (c, t) for t in range(1, p) for c in "zw"]:
        e("v", s)
    e("a", "a'"); e("a", "x1"); e("a", "x2"); e("a'", "y")
    for t in range(1, p):
        e("b%d" % t, "b%d'" % t); e("b%d" % t, "z%d" % t); e("b%d'" % t, "w%d" % t)
    e("x1", "z1"); e("x1", "w1"); e("x2", "z2"); e("x2", "w2"); e("y", "z3"); e("y", "w3")
    nb = [0] * len(names)
    for a, b in E:
        nb[a] |= 1 << b
        nb[b] |= 1 << a
    return names, idx, nb, E


def tds_check(nb, alive, Tset):
    d = 0
    for t in Tset:
        d |= nb[t]
    return (d & alive) == alive and all(alive >> t & 1 for t in Tset)


# =============================================================================================
def main():
    print("[1] reduced model (good sets), exhaustive over all graphs H on N(v)", flush=True)
    RED = {}
    for k in (3, 5, 7):
        C0, C1, C2, FULL = reduced_bitsets(k)
        RED[k] = (C0, C1, C2)
        print("  k=%d: %d graphs H; |C0|=%d |C1|=%d |C2|=%d |C1&C2|=%d |C0&C1|=%d |C0&C1&C2|=%d"
              % (k, popcount(FULL), popcount(C0), popcount(C1), popcount(C2), popcount(C1 & C2),
                 popcount(C0 & C1), popcount(C0 & C1 & C2)), flush=True)
        check(C0 & C1 & C2 == 0, "reduced model k=%d has a solution" % k)

    print("[2] direct model on SKKL-structured graphs (definition of gamma_t), all compositions, "
          "all edge sets in N(v)", flush=True)
    degok_ss = {3: 8, 5: 3072, 7: 11323704}       # "graphs(deg-ok)" in the preprint's ss.out
    for k in (3, 5, 7):
        degtot = 0
        for comp in compositions(k, k - 1):
            norm = comp[0] == 2
            res = direct_model(k, k, comp, want_avoid=norm)
            sol = solutions(res)
            sol_nodeg = res["noTDS"]
            for c in res["crit"]:
                sol_nodeg &= c
            degtot += popcount(res["degok"])
            print("  k=%d comp=%s: |gamma_t>=k|=%d, critical (with deg<=k): %d, critical (no degree "
                  "filter): %d" % (k, comp, popcount(res["noTDS"]), popcount(sol), popcount(sol_nodeg)),
                  flush=True)
            check(sol_nodeg == 0, "direct model k=%d comp=%s has a solution" % (k, comp))
            if norm:
                C0, C1, C2 = RED[k]
                noT = res["noTDS"]
                FULLd = res["FULL"]
                check(noT == C0, "Lemma 3.1: noTDS == C0 (k=%d)" % k)
                check(res["avoid"][1] == C1, "Lemma 3.2: avoid(x1) == C1 (k=%d)" % k)
                check(res["avoid"][2] == C2, "Lemma 3.2: avoid(x2) == C2 (k=%d)" % k)
                check(noT & res["crit"][1] == C0 & C1, "C0 & crit(x1) == C0 & C1 (k=%d)" % k)
                check(noT & res["crit"][2] == C0 & C2, "C0 & crit(x2) == C0 & C2 (k=%d)" % k)
                for u in range(2 * k):
                    if u not in (1, 2):
                        check(res["crit"][u] == FULLd, "Lemma 3.3 on ALL graphs: u=%d k=%d" % (u, k))
                print("    normalised composition: {gamma_t>=k} = C0 (Lemma 3.1) and {G-x_i has a "
                      "(k-1)-TDS avoiding N(x_i)} = C_i (Lemma 3.2) on all %d graphs; gamma_t(G-u) "
                      "<= k-1 for every u not in {x1,x2} on all %d graphs (Lemma 3.3)"
                      % (popcount(FULLd), popcount(FULLd)), flush=True)
        print("  k=%d: graphs with all degrees in [2,%d], summed over compositions: %d (ss.out: %d)"
              % (k, k, degtot, degok_ss[k]), flush=True)
        check(degtot == degok_ss[k], "degree-filter count (%d,%d)" % (k, k))

    print("[3] controls of the direct model (labelled solutions per composition)", flush=True)
    # per composition type: preprint's structsearch.out; totals: preprint's ss.out where listed.
    # (5,6) and (7,6) totals are not in ss.out; they follow from the per-type counts.
    controls = {
        (3, 3): ({((2, 1),): 0}, 0, 8),
        (3, 4): ({((3, 1),): 0, ((2, 2),): 6}, 6, 123),
        (3, 5): ({((4, 1),): 0, ((3, 2),): 0}, 0, 3072),
        (3, 7): ({((6, 1),): 0, ((5, 2),): 0, ((4, 3),): 0}, 0, 11323704),
        (5, 4): ({((1, 1), (1, 1)): 9}, 9, 41),
        (5, 5): ({((2, 1), (1, 1)): 0}, 0, 3072),
        (5, 6): ({((3, 1), (1, 1)): 0, ((2, 2), (1, 1)): 562, ((2, 1), (2, 1)): 30}, None, None),
        (5, 7): ({((4, 1), (1, 1)): 0, ((3, 2), (1, 1)): 0, ((3, 1), (2, 1)): 0,
                  ((2, 2), (2, 1)): 8}, 32, 37745680),
        (7, 6): ({((1, 1), (1, 1), (1, 1)): 543}, None, None),
    }
    for (k, D), (per_type, want_tot, want_deg) in controls.items():
        tot = 0
        degtot = 0
        bytype = {}
        for comp in compositions(D, k - 1):
            res = direct_model(k, D, comp)
            s = popcount(solutions(res))
            degtot += popcount(res["degok"])
            tot += s
            bytype.setdefault(comp_type(comp), []).append((comp, s))
        check(set(bytype) == set(per_type), "composition types (%d,%d)" % (k, D))
        parts = []
        for ty in sorted(bytype, reverse=True):
            cnts = [s for _, s in bytype[ty]]
            parts.append("%s x%d: %s" % (ty, len(cnts), "/".join(map(str, cnts))))
            check(all(s == per_type.get(ty) for s in cnts),
                  "control (%d,%d) type %s: %s vs structsearch %s" % (k, D, ty, cnts, per_type.get(ty)))
        print("  (k,Delta)=(%d,%d): per composition type [type x #compositions: counts]: %s"
              % (k, D, "; ".join(parts)), flush=True)
        line = "    total %d labelled solutions" % tot
        if want_tot is not None:
            line += " (ss.out: %d)" % want_tot
            check(tot == want_tot, "control total (%d,%d)" % (k, D))
        line += "; graphs with degrees in [2,%d]: %d" % (D, degtot)
        if want_deg is not None:
            line += " (ss.out: %d)" % want_deg
            check(degtot == want_deg, "degree-filter count (%d,%d)" % (k, D))
        print(line, flush=True)

    print("[4] proof steps as stand-alone lemmas (no use of C0)", flush=True)
    STAT = {key: 0 for key in STAT_KEYS}
    for code in range(1 << 10):
        step_checks(RH(5, code), STAT)
    print("  (a) explicit per-graph check, k=5, all 1024 graphs H; counters %s" % STAT, flush=True)
    for k in (3, 5, 7):
        C0, C1, C2 = RED[k]
        ST = step_bitsets(k, C1, C2)
        print("  (b) bitset check, k=%d, ALL %d graphs H and all admissible (A1,A2); counters %s"
              % (k, 1 << (k * (k - 1) // 2), ST), flush=True)
        check(ST["chain_fail"] == 0, "chain k=%d" % k)
        if k == 5:
            check(all(ST[key] == STAT[key] for key in STAT_KEYS),
                  "k=5: bitset counters equal explicit counters")
            print("      k=5 counters of (a) and (b) agree", flush=True)
        if k == 7:
            check(ST["step2_pairs"] > 0 and ST["step34"] > 0 and ST["step4"] > 0
                  and ST["step5"] > 0, "step checks not vacuous")
            check(ST["misses_without_step5"] > 0, "negative control: Step 5 is needed")

    print("[5] the graphs G_k of Theorem 2", flush=True)
    for k in (9, 11, 13):
        names, idx, nb, E = build_Gk(k)
        n = len(names)
        full = (1 << n) - 1
        degs = [popcount(x) for x in nb]
        check(n == 2 * k, "order")
        check(max(degs) == k and degs[0] == k and min(degs) == 2, "degrees")
        # structure (H) at v
        Nv = [i for i in range(n) if nb[0] >> i & 1]
        S = [i for i in range(1, n) if not (nb[0] >> i & 1)]
        check(len(S) == k - 1, "|S|")
        check(all(popcount(nb[s] & sum(1 << t for t in S)) == 1 for s in S), "S perfect matching")
        check(all(popcount(nb[x] & sum(1 << t for t in S)) == 1 for x in Nv), "one S-nbr")
        g = gamma_t(nb, full)
        check(g == k, "gamma_t(G_%d)=%d" % (k, g))
        allc = True
        for u in range(n):
            al = full & ~(1 << u)
            ok = has_tds_at_most(nb, al, k - 1) and not has_tds_at_most(nb, al, k - 2)
            allc &= ok
        check(allc, "criticality of G_%d" % k)
        # explicit witnesses of the hand proof
        p = (k - 1) // 2
        extra = []
        for t in range(4, p):
            extra += ["b%d" % t, "b%d'" % t]
        W = {
            "v": [s for s in names if s.startswith("b") or s in ("a", "a'")],
            "x1": ["y", "x2", "z2", "w2", "z3", "w3", "b1", "b1'"] + extra,
            "x2": ["y", "x1", "z1", "w1", "z3", "w3", "b2", "b2'"] + extra,
        }
        okw = True
        for u, Tn in W.items():
            T = [idx[s] for s in Tn]
            okw &= len(T) == k - 1 and tds_check(nb, full & ~(1 << idx[u]), T)
        # u = y: {x1, a} + other S; u = z_t: S - b_t + w_t; u = w_t: S - b_t' + z_t;
        # u = s in S: (S - {s, partner}) + {v, c}, c in class of partner
        Sn = [s for s in names if s.startswith("b") or s in ("a", "a'")]
        T = [idx[s] for s in ["x1", "a"] + [s for s in Sn if s not in ("a", "a'")]]
        okw &= len(T) == k - 1 and tds_check(nb, full & ~(1 << idx["y"]), T)
        for t in range(1, p):
            for (u, rm, ad) in (("z%d" % t, "b%d" % t, "w%d" % t), ("w%d" % t, "b%d'" % t, "z%d" % t)):
                T = [idx[s] for s in Sn if s != rm] + [idx[ad]]
                okw &= len(T) == k - 1 and tds_check(nb, full & ~(1 << idx[u]), T)
        partner = {"a": "a'", "a'": "a"}
        cpart = {"a": "y", "a'": "x1"}
        for t in range(1, p):
            partner["b%d" % t] = "b%d'" % t
            partner["b%d'" % t] = "b%d" % t
            cpart["b%d" % t] = "w%d" % t
            cpart["b%d'" % t] = "z%d" % t
        for s in Sn:
            T = [idx[q] for q in Sn if q not in (s, partner[s])] + [idx["v"], idx[cpart[s]]]
            okw &= len(T) == k - 1 and tds_check(nb, full & ~(1 << idx[s]), T)
        check(okw, "explicit witness sets of Theorem 2 for k=%d" % k)
        print("  G_%d: order %d, Delta %d, delta %d, gamma_t %d, all gamma_t(G-u) = %d; "
              "explicit witnesses OK" % (k, n, max(degs), min(degs), g, k - 1), flush=True)

    print("time %.1fs" % (time.time() - T0))
    if FAILS:
        print("SOME CHECKS FAILED:", len(FAILS))
        return 1
    print("ALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
