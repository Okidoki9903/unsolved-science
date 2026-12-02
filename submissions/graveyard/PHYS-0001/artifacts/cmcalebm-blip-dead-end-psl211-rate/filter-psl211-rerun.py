#!/usr/bin/env python3
"""Path 2 single-trinomial filter for PHYS-0001 M3, group PSL(2,11).

PSL(2,11) is order 660, non-abelian simple, even order. F2[PSL(2,11)] is NOT
semisimple (2 divides |G|), so the Wedderburn dimension formula does NOT
apply. Everything here is direct binary linear algebra on the group algebra,
as in filter-psl27.py:

  H_X = [L(a) | R(b)],  H_Z = [R(b)^T | L(a)^T],  n = 2|G| = 1320,
  k = 2|G| - rank(H_X) - rank(H_Z).

Key identities used (validated by asserts + sampled direct checks):
  660 - rank(H_X) = dim(ker L(a*) intersect ker R(b*))
  660 - rank(H_Z) = dim(ker R(b) intersect ker L(a))
where a* = 1 + u^-1 + v^-1 for a = 1 + u + v.

Group construction: SL(2,11) matrices modulo +/-I (660 elements), canonical
representative = the sign with first nonzero entry in 1..5.

Generation test via maximal-subgroup masks. ATLAS (brauer.maths.qmul.ac.uk,
Atlas v3 lin L2(11)) and the GAP character-table library agree the maximal
subgroups of L2(11) are:
  A5 (order 60, TWO conjugacy classes, 11 conjugates each),
  F55 = 11:5 (order 55, 12 conjugates),
  D12 = S3 x C2 (order 12, 55 conjugates).
89 maximal subgroups total.

CORRECTION to the task text: D20 (order 20) is a maximal subgroup of
PGL(2,11) = L2(11):2, NOT of L2(11) itself. PSL(2,11) has no element of
order 10 -- element orders are {1,2,3,5,6,11}, verified by computation
below -- so D20 cannot occur in PSL(2,11). The mask is built from the
corrected list and cross-checked against brute-force BFS subgroup closure
on 4000 fixed-seed sampled pairs; any mismatch stops the run.

Orbit reduction: unordered non-identity pairs C(659,2) = 216,811 bucketed
into orbits under simultaneous conjugation (union-find over conjugation by
the generators S, T). Nullity is computed ONCE per generating orbit
representative; the pruning bound k <= 2*min(nu(a), nu(b)) <= 2*max_nu is
compared against the 15% bar k >= 198 (n = 1320). NOTE: the task text says
"bar k>=51 on n=1320, i.e. 15%" -- 51 was the PSL(2,7) bar (15% of 336);
15% of 1320 is 198, which is the bar used here.

If the bound does not close the group, a pair search runs in the orbit-pair
formulation: for orbits A, B, max over a in A, b in B of pair_k(a, b) equals
max over b in B of pair_k(rep_A, b) (conjugation invariance), processed in
descending min-nullity levels with early stop when 2*t <= best_k, under a
wall-clock budget (PAIR_BUDGET_S).

Stdlib only, deterministic (seed 20261130).
"""
import json
import os
import random
import sys
import time
from collections import Counter, defaultdict

P = 11
N = 660  # |G|
SEED = 20261130
CKPT = "filter-psl211-checkpoint.json"
PAIR_BUDGET_S = 7200  # raised for the completion rerun (was 3600)
BAR = 198  # 15% of n = 2*660 = 1320
SAMPLE_N = 4000  # BFS cross-check pairs

T_START = time.time()


def log(*a):
    print(*a, flush=True)


log(f"script: {os.path.abspath(__file__)}")
log(f"command: {' '.join(sys.argv)}")
log(f"seed: {SEED}; bar: k >= {BAR} (15% of n = {2 * N}); pair-search budget: {PAIR_BUDGET_S}s")

# ---------------------------------------------------------------- group PSL(2,11)
# SL(2,11) matrices (a,b,c,d) mod +/-I; canonical rep: first nonzero entry in 1..5.


def canon(t):
    a, b, c, d = t
    for x in (a, b, c, d):
        if x:
            if x <= 5:
                return t
            return ((-a) % P, (-b) % P, (-c) % P, (-d) % P)
    raise ValueError("zero matrix")


def mmul(X, Y):
    a, b, c, d = X
    e, f, g, h = Y
    return canon(((a * e + b * g) % P, (a * f + b * h) % P,
                  (c * e + d * g) % P, (c * f + d * h) % P))


def minv(X):
    a, b, c, d = X
    return canon((d, (-b) % P, (-c) % P, a))


t0 = time.time()
ELEMS = []
_seen = set()
for a in range(P):
    for b in range(P):
        for c in range(P):
            for d in range(P):
                if (a * d - b * c) % P != 1:
                    continue
                t = canon((a, b, c, d))
                if t not in _seen:
                    _seen.add(t)
                    ELEMS.append(t)
assert len(ELEMS) == 660, len(ELEMS)
IDX = {g: i for i, g in enumerate(ELEMS)}
IDENT = IDX[(1, 0, 0, 1)]
MUL = [[IDX[mmul(ELEMS[i], ELEMS[j])] for j in range(N)] for i in range(N)]
INV = [IDX[minv(g)] for g in ELEMS]
log(f"group built: SL(2,11) mod +/-I, order {N} (mult table in {time.time() - t0:.1f}s)")

# self-validation: associativity + identity + inverse on a sample
for i, j, k in [(1, 2, 3), (7, 11, 13), (659, 658, 657), (0, 5, 9), (23, 41, 17), (100, 500, 150)]:
    assert MUL[MUL[i][j]][k] == MUL[i][MUL[j][k]]
    assert MUL[i][IDENT] == i and MUL[IDENT][i] == i
    assert MUL[i][INV[i]] == IDENT and MUL[INV[i]][i] == IDENT
for i in range(N):
    assert INV[INV[i]] == i
    assert all(MUL[i][j] < N for j in range(N))
log("group table validated: associativity/identity/inverse sampled, closure checked")

# generators S, T (standard for PSL(2,11))
S = IDX[canon((0, 10, 1, 0))]  # [[0,-1],[1,0]]
T = IDX[(1, 1, 0, 1)]          # [[1,1],[0,1]]


def closure_set(gens):
    """Subgroup generated by gens (as a frozenset) + its order. Right-mult BFS."""
    gens = list(gens) + [INV[g] for g in gens]
    seen = bytearray(N)
    seen[IDENT] = 1
    stack = [IDENT]
    count = 1
    while stack:
        g = stack.pop()
        for h in gens:
            p = MUL[g][h]
            if not seen[p]:
                seen[p] = 1
                count += 1
                stack.append(p)
    return frozenset(i for i in range(N) if seen[i]), count


def gen_order(u, v):
    """Order of <u, v> by BFS closure."""
    _, count = closure_set((u, v))
    return count


sub, cnt = closure_set((S, T))
assert cnt == N, f"<S,T> order {cnt}"
log(f"generators S={ELEMS[S]}, T={ELEMS[T]} generate the whole group (order {cnt})")

# element orders (also the evidence that no D20 exists: no element of order 10)
ORD = []
for i in range(N):
    x = i
    k = 1
    while x != IDENT:
        x = MUL[x][i]
        k += 1
        assert k <= 60
    ORD.append(k)
ord_dist = dict(sorted(Counter(ORD).items()))
log(f"element order distribution: {ord_dist}")
assert set(ORD) == {1, 2, 3, 5, 6, 11}, set(ORD)
log("CONFIRMED: no element of order 10 in PSL(2,11) -- D20 (order 20) cannot "
    "be a subgroup; the task text's D20 belongs to PGL(2,11), not PSL(2,11)")

# abelianization check: subgroup generated by all commutators must be all of G
commutators = set()
for i in range(N):
    for j in range(N):
        commutators.add(MUL[MUL[MUL[i][j]][INV[i]]][INV[j]])
_, derived = closure_set(commutators)
assert derived == N, f"derived subgroup order {derived}"
log(f"PSL(2,11) order: {N}; derived subgroup order: {derived} (abelianization trivial, simple)")

# ---------------------------------------------------------------- bit linear algebra
def rref_forward(rows):
    """Row-echelon basis (dict pivot_col -> row) by lowest-set-bit pivoting.
    Rank only; no back-substitution."""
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
    return basis


def rref(rows):
    """Reduced row-echelon form: dict pivot_col -> row (as in filter-psl27.py)."""
    basis = rref_forward(rows)
    for p in sorted(basis, reverse=True):
        row = basis[p]
        for q in sorted(basis):
            if q < p and ((basis[q] >> p) & 1):
                basis[q] ^= row
    return basis


def rank_of(rows):
    return len(rref_forward(rows))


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
    return len(basis_u) + len(basis_v) - rank_of(list(basis_u) + list(basis_v))


# ---------------------------------------------------------------- trinomials
def left_rows(u, v):
    """Rows of L(1+u+v): row g has bits at g, u*g, v*g."""
    return [(1 << g) | (1 << MUL[u][g]) | (1 << MUL[v][g]) for g in range(N)]


def right_rows(u, v):
    """Rows of R(1+u+v): row g has bits at g, g*u, g*v."""
    return [(1 << g) | (1 << MUL[g][u]) | (1 << MUL[g][v]) for g in range(N)]


# ---------------------------------------------------------------- maximal subgroups
def conjugates(H):
    out = set()
    for g in range(N):
        out.add(frozenset(MUL[MUL[g][h]][INV[g]] for h in H))
    return out


# F55 = C11 ⋊ C5: T of order 11, Dg = diag(4,3) of order 5 normalizing <T>
DG = IDX[(4, 0, 0, 3)]
assert ORD[T] == 11 and ORD[DG] == 5
assert MUL[MUL[DG][T]][INV[DG]] in closure_set((T,))[0], "Dg does not normalize <T>"
F55, n55 = closure_set((T, DG))
assert n55 == 55, n55
conj_F55 = conjugates(F55)
assert len(conj_F55) == 12, len(conj_F55)
log(f"F55 = <T, diag(4,3)>: order {n55}, conjugates: {len(conj_F55)} (expect 12)")

# D12: rotation r of order 6, involution s with s r s^-1 = r^-1
six = [i for i in range(N) if ORD[i] == 6]
two = [i for i in range(N) if ORD[i] == 2]
three = [i for i in range(N) if ORD[i] == 3]
D12 = None
D12_gens = None
for r in six:
    rinv = INV[r]
    for s in two:
        if MUL[MUL[s][r]][INV[s]] == rinv:
            H, nH = closure_set((r, s))
            if nH == 12:
                D12, D12_gens = H, (r, s)
                break
    if D12 is not None:
        break
assert D12 is not None
conj_D12 = conjugates(D12)
assert len(conj_D12) == 55, len(conj_D12)
log(f"D12 = <r(order 6), s(involution inverting r)>: order 12, conjugates: {len(conj_D12)} (expect 55)")

# A5: x^2 = y^3 = (xy)^5 = 1, |<x,y>| = 60 (presentation of A5; quotients are A5 or trivial)
def find_a5(exclude=frozenset()):
    for x in two:
        for y in three:
            if ORD[MUL[x][y]] == 5:
                H, nH = closure_set((x, y))
                if nH == 60 and H not in exclude:
                    return H, (x, y)
    return None, None


A5a, g_a5a = find_a5()
assert A5a is not None
conj_A5a = conjugates(A5a)
log(f"A5 class 1: order 60, conjugates: {len(conj_A5a)} (expect 11)")
A5b, g_a5b = find_a5(exclude=conj_A5a)
assert A5b is not None, "no second A5 class found"
conj_A5b = conjugates(A5b)
assert len(conj_A5b) == 11 and not (conj_A5a & conj_A5b), "A5 classes overlap"
log(f"A5 class 2: order 60, conjugates: {len(conj_A5b)} (expect 11); classes disjoint: True")

# check no third A5 class appears in a seeded random sample of A5 constructions
rng = random.Random(SEED)
n_third = 0
for _ in range(40):
    x = rng.choice(two)
    y = rng.choice(three)
    if ORD[MUL[x][y]] != 5:
        continue
    H, nH = closure_set((x, y))
    assert nH == 60
    if H not in conj_A5a and H not in conj_A5b:
        n_third += 1
log(f"random A5 sample: 40 tries, third-class A5s found: {n_third} (expect 0)")

# pairwise non-containment of maximal types (by order / element orders)
for name1, H1 in (("A5a", A5a), ("A5b", A5b), ("F55", F55), ("D12", D12)):
    for name2, H2 in (("A5a", A5a), ("A5b", A5b), ("F55", F55), ("D12", D12)):
        if name1 < name2:
            assert not H1 <= H2 and not H2 <= H1, f"{name1} vs {name2} containment!"
log("maximal-type representatives are pairwise non-containing (orders/element orders)")

MAXIMALS = []
for label, conjs in (("A5a", conj_A5a), ("A5b", conj_A5b), ("F55", conj_F55), ("D12", conj_D12)):
    for H in sorted(conjs):
        MAXIMALS.append((label, H))
log(f"total maximal subgroups in mask: {len(MAXIMALS)} (A5a 11 + A5b 11 + F55 12 + D12 55 = 89)")

MASK = [0] * N
for bit, (label, H) in enumerate(MAXIMALS):
    for i in H:
        MASK[i] |= 1 << bit
assert all(m != 0 for m in MASK), "some element lies in no maximal subgroup"
mask_pop = Counter(bin(m).count("1") for m in MASK)
log(f"mask popcount distribution (maximals containing each element): {dict(sorted(mask_pop.items()))}")


def mask_generates(u, v):
    return (MASK[u] & MASK[v]) == 0


# timing: per-pair mask generation test
rng = random.Random(SEED)
probe_pairs = [(rng.randrange(N), rng.randrange(N)) for _ in range(200000)]
t0 = time.time()
for (u, v) in probe_pairs:
    _ = (MASK[u] & MASK[v]) == 0
t_mask = (time.time() - t0) / len(probe_pairs)
log(f"mask generation test: {t_mask * 1e6:.2f} us/pair (200k probes)")

# ---------------------------------------------------------------- BFS cross-check
# unordered non-identity pairs
PAIR = [[-1] * N for _ in range(N)]
pairs = []
for a in range(N):
    if a == IDENT:
        continue
    for b in range(a + 1, N):
        if b == IDENT:
            continue
        PAIR[a][b] = len(pairs)
        pairs.append((a, b))
assert len(pairs) == 216811, len(pairs)
log(f"unordered non-identity pairs: {len(pairs)} = C(659,2)")

rng = random.Random(SEED)
sample_idx = rng.sample(range(len(pairs)), SAMPLE_N)
t0 = time.time()
fp = fn = 0
fp_ex = fn_ex = None
for idx in sample_idx:
    u, v = pairs[idx]
    m = mask_generates(u, v)
    b = gen_order(u, v) == N
    if m and not b:
        fp += 1
        if fp_ex is None:
            fp_ex = (u, v)
    elif b and not m:
        fn += 1
        if fn_ex is None:
            fn_ex = (u, v)
t_bfs = (time.time() - t0) / SAMPLE_N
log(f"BFS cross-check on {SAMPLE_N} sampled pairs (seed {SEED}): "
    f"false positives (mask says gen, BFS says no) = {fp} {fp_ex or ''}; "
    f"false negatives = {fn} {fn_ex or ''}")
log(f"BFS generation test: {t_bfs * 1e3:.2f} ms/pair")
assert fp == 0 and fn == 0, "MASK/BFS MISMATCH -- STOP"
log("mask generation test agrees with brute-force BFS closure on all sampled pairs")

# ---------------------------------------------------------------- orbits under simultaneous conjugation
# union-find over conjugation by the generators S, T
parent = list(range(len(pairs)))
size = [1] * len(pairs)


def find(x):
    root = x
    while parent[root] != root:
        root = parent[root]
    while parent[x] != root:
        parent[x], x = root, parent[x]
    return root


def union(x, y):
    rx, ry = find(x), find(y)
    if rx == ry:
        return
    if size[rx] < size[ry]:
        rx, ry = ry, rx
    parent[ry] = rx
    size[rx] += size[ry]


conjS = [MUL[MUL[S][i]][INV[S]] for i in range(N)]
conjT = [MUL[MUL[T][i]][INV[T]] for i in range(N)]
conjSi = [MUL[MUL[INV[S]][i]][S] for i in range(N)]
conjTi = [MUL[MUL[INV[T]][i]][T] for i in range(N)]
t0 = time.time()
for idx, (a, b) in enumerate(pairs):
    for conj in (conjS, conjT):
        a2, b2 = conj[a], conj[b]
        if a2 > b2:
            a2, b2 = b2, a2
        union(idx, PAIR[a2][b2])
log(f"union-find over {len(pairs)} pairs by conjugation (S,T): {time.time() - t0:.1f}s")

orbits = defaultdict(list)
for idx in range(len(pairs)):
    orbits[find(idx)].append(idx)
ORB_REPS = []
ORB_SIZE = []
for root in sorted(orbits, key=lambda r: min(orbits[r])):
    idxs = sorted(orbits[root])
    ORB_REPS.append(pairs[idxs[0]])
    ORB_SIZE.append(len(idxs))
n_orbits = len(ORB_REPS)
log(f"orbits of unordered non-identity pairs under simultaneous conjugation: {n_orbits}")
log(f"orbit sizes: min {min(ORB_SIZE)}, max {max(ORB_SIZE)}, "
    f"mean {sum(ORB_SIZE) / len(ORB_SIZE):.1f}; "
    f"size histogram: {dict(sorted(Counter(ORB_SIZE).items()))}")

# orbit members + conjugating element g with member = g.rep.g^-1 (BFS from rep)
t0 = time.time()
ORB_MEMBERS = []  # per orbit: list of (u, v, g)
for oi in range(n_orbits):
    rep_idx = PAIR[ORB_REPS[oi][0]][ORB_REPS[oi][1]]
    members = {rep_idx: IDENT}
    stack = [rep_idx]
    while stack:
        idx = stack.pop()
        g0 = members[idx]
        a, b = pairs[idx]
        for conj, gen in ((conjS, S), (conjSi, INV[S]), (conjT, T), (conjTi, INV[T])):
            a2, b2 = conj[a], conj[b]
            if a2 > b2:
                a2, b2 = b2, a2
            j = PAIR[a2][b2]
            if j not in members:
                members[j] = MUL[gen][g0]
                stack.append(j)
    assert len(members) == ORB_SIZE[oi], f"orbit {oi}: BFS size {len(members)} != UF size {ORB_SIZE[oi]}"
    ORB_MEMBERS.append([(pairs[j][0], pairs[j][1], members[j]) for j in sorted(members)])
log(f"orbit member lists + conjugating elements built in {time.time() - t0:.1f}s "
    f"(BFS sizes match union-find sizes on all {n_orbits} orbits)")

# conjugation permutations on coordinates: CONJ[g][i] = index of g*e_i*g^-1
CONJ = [[MUL[MUL[g][i]][INV[g]] for i in range(N)] for g in range(N)]

# ---------------------------------------------------------------- nullities, once per generating orbit rep
ORB_GEN = []
ORB_NU = []
gen_orbit_idx = []
for oi in range(n_orbits):
    u, v = ORB_REPS[oi]
    g = mask_generates(u, v)
    ORB_GEN.append(g)
    ORB_NU.append(None)
    if g:
        gen_orbit_idx.append(oi)
log(f"generating orbits: {len(gen_orbit_idx)} of {n_orbits}")
log(f"generating unordered trinomials: {sum(ORB_SIZE[oi] for oi in gen_orbit_idx)}; "
    f"generating ordered trinomials: {2 * sum(ORB_SIZE[oi] for oi in gen_orbit_idx)} "
    f"(of {659 * 658} ordered candidates)")

# per-trinomial rank timing (rank only, on a sample of generating reps)
t0 = time.time()
for oi in gen_orbit_idx[:30]:
    u, v = ORB_REPS[oi]
    _ = rank_of(left_rows(u, v))
t_rank = (time.time() - t0) / min(30, len(gen_orbit_idx))
log(f"per-trinomial rank time (rank of L(1+u+v), 660x660): {t_rank * 1e3:.2f} ms "
    f"(30 generating reps)")

KER = {}  # orbit idx -> (kerL(a), kerR(a), kerL(a*), kerR(a*)) canonical tuples
t0 = time.time()
for oi in gen_orbit_idx:
    u, v = ORB_REPS[oi]
    iu, iv = INV[u], INV[v]
    kl = nullspace(left_rows(u, v), N)
    kr = nullspace(right_rows(u, v), N)
    kls = nullspace(left_rows(iu, iv), N)
    krs = nullspace(right_rows(iu, iv), N)
    assert len(kl) == len(kr) == len(kls) == len(krs), \
        f"nullity mismatch at orbit {oi}: L {len(kl)} R {len(kr)} L* {len(kls)} R* {len(krs)}"
    ORB_NU[oi] = len(kl)
    KER[oi] = (tuple(sorted(kl)), tuple(sorted(kr)),
               tuple(sorted(kls)), tuple(sorted(krs)))
t_nu = time.time() - t0
log(f"nullities + kernels for {len(gen_orbit_idx)} generating orbit reps: {t_nu:.1f}s "
    f"({t_nu / len(gen_orbit_idx) * 1e3:.1f} ms/rep; L/R/L*/R* nullities agree on every rep)")

hist_orbits = Counter(ORB_NU[oi] for oi in gen_orbit_idx)
hist_unord = Counter()
hist_ord = Counter()
for oi in gen_orbit_idx:
    hist_unord[ORB_NU[oi]] += ORB_SIZE[oi]
    hist_ord[ORB_NU[oi]] += 2 * ORB_SIZE[oi]
max_nu = max(hist_orbits)
log(f"nullity histogram (generating orbits): {dict(sorted(hist_orbits.items()))}")
log(f"nullity histogram (unordered generating trinomials): {dict(sorted(hist_unord.items()))}")
log(f"nullity histogram (ordered generating trinomials): {dict(sorted(hist_ord.items()))}")
log(f"max nullity: {max_nu}; nullity bound on k: 2*max = {2 * max_nu} (15% bar is k >= {BAR})")
log(f"bound vs bar: 2*max_nu = {2 * max_nu} vs {BAR} -> "
    f"{'CLOSED on rate by the pruning bound' if 2 * max_nu < BAR else 'bound does NOT close; pair search required'}")

# checkpoint (orbits, nullities, kernels) as a record of the step-3 results
# for inspection / reuse by later runs (no resume logic in this script)
ckpt = {
    "complete": True,
    "n_orbits": n_orbits,
    "reps": ORB_REPS,
    "sizes": ORB_SIZE,
    "gen": ORB_GEN,
    "nu": ORB_NU,
    "members": ORB_MEMBERS,
    "kernels": {str(oi): [list(KER[oi][0]), list(KER[oi][1]), list(KER[oi][2]), list(KER[oi][3])]
                for oi in KER},
}
json.dump(ckpt, open(CKPT, "w"))
log(f"checkpoint saved to {CKPT}")

# ---------------------------------------------------------------- pair search (only if the bound does not close)
def build_H(ua, va, ub, vb):
    """Direct H_X, H_Z as lists of 2N-bit row ints (ported from filter-psl27.py)."""
    la = left_rows(ua, va)
    rb = right_rows(ub, vb)
    hx = [la[g] | (rb[g] << N) for g in range(N)]
    lat = [((1 << g) | (1 << MUL[INV[ua]][g]) | (1 << MUL[INV[va]][g]))
           for g in range(N)]
    rbt = [((1 << g) | (1 << MUL[g][INV[ub]]) | (1 << MUL[g][INV[vb]]))
           for g in range(N)]
    hz = [rbt[g] | (lat[g] << N) for g in range(N)]
    return hx, hz


def binary_k_direct(ua, va, ub, vb):
    hx, hz = build_H(ua, va, ub, vb)
    return 2 * N - rank_of(hx) - rank_of(hz)


def conj_subspace(basis, g):
    """Conjugate a kernel basis by g: coordinate permutation CONJ[g]."""
    cg = CONJ[g]
    out = []
    for v in basis:
        w = 0
        m = v
        while m:
            lsb = m & -m
            w |= 1 << cg[lsb.bit_length() - 1]
            m ^= lsb
        out.append(w)
    return tuple(sorted(out))


def pair_k_kernels(A, KR_b, KRs_b):
    """k(rep_A, b) from kernels: dim(kerL(a*) cap kerR(b*)) + dim(kerR(b) cap kerL(a))."""
    d1 = inter_dim(KER[A][2], KRs_b)
    d2 = inter_dim(KR_b, KER[A][0])
    return d1 + d2


best_k = None
search_complete = None
stop_reason = None
levels_done = []
n_orbit_pairs = 0
n_d1 = 0
n_d2 = 0

if 2 * max_nu < BAR:
    log(f"\nPSL(2,11) is CLOSED on rate by the proven pruning bound: "
        f"2*max_nu = {2 * max_nu} < {BAR} = 15% bar. No pair search needed.")
    search_complete = True
    stop_reason = "closed by nullity bound (no pair search)"
else:
    log(f"\nBound does not close PSL(2,11) (2*{max_nu} = {2 * max_nu} >= {BAR}); "
        f"running pair search (budget {PAIR_BUDGET_S}s).")
    # validate the kernel-intersection formula against direct binary rank
    rng = random.Random(SEED)
    val_pairs = []
    while len(val_pairs) < 25:
        A = rng.choice(gen_orbit_idx)
        B = rng.choice(gen_orbit_idx)
        ub, vb, g = rng.choice(ORB_MEMBERS[B])
        val_pairs.append((A, B, ub, vb, g))
    t0 = time.time()
    for (A, B, ub, vb, g) in val_pairs:
        u0, v0 = ORB_REPS[A]
        KR_b = conj_subspace(KER[B][1], g)
        KRs_b = conj_subspace(KER[B][3], g)
        k1 = pair_k_kernels(A, KR_b, KRs_b)
        k2 = binary_k_direct(u0, v0, ub, vb)
        assert k1 == k2, f"formula mismatch at A={A} B={B} b=({ub},{vb}): {k1} != {k2}"
    log(f"validation: kernel-intersection k matches direct binary rank on "
        f"{len(val_pairs)} sampled pairs ({time.time() - t0:.1f}s)")
    # H_X H_Z^T = 0 on a small sample
    for (A, B, ub, vb, g) in val_pairs[:5]:
        u0, v0 = ORB_REPS[A]
        hx, hz = build_H(u0, v0, ub, vb)
        for r in hx:
            for s in hz:
                assert (r & s).bit_count() % 2 == 0, "H_X H_Z^T != 0"
    log("validation: H_X H_Z^T = 0 on 5 sampled pairs")

    by_nu = defaultdict(list)
    for oi in gen_orbit_idx:
        by_nu[ORB_NU[oi]].append(oi)
    levels = sorted(by_nu, reverse=True)
    best_k = -1
    best_hits = []  # (k, A, B, (ub, vb))
    search_complete = False
    stop_reason = "budget exhausted"
    t_pair0 = time.time()
    for t in levels:
        if 2 * t <= best_k:
            log(f"stopping pair search at min-nullity {t}: 2*{t} = {2 * t} <= best_k {best_k} "
                f"(exact maximum determined)")
            search_complete = True
            stop_reason = f"early stop at level {t} (2*{t} <= best_k)"
            break
        if time.time() - t_pair0 > PAIR_BUDGET_S:
            log(f"pair-search time budget ({PAIR_BUDGET_S}s) exhausted before level {t}; "
                f"search INCOMPLETE")
            break
        lo = by_nu[t]
        lo_set = set(lo)
        hi = [o for nu in levels if nu >= t for o in by_nu[nu]]
        # orbit pairs (A,B) with min(nu_A,nu_B) == t, grouped by B
        b_to_as = defaultdict(list)
        for B in lo:
            for A in hi:
                b_to_as[B].append(A)
        for A in lo:
            for B in hi:
                if B not in lo_set:
                    b_to_as[B].append(A)
        for B in sorted(b_to_as, key=lambda o: -ORB_NU[o]):
            # precompute conjugated kernels for all members of B once
            kb = KER[B]
            bkern = []
            for (ub, vb, g) in ORB_MEMBERS[B]:
                bkern.append((conj_subspace(kb[1], g), conj_subspace(kb[3], g)))
            for A in sorted(b_to_as[B], key=lambda o: -ORB_NU[o]):
                n_orbit_pairs += 1
                ka = KER[A]
                KLs_A = ka[2]
                KL_A = ka[0]
                cap = min(ORB_NU[A], ORB_NU[B])
                d1s = []
                for (KR_b, KRs_b) in bkern:
                    d1s.append(inter_dim(KLs_A, KRs_b))
                    n_d1 += 1
                order = sorted(range(len(bkern)), key=lambda i: -d1s[i])
                for i in order:
                    d1 = d1s[i]
                    if d1 + cap < best_k:
                        break  # d2 <= cap, so later members cannot tie or beat best_k
                    d2 = inter_dim(bkern[i][0], KL_A)
                    n_d2 += 1
                    k = d1 + d2
                    if k > best_k:
                        best_k = k
                        best_hits = [(k, A, B, ORB_MEMBERS[B][i][:2])]
                    elif k == best_k:
                        best_hits.append((k, A, B, ORB_MEMBERS[B][i][:2]))
                if time.time() - t_pair0 > PAIR_BUDGET_S:
                    break
            if time.time() - t_pair0 > PAIR_BUDGET_S:
                break
        levels_done.append(t)
        log(f"min-nullity {t}: done, best_k so far = {best_k} "
            f"(elapsed {time.time() - t_pair0:.1f}s, orbit pairs {n_orbit_pairs}, "
            f"d1 {n_d1}, d2 {n_d2})")
        if time.time() - t_pair0 > PAIR_BUDGET_S:
            log(f"pair-search time budget ({PAIR_BUDGET_S}s) exhausted at level {t}; "
                f"search INCOMPLETE")
            break
    else:
        search_complete = True
        stop_reason = "all levels processed"
    log(f"pair search finished: complete={search_complete} ({stop_reason}); "
        f"levels done: {levels_done}; best_k = {best_k}")
    if best_hits:
        hits = [h for h in best_hits if h[0] == best_k]
        log(f"rep-level triples (A, B, b) achieving best_k={best_k}: {len(hits)}")
        # fiber-formula count of unordered pairs at best_k over processed orbit pairs:
        # #{(a,b): a in A, b in B, k=best} summed = sum over (A,B) of |A| * N_AB,
        # N_AB = #{b in B: k(rep_A,b)=best}; consistency check via the swapped sum.
        cnt_ab = Counter((A, B) for (_, A, B, _) in hits)
        s1 = sum(ORB_SIZE[A] * c for (A, B), c in cnt_ab.items())
        s2 = sum(ORB_SIZE[B] * cnt_ab.get((B, A), 0) for (A, B), c in cnt_ab.items())
        log(f"unordered trinomial pairs at best_k (fiber formula, processed pairs): {s1}; "
            f"swapped-sum check: {s2} (must match)")
        assert s1 == s2, "fiber count mismatch"
        log(f"ordered trinomial pairs at best_k: {4 * s1}")
        for (k, A, B, b) in hits[:5]:
            log(f"  k={k}  a={ORB_REPS[A]} (orbit {A}, nu {ORB_NU[A]})  "
                f"b={b} (orbit {B}, nu {ORB_NU[B]})")

# ---------------------------------------------------------------- timing extrapolation
gen_ordered = 2 * sum(ORB_SIZE[oi] for oi in gen_orbit_idx)
n_candidates = 659 * 658
naive_mask = n_candidates * t_mask
naive_rank = gen_ordered * t_rank
naive_bfs = n_candidates * t_bfs
log(f"\ntiming extrapolation (naive full enumeration, no orbit reduction):")
log(f"  ordered candidates: {n_candidates}; generating ordered trinomials: {gen_ordered}")
log(f"  mask generation test: {t_mask * 1e6:.2f} us/pair -> "
    f"{n_candidates} tests = {naive_mask:.1f}s")
log(f"  per-trinomial rank: {t_rank * 1e3:.2f} ms -> "
    f"{gen_ordered} ranks = {naive_rank:.1f}s ({naive_rank / 60:.1f} min)")
log(f"  naive total (mask test + rank for generating): {naive_mask + naive_rank:.1f}s "
    f"({(naive_mask + naive_rank) / 60:.1f} min)")
log(f"  naive total with BFS generation tests instead of masks: {naive_bfs + naive_rank:.1f}s "
    f"({(naive_bfs + naive_rank) / 3600:.2f} h)")
log(f"  orbit reduction actually performed: {len(gen_orbit_idx)} rank/nullspace computations "
    f"instead of {gen_ordered} (factor {gen_ordered / len(gen_orbit_idx):.0f}x fewer)")

# ---------------------------------------------------------------- summary
log(f"\n================ SUMMARY ================")
log(f"group: PSL(2,11), |G| = {N}, n = 2|G| = {2 * N}, 15% bar k >= {BAR}")
log(f"maximal subgroups (corrected ATLAS list): A5 x2 classes (11+11), F55 (12), D12 (55); "
    f"total {len(MAXIMALS)}")
log(f"BFS cross-check: {SAMPLE_N} pairs, {fp} false positives, {fn} false negatives")
log(f"orbits of unordered non-identity pairs: {n_orbits}")
log(f"generating orbits: {len(gen_orbit_idx)}; max nullity: {max_nu}; "
    f"bound 2*max_nu = {2 * max_nu} vs bar {BAR}")
if 2 * max_nu < BAR:
    log(f"VERDICT: PSL(2,11) CLOSED on rate by the pruning bound "
        f"(2*{max_nu} = {2 * max_nu} < {BAR}).")
else:
    if search_complete:
        log(f"VERDICT: pair search COMPLETE ({stop_reason}); maximum k = {best_k}; "
            f"rate {best_k}/{2 * N} = {best_k / (2 * N):.4f}; bar reached = {best_k >= BAR}; "
            f"PSL(2,11) {'does NOT close' if best_k < BAR else 'REACHES the bar'} on rate.")
    else:
        log(f"VERDICT: pair search INCOMPLETE ({stop_reason}); best k found so far = {best_k} "
            f"(a LOWER bound on max k); PSL(2,11) still OPEN on rate -- "
            f"max k is >= {best_k} and the bound allows up to {2 * max_nu}.")
log(f"total wall time: {time.time() - T_START:.1f}s")
log("done.")
