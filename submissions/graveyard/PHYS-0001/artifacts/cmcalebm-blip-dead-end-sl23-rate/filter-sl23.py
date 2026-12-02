#!/usr/bin/env python3
"""Path 2 single-trinomial filter for PHYS-0001 M3, group SL(2,3) x C_m (m=3,5).

SL(2,3) is order 24, even, non-abelian; F2[SL(2,3)] is NOT semisimple
(2 divides |G|), so the Wedderburn dimension formula does NOT apply.
Everything here is direct binary linear algebra on the group algebra:

  H_X = [L(a) | R(b)],  H_Z = [R(b)^T | L(a)^T],  n = 2|G|,
  k = 2|G| - rank(H_X) - rank(H_Z).

Stages:
  0. SL(2,3) alone (|G|=24, n=48): verify Neon's claimed nullity set
     {0,6,7,8,16}, the 192 generating trinomials, the claimed self-pair
     max k=24 (50% rate) and d=2.
  1. m=3 (|G|=72, n=144, 15% bar k>=22) and m=5 (|G|=120, n=240,
     15% bar k>=36): enumerate generating trinomials by BFS (ground truth),
     cross-check Neon's fast-count rule, nullity filter, pair search with
     the proven bound k <= 2*min(nu(a),nu(b)), automorphism-orbit dedup
     (validated against the full search on SL(2,3) alone), and a complete
     d>4 sieve (weights 2 and 4, all splits) on every rate hit.
     d is even for odd-weight trinomials (augmentation argument), so ruling
     out weights 2 and 4 certifies d>4 exactly.

Stdlib only, deterministic, no seeds (except a fixed-seed sample for validation).
"""
import itertools
import random
from collections import Counter, defaultdict

# ---------------------------------------------------------------- bit linear algebra
def rref(rows):
    """Reduced row-echelon form of a list of bitset ints.
    Returns dict pivot_col -> row (each row has its pivot bit set and no other
    pivot bits)."""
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

def in_rowspace(vec, row_basis):
    x = vec
    for p in sorted(row_basis):
        if (x >> p) & 1:
            x ^= row_basis[p]
    return x == 0

def subgroup_generated(gens, mul, ident):
    seen = {ident}
    frontier = [ident]
    gens = list(gens)
    while frontier:
        nxt = []
        for g in frontier:
            for h in gens:
                for prod in (mul[g][h], mul[h][g]):
                    if prod not in seen:
                        seen.add(prod)
                        nxt.append(prod)
        frontier = nxt
    return seen

# ---------------------------------------------------------------- group machinery (parameterized by N, MUL, INV, IDENT)
class Group:
    def __init__(self, elems, mul_table, inv_table, ident):
        self.elems = elems
        self.N = len(elems)
        self.MUL = mul_table
        self.INV = inv_table
        self.IDENT = ident

    def left_rows(self, u, v):
        """Rows of L(1+u+v): row g has bits at g, u*g, v*g."""
        M = self.MUL
        return [(1 << g) | (1 << M[u][g]) | (1 << M[v][g]) for g in range(self.N)]

    def right_rows(self, u, v):
        """Rows of R(1+u+v): row g has bits at g, g*u, g*v."""
        M = self.MUL
        return [(1 << g) | (1 << M[g][u]) | (1 << M[g][v]) for g in range(self.N)]

    def build_H(self, ua, va, ub, vb):
        """Direct H_X, H_Z as lists of 2N-bit row ints."""
        N, M, INV, IDENT = self.N, self.MUL, self.INV, self.IDENT
        la = self.left_rows(ua, va)
        rb = self.right_rows(ub, vb)
        hx = [la[g] | (rb[g] << N) for g in range(N)]
        lat = [((1 << M[IDENT][g]) | (1 << M[INV[ua]][g]) | (1 << M[INV[va]][g]))
               for g in range(N)]
        rbt = [((1 << M[g][IDENT]) | (1 << M[g][INV[ub]]) | (1 << M[g][INV[vb]]))
               for g in range(N)]
        hz = [rbt[g] | (lat[g] << N) for g in range(N)]
        return hx, hz

    def binary_k_direct(self, ua, va, ub, vb):
        hx, hz = self.build_H(ua, va, ub, vb)
        return 2 * self.N - rank_of(hx) - rank_of(hz)

    def check_orthogonal(self, ua, va, ub, vb):
        hx, hz = self.build_H(ua, va, ub, vb)
        for r in hx:
            for s in hz:
                assert (r & s).bit_count() % 2 == 0, "H_X H_Z^T != 0"

def enumerate_generating(G, unordered=True):
    """All normalized generating trinomials 1+u+v as (u, v) with u < v (unordered
    element pairs). Generation tested by BFS closure."""
    N, IDENT, MUL, INV = G.N, G.IDENT, G.MUL, G.INV
    gen = []
    for u in range(N):
        if u == IDENT:
            continue
        for v in range(u + 1, N):
            if v == IDENT:
                continue
            gens = {u, v, INV[u], INV[v]}
            if len(subgroup_generated(gens, MUL, IDENT)) == N:
                gen.append((u, v))
    return gen

def trinomial_kernels(G, gen):
    """For each generating trinomial, ker L and ker R bases and nullity."""
    ker_l, ker_r, nullity = [], [], []
    for (u, v) in gen:
        kl = nullspace(G.left_rows(u, v), G.N)
        kr = nullspace(G.right_rows(u, v), G.N)
        assert len(kl) == len(kr), "L/R nullity mismatch"
        assert len(kl) == G.N - rank_of(G.left_rows(u, v))
        ker_l.append(kl)
        ker_r.append(kr)
        nullity.append(len(kl))
    return ker_l, ker_r, nullity

def pair_k(ker_l, ker_r, star, ia, ib):
    """k for ordered pair (gen[ia], gen[ib]) via kernel intersections."""
    d1 = inter_dim(ker_l[star[ia]], ker_r[star[ib]])
    d2 = inter_dim(ker_r[ib], ker_l[ia])
    return d1 + d2

# ---------------------------------------------------------------- SL(2,3) construction
def mat_mul(a, b):
    return ((a[0] * b[0] + a[1] * b[2]) % 3,
            (a[0] * b[1] + a[1] * b[3]) % 3,
            (a[2] * b[0] + a[3] * b[2]) % 3,
            (a[2] * b[1] + a[3] * b[3]) % 3)

def mat_inv(a):
    # det = 1, inverse = (d, -b, -c, a)
    return (a[3], (-a[1]) % 3, (-a[2]) % 3, a[0])

SL_ELEMS = []
for t in itertools.product(range(3), repeat=4):
    if (t[0] * t[3] - t[1] * t[2]) % 3 == 1:
        SL_ELEMS.append(t)
SL_ELEMS.sort()
assert len(SL_ELEMS) == 24, len(SL_ELEMS)
SL_IDX = {g: i for i, g in enumerate(SL_ELEMS)}
SL_IDENT = SL_IDX[(1, 0, 0, 1)]
SL_MUL = [[SL_IDX[mat_mul(SL_ELEMS[i], SL_ELEMS[j])] for j in range(24)] for i in range(24)]
SL_INV = [SL_IDX[mat_inv(g)] for g in SL_ELEMS]
# self-validation: associativity + identity + inverse on samples
for i, j, k in [(1, 2, 3), (7, 11, 13), (23, 22, 21), (0, 5, 9), (17, 4, 19)]:
    assert SL_MUL[SL_MUL[i][j]][k] == SL_MUL[i][SL_MUL[j][k]]
    assert SL_MUL[i][SL_IDENT] == i and SL_MUL[SL_IDENT][i] == i
    assert SL_MUL[i][SL_INV[i]] == SL_IDENT and SL_MUL[SL_INV[i]][i] == SL_IDENT
for i in range(24):
    assert SL_INV[SL_INV[i]] == i
    assert all(SL_MUL[i][j] < 24 for j in range(24))

# derived subgroup of SL(2,3) (abelianization check) and the C3 quotient map
commutators = set()
for i in range(24):
    for j in range(24):
        c = SL_MUL[SL_MUL[SL_MUL[i][j]][SL_INV[i]]][SL_INV[j]]
        commutators.add(c)
derived = subgroup_generated(commutators, SL_MUL, SL_IDENT)
print(f"SL(2,3) order: 24; derived subgroup order: {len(derived)} (abelianization C3 iff 8)")
# cosets of the derived subgroup give the abelianization map SL(2,3) -> Z3
cosets = []
seen = set()
for i in range(24):
    if i in seen:
        continue
    coset = {SL_MUL[i][d] for d in derived}
    seen |= coset
    cosets.append(coset)
assert len(cosets) == 3 and all(len(c) == 8 for c in cosets), "quotient is not C3"
AB = {}
for ci, coset in enumerate(cosets):
    for g in coset:
        AB[g] = ci
# re-index so that the identity coset is 0 (raw coset labels need not respect
# Z3 addition; the relabeling must come before the homomorphism check)
id_coset = next(ci for ci, c in enumerate(cosets) if SL_IDENT in c)
remap = {id_coset: 0}
others = [ci for ci in range(3) if ci != id_coset]
remap[others[0]] = 1
remap[others[1]] = 2
AB = {g: remap[AB[g]] for g in AB}
for i in range(24):
    for j in range(24):
        assert AB[SL_MUL[i][j]] == (AB[i] + AB[j]) % 3, "AB is not a homomorphism"
print("abelianization map SL(2,3) -> Z3 verified (homomorphism, kernel = derived subgroup)")

G_SL = Group(SL_ELEMS, SL_MUL, SL_INV, SL_IDENT)

# ---------------------------------------------------------------- Stage 0: SL(2,3) alone
print("\n=== Stage 0: SL(2,3) alone (|G|=24, n=48) ===")
print(f"unordered non-identity pairs C(23,2): {23 * 22 // 2}")
GEN_SL = enumerate_generating(G_SL)
print(f"generating trinomials (unordered, normalized): {len(GEN_SL)}")
print(f"Neon claimed 192: match = {len(GEN_SL) == 192}")
KER_L_SL, KER_R_SL, NULL_SL = trinomial_kernels(G_SL, GEN_SL)
hist_sl = Counter(NULL_SL)
print(f"nullity set: {sorted(hist_sl)}")
print(f"nullity histogram: {dict(sorted(hist_sl.items()))}")
print(f"Neon claimed nullity set {{0,6,7,8,16}}: match = {set(hist_sl) == {0, 6, 7, 8, 16}}")

GEN_INDEX_SL = {p: i for i, p in enumerate(GEN_SL)}
STAR_SL = [GEN_INDEX_SL[(SL_INV[u], SL_INV[v]) if SL_INV[u] < SL_INV[v] else (SL_INV[v], SL_INV[u])]
           for (u, v) in GEN_SL]

# full self-pair search on SL(2,3)
best_self_k = -1
best_self_pairs = []
for ia, (u, v) in enumerate(GEN_SL):
    k = pair_k(KER_L_SL, KER_R_SL, STAR_SL, ia, ia)
    if k > best_self_k:
        best_self_k = k
        best_self_pairs = [(ia,)]
    elif k == best_self_k and len(best_self_pairs) < 5:
        best_self_pairs.append((ia,))
print(f"max self-pair k on SL(2,3): {best_self_k} (rate {best_self_k}/48 = {best_self_k / 48:.4f})")
print(f"Neon claimed max self-pair k=24 (50% rate): match = {best_self_k == 24}")
# direct validation of the best self-pairs
for (ia,) in best_self_pairs:
    u, v = GEN_SL[ia]
    kd = G_SL.binary_k_direct(u, v, u, v)
    assert kd == best_self_k, f"direct check mismatch: {kd} != {best_self_k}"
    G_SL.check_orthogonal(u, v, u, v)
print("validation: best self-pairs re-checked by direct binary rank; all match; H_X H_Z^T = 0")

# weight-2 check on the best self-pair, including Neon's (e_I, e_I) vector
def weight2_logicals(G, ua, va, ub, vb):
    """Exact weight-2 logicals. Returns dict 'X'/'Z' -> witness tuple or None.
    X-logicals live in ker H_Z (columns of H_Z); Z-logicals in ker H_X."""
    hx, hz = G.build_H(ua, va, ub, vb)
    hx_basis = rref(hx)
    hz_basis = rref(hz)

    def cols_of(rows):
        cols = [0] * (2 * G.N)
        for g, r in enumerate(rows):
            m = r
            while m:
                lsb = m & -m
                j = lsb.bit_length() - 1
                cols[j] |= 1 << g
                m ^= lsb
        return cols

    out = {}
    for name, rows, other_basis in (("X", hz, hx_basis), ("Z", hx, hz_basis)):
        cols = cols_of(rows)
        found = None
        groups = {}
        for j, c in enumerate(cols):
            groups.setdefault(c, []).append(j)
        done = False
        for js in groups.values():
            for a_i in range(len(js)):
                for b_i in range(a_i + 1, len(js)):
                    vec = (1 << js[a_i]) | (1 << js[b_i])
                    if not in_rowspace(vec, other_basis):
                        found = (js[a_i], js[b_i])
                        done = True
                        break
                if done:
                    break
            if done:
                break
        out[name] = found
    return out

ia0 = best_self_pairs[0][0]
u0, v0 = GEN_SL[ia0]
w2 = weight2_logicals(G_SL, u0, v0, u0, v0)
print(f"weight-2 logicals on best self-pair {GEN_SL[ia0]}: X={w2['X']} Z={w2['Z']}")
# Neon's (e_I, e_I) vector: positions I and I+N
hx0, hz0 = G_SL.build_H(u0, v0, u0, v0)
vec_ii = (1 << SL_IDENT) | (1 << (SL_IDENT + 24))
in_ker_hx = all(((hx0[g] & vec_ii).bit_count() % 2) == 0 for g in range(24))
in_ker_hz = all(((hz0[g] & vec_ii).bit_count() % 2) == 0 for g in range(24))
in_row_hx = in_rowspace(vec_ii, rref(hx0))
in_row_hz = in_rowspace(vec_ii, rref(hz0))
print(f"(e_I,e_I): in ker H_X={in_ker_hx}, in ker H_Z={in_ker_hz}, "
      f"in row H_X={in_row_hx}, in row H_Z={in_row_hz}")
print(f"=> (e_I,e_I) is a Z-logical (ker H_X, not in row H_Z): {in_ker_hx and not in_row_hz}")
print(f"=> (e_I,e_I) is an X-logical (ker H_Z, not in row H_X): {in_ker_hz and not in_row_hx}")

# ---------------------------------------------------------------- automorphism machinery
def gl23_elements():
    """All invertible 2x2 matrices over F3, as tuples."""
    out = []
    for t in itertools.product(range(3), repeat=4):
        if (t[0] * t[3] - t[1] * t[2]) % 3 != 0:
            out.append(t)
    return out

def conj_perms_sl():
    """Distinct conjugation permutations of GL(2,3) on SL(2,3)."""
    perms = set()
    for M in gl23_elements():
        Minv = ((M[3], (-M[1]) % 3, (-M[2]) % 3, M[0]))
        # det(M) may be 2; scale Minv by det^-1 = det (since det^2=1 mod 3)
        det = (M[0] * M[3] - M[1] * M[2]) % 3
        Minv = tuple((det * x) % 3 for x in Minv)
        perm = []
        for s in SL_ELEMS:
            conj = mat_mul(mat_mul(M, s), Minv)
            perm.append(SL_IDX[conj])
        perms.add(tuple(perm))
    return sorted(perms)

CONJ_PERMS = conj_perms_sl()
print(f"\nAut(SL(2,3)) conjugation permutations: {len(CONJ_PERMS)} (expect 24, i.e. S4)")
assert len(CONJ_PERMS) == 24
# closure check on a sample
perm_set = set(CONJ_PERMS)
for p in CONJ_PERMS[:6]:
    for q in CONJ_PERMS[:6]:
        comp = tuple(p[q[i]] for i in range(24))
        assert comp in perm_set, "conjugation perms not closed under composition"
print("conjugation permutations closed under composition (group action verified)")

def product_aut_perms(m):
    """Permutations of G = SL(2,3) x C_m from Aut(SL(2,3)) x Z_m^x.
    Element index g = s*m + r."""
    units = [c for c in range(1, m) if __import__('math').gcd(c, m) == 1]
    perms = set()
    for conj in CONJ_PERMS:
        for c in units:
            perm = []
            for g in range(24 * m):
                s, r = g // m, g % m
                perm.append(conj[s] * m + (c * r) % m)
            perms.add(tuple(perm))
    return sorted(perms)

def orbit_reps_trinomials(indices, perms, gen, gen_index):
    """One representative per orbit of trinomial indices under the permutation
    group `perms` (permutations of group elements; a trinomial (u,v) maps to
    (p[u], p[v]), canonicalized)."""
    idx_set = set(indices)
    seen = set()
    reps = []
    for i in sorted(idx_set):
        if i in seen:
            continue
        orbit = set()
        stack = [i]
        while stack:
            x = stack.pop()
            if x in orbit:
                continue
            orbit.add(x)
            u, v = gen[x]
            for p in perms:
                pu, pv = p[u], p[v]
                a, b = (pu, pv) if pu < pv else (pv, pu)
                y = gen_index.get((a, b))
                if y is not None and y in idx_set and y not in orbit:
                    stack.append(y)
        seen |= orbit
        reps.append(i)
    return reps

# ---------------------------------------------------------------- product groups
def build_product(m):
    N = 24 * m
    elems = [(s, r) for s in range(24) for r in range(m)]
    idx = {e: i for i, e in enumerate(elems)}
    ident = idx[(SL_IDENT, 0)]
    mul = [[0] * N for _ in range(N)]
    for i in range(N):
        si, ri = elems[i]
        for j in range(N):
            sj, rj = elems[j]
            mul[i][j] = idx[(SL_MUL[si][sj], (ri + rj) % m)]
    inv = [0] * N
    for i in range(N):
        si, ri = elems[i]
        inv[i] = idx[(SL_INV[si], (-ri) % m)]
    return Group(elems, mul, inv, ident)

def run_stage(m, k_bar):
    N = 24 * m
    n = 2 * N
    print(f"\n=== Stage m={m}: |G|={N}, n={n}, 15% bar k>={k_bar} ===")
    G = build_product(m)
    print(f"unordered non-identity pairs C({N - 1},2): {(N - 1) * (N - 2) // 2}")
    GEN = enumerate_generating(G)
    print(f"generating trinomials (unordered, normalized): {len(GEN)}")
    # cross-check Neon's fast-count rule against the BFS ground truth
    gen_set = set(GEN)
    if m == 5:
        fast = 0
        for (u0, v0) in GEN_SL:
            for ru in range(5):
                for rv in range(5):
                    if (ru, rv) == (0, 0):
                        continue
                    u = u0 * 5 + ru
                    v = v0 * 5 + rv
                    a, b = (u, v) if u < v else (v, u)
                    if (a, b) in gen_set:
                        fast += 1
        print(f"Neon fast rule (m=5): 192 x 24 = 4608 expected; counted in BFS set: {fast}; "
              f"match = {fast == 4608 and len(GEN) == 4608}")
    if m == 3:
        fast = 0
        for (u0, v0) in GEN_SL:
            for ru in range(3):
                for rv in range(3):
                    # images in C3 x C3: (AB(u0), ru) and (AB(v0), rv); the pair
                    # generates the abelianization iff the 2x2 matrix over F3
                    # has nonzero determinant.
                    M11, M12 = AB[u0], ru
                    M21, M22 = AB[v0], rv
                    det = (M11 * M22 - M12 * M21) % 3
                    if det != 0:
                        u = u0 * 3 + ru
                        v = v0 * 3 + rv
                        a, b = (u, v) if u < v else (v, u)
                        if (a, b) in gen_set:
                            fast += 1
        print(f"Neon fast rule (m=3): 192 x 6 = 1152 expected; counted in BFS set: {fast}; "
              f"match = {fast == 1152 and len(GEN) == 1152}")

    KER_L, KER_R, NULLITY = trinomial_kernels(G, GEN)
    hist = Counter(NULLITY)
    print(f"nullity set: {sorted(hist)}")
    print(f"nullity histogram: {dict(sorted(hist.items()))}")

    GEN_INDEX = {p: i for i, p in enumerate(GEN)}
    STAR = []
    for (u, v) in GEN:
        iu, iv = G.INV[u], G.INV[v]
        a, b = (iu, iv) if iu < iv else (iv, iu)
        STAR.append(GEN_INDEX[(a, b)])

    # validate the kernel-intersection formula on a deterministic sample
    random.seed(20261130 + m)
    sample_idx = random.sample(range(len(GEN)), min(30, len(GEN)))
    for ia in sample_idx[:15]:
        for ib in sample_idx[15:25]:
            ua, va = GEN[ia]
            ub, vb = GEN[ib]
            assert pair_k(KER_L, KER_R, STAR, ia, ib) == G.binary_k_direct(ua, va, ub, vb), \
                f"formula mismatch at {GEN[ia]} x {GEN[ib]}"
            G.check_orthogonal(ua, va, ub, vb)
    print("validation: kernel-intersection k matches direct binary rank on 150 sampled pairs; "
          "H_X H_Z^T = 0 on samples")

    # automorphism-orbit dedup (validated on SL(2,3) alone below in main flow)
    nu_bar = (k_bar + 1) // 2  # need 2*nu >= k_bar
    surv = [i for i, nu in enumerate(NULLITY) if nu >= nu_bar]
    print(f"nullity filter: nu >= {nu_bar} (need 2*nu >= {k_bar}): {len(surv)} survivors of {len(GEN)}")
    perms = product_aut_perms(m)
    expect_perms = 24 * len([c for c in range(1, m) if __import__('math').gcd(c, m) == 1])
    print(f"Aut subgroup permutations: {len(perms)} (expect 24*phi({m}) = {expect_perms})")
    assert len(perms) == expect_perms, "Aut subgroup size mismatch"
    reps = orbit_reps_trinomials(surv, perms, GEN, GEN_INDEX)
    print(f"survivor Aut-orbits: {len(reps)}")

    # pair search: a over orbit reps (descending nullity), b over all survivors;
    # skip when 2*min(nu_a, nu_b) cannot beat best_k
    best_k = -1
    best_pairs = []
    best_self = (-1, None)
    reps_sorted = sorted(reps, key=lambda i: -NULLITY[i])
    pairs_tested = 0
    for ia in reps_sorted:
        if 2 * NULLITY[ia] <= best_k:
            break
        for ib in surv:
            if 2 * min(NULLITY[ia], NULLITY[ib]) <= best_k:
                continue
            pairs_tested += 1
            k = pair_k(KER_L, KER_R, STAR, ia, ib)
            if ia == ib and k > best_self[0]:
                best_self = (k, ia)
            if k > best_k:
                best_k = k
                best_pairs = [(k, ia, ib)]
            elif k == best_k and len(best_pairs) < 5:
                best_pairs.append((k, ia, ib))
    print(f"pairs tested (dedup + nullity pruning): {pairs_tested}")
    if pairs_tested == 0:
        bound = 2 * max(NULLITY)
        print(f"maximum k over generating-trinomial pairs: <= {bound} (proven filter bound; "
              f"max nullity {max(NULLITY)}; no pair can reach {k_bar})")
        print(f"best rate k/n: <= {bound}/{n} = {bound / n:.4f} ({bound / n * 100:.2f}%)")
        print(f"15% bar (k >= {k_bar}): reached = False")
        print("best self-pair k: n/a (no survivors passed the nullity filter)")
        best_k = bound  # upper bound only, not an achieved value
    else:
        print(f"maximum k over generating-trinomial pairs: {best_k}")
        print(f"best rate k/n: {best_k}/{n} = {best_k / n:.4f} ({best_k / n * 100:.2f}%)")
        print(f"15% bar (k >= {k_bar}): reached = {best_k >= k_bar}")
        print(f"best self-pair k: {best_self[0]}")
    print("top pairs (k, a = 1+u+v, b = 1+u+v):")
    for (k, ia, ib) in best_pairs:
        print(f"  k={k}  a={GEN[ia]}  b={GEN[ib]}")
    for (k, ia, ib) in best_pairs:
        ua, va = GEN[ia]
        ub, vb = GEN[ib]
        kd = G.binary_k_direct(ua, va, ub, vb)
        assert kd == k, f"direct check mismatch: {kd} != {k}"
        G.check_orthogonal(ua, va, ub, vb)
    print("validation: top pairs re-checked by direct binary rank; all match")
    return G, GEN, best_k, best_pairs, k_bar, n, pairs_tested

# ---------------------------------------------------------------- distance sieve (weights 2 and 4, all splits)
def distance_gt4(G, ua, va, ub, vb):
    """Certify d > 4 (or find a weight-2/4 logical). d is even for odd-weight
    trinomials, so weights 1 and 3 are impossible. Returns dict with
    'X'/'Z' -> None (no logical of weight <= 4) or (weight, witness tuple)."""
    N = G.N
    hx, hz = G.build_H(ua, va, ub, vb)
    hx_basis = rref(hx)
    hz_basis = rref(hz)

    def cols_of(rows):
        cols = [0] * (2 * N)
        for g, r in enumerate(rows):
            m = r
            while m:
                lsb = m & -m
                j = lsb.bit_length() - 1
                cols[j] |= 1 << g
                m ^= lsb
        return cols

    def check_kernel(Hcols_left, Hcols_right, other_basis, label):
        """Find a weight-2 or weight-4 vector in ker of the matrix whose columns
        are Hcols_left ++ Hcols_right, outside the given rowspace.
        Returns None or (weight, witness)."""
        # weight 2: equal columns (any split)
        cols = Hcols_left + Hcols_right
        groups = {}
        for j, c in enumerate(cols):
            groups.setdefault(c, []).append(j)
        for js in groups.values():
            for a_i in range(len(js)):
                for b_i in range(a_i + 1, len(js)):
                    vec = (1 << js[a_i]) | (1 << js[b_i])
                    if not in_rowspace(vec, other_basis):
                        return (2, (js[a_i], js[b_i]))
        # weight 4: build pair-XOR tables for both blocks
        def pair_xors(cs):
            d = defaultdict(list)
            for i in range(len(cs)):
                for j in range(i + 1, len(cs)):
                    d[cs[i] ^ cs[j]].append((i, j))
            return d
        def triple_xors(cs):
            d = defaultdict(list)
            for i in range(len(cs)):
                for j in range(i + 1, len(cs)):
                    xij = cs[i] ^ cs[j]
                    for k in range(j + 1, len(cs)):
                        d[xij ^ cs[k]].append((i, j, k))
            return d
        Lpairs = pair_xors(Hcols_left)
        Rpairs = pair_xors(Hcols_right)
        # (4,0): two disjoint pairs in the left block with equal XOR
        for x, plist in Lpairs.items():
            for a_i in range(len(plist)):
                for b_i in range(a_i + 1, len(plist)):
                    p, q = plist[a_i], plist[b_i]
                    if len({p[0], p[1], q[0], q[1]}) == 4:
                        vec = (1 << p[0]) | (1 << p[1]) | (1 << q[0]) | (1 << q[1])
                        if not in_rowspace(vec, other_basis):
                            return (4, tuple(sorted((p[0], p[1], q[0], q[1]))))
        # (0,4): same in the right block
        for x, plist in Rpairs.items():
            for a_i in range(len(plist)):
                for b_i in range(a_i + 1, len(plist)):
                    p, q = plist[a_i], plist[b_i]
                    if len({p[0], p[1], q[0], q[1]}) == 4:
                        vec = ((1 << (N + p[0])) | (1 << (N + p[1])) |
                               (1 << (N + q[0])) | (1 << (N + q[1])))
                        if not in_rowspace(vec, other_basis):
                            return (4, tuple(sorted((N + p[0], N + p[1], N + q[0], N + q[1]))))
        # (2,2): pair XOR in left equals pair XOR in right
        for x, plist in Lpairs.items():
            if x in Rpairs:
                for p in plist:
                    for q in Rpairs[x]:
                        vec = (1 << p[0]) | (1 << p[1]) | (1 << (N + q[0])) | (1 << (N + q[1]))
                        if not in_rowspace(vec, other_basis):
                            return (4, (p[0], p[1], N + q[0], N + q[1]))
        # (3,1): triple XOR in left equals a single column in right
        Ltriples = triple_xors(Hcols_left)
        for j, c in enumerate(Hcols_right):
            if c in Ltriples:
                for t in Ltriples[c]:
                    vec = (1 << t[0]) | (1 << t[1]) | (1 << t[2]) | (1 << (N + j))
                    if not in_rowspace(vec, other_basis):
                        return (4, (t[0], t[1], t[2], N + j))
        # (1,3): single column in left equals triple XOR in right
        Rtriples = triple_xors(Hcols_right)
        for i, c in enumerate(Hcols_left):
            if c in Rtriples:
                for t in Rtriples[c]:
                    vec = (1 << i) | (1 << (N + t[0])) | (1 << (N + t[1])) | (1 << (N + t[2]))
                    if not in_rowspace(vec, other_basis):
                        return (4, (i, N + t[0], N + t[1], N + t[2]))
        return None

    col_x = cols_of(hx)
    col_z = cols_of(hz)
    # X-logicals: ker H_Z \ row H_X ; H_Z columns = [R(b)^T | L(a)^T]
    rx = check_kernel(col_z[:N], col_z[N:], hx_basis, "X")
    # Z-logicals: ker H_X \ row H_Z ; H_X columns = [L(a) | R(b)]
    rz = check_kernel(col_x[:N], col_x[N:], hz_basis, "Z")
    return {"X": rx, "Z": rz}

# ---------------------------------------------------------------- main
if __name__ == "__main__":
    # Validate the Aut-orbit dedup against the full search on SL(2,3) alone.
    surv_sl = [i for i, nu in enumerate(NULL_SL)]
    def orbit_reps_sl(indices):
        idx_set = set(indices)
        seen = set()
        reps = []
        for i in sorted(idx_set):
            if i in seen:
                continue
            orbit = set()
            stack = [i]
            while stack:
                x = stack.pop()
                if x in orbit:
                    continue
                orbit.add(x)
                # orbit of a trinomial (u,v) under conjugation: apply perm to both
                for p in CONJ_PERMS:
                    a, b = GEN_SL[x]
                    pa, pb = p[a], p[b]
                    y = GEN_INDEX_SL[(pa, pb) if pa < pb else (pb, pa)]
                    if y in idx_set and y not in orbit:
                        stack.append(y)
            seen |= orbit
            reps.append(i)
        return reps
    reps_sl = orbit_reps_sl(surv_sl)
    print(f"\nSL(2,3) survivor Aut-orbits: {len(reps_sl)} (of {len(surv_sl)} trinomials)")
    best_full = -1
    for ia in range(len(GEN_SL)):
        for ib in range(len(GEN_SL)):
            k = pair_k(KER_L_SL, KER_R_SL, STAR_SL, ia, ib)
            if k > best_full:
                best_full = k
    best_dedup = -1
    for ia in reps_sl:
        for ib in surv_sl:
            k = pair_k(KER_L_SL, KER_R_SL, STAR_SL, ia, ib)
            if k > best_dedup:
                best_dedup = k
    print(f"SL(2,3) full pair search max k: {best_full}; orbit-dedup max k: {best_dedup}; "
          f"match = {best_full == best_dedup}")
    assert best_full == best_dedup, "orbit dedup changed the maximum k"

    results = {}
    for m, k_bar in ((3, 22), (5, 36)):
        G, GEN, best_k, best_pairs, k_bar, n, pairs_tested = run_stage(m, k_bar)
        results[m] = (G, GEN, best_k, best_pairs, k_bar, n)
        # distance sieve on every rate hit (top pairs if they reach the bar)
        hits = [(k, ia, ib) for (k, ia, ib) in best_pairs if k >= k_bar]
        if hits:
            print(f"\ndistance sieve (exact, weights 2 and 4) on {len(hits)} rate hit(s), m={m}:")
            for (k, ia, ib) in hits:
                ua, va = GEN[ia]
                ub, vb = GEN[ib]
                res = distance_gt4(G, ua, va, ub, vb)
                print(f"  k={k} a={GEN[ia]} b={GEN[ib]}: X-logical<={4}: {res['X']}  "
                      f"Z-logical<={4}: {res['Z']}  => d>4: {res['X'] is None and res['Z'] is None}")
        else:
            if pairs_tested == 0:
                print(f"\nno rate hits at m={m} (filter bound {best_k} < {k_bar}; "
                      f"no pairs tested); no distance sieve needed")
            else:
                print(f"\nno rate hits at m={m} (best k={best_k} < {k_bar}); no distance sieve needed")

    print("\ndone.")
