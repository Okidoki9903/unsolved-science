"""Exact GF(2) residual obstruction. Run with Python 3.10+ and NumPy 2."""
from itertools import combinations
import json

import numpy as np

from component import PRIOR


def require(test):
    if not test:
        raise AssertionError("Unexpected certificate result")


def insert(pivots, x):
    while x:
        i = x.bit_length() - 1
        if not pivots[i]:
            pivots[i] = x
            return 1
        x ^= pivots[i]
    return 0


def rank(rows):
    pivots = [0] * 8
    return sum(insert(pivots, int(x)) for x in rows)


def inverse(rows):
    n = len(rows)
    a = [x | (1 << (j + n)) for j, x in enumerate(rows)]
    for i in range(n):
        j = next(j for j in range(i, n) if a[j] >> i & 1)
        a[i], a[j] = a[j], a[i]
        for j in range(n):
            if j != i and a[j] >> i & 1:
                a[j] ^= a[i]
    return [v >> n for v in a]


def transpose(rows):
    return [sum(((x >> j) & 1) << i for i, x in enumerate(rows))
            for j in range(len(rows))]


def table(columns):
    """All XOR sums in increasing order of the subset bit mask."""
    a = np.zeros(1, dtype=columns.dtype)
    for v in columns:
        a = np.concatenate((a, a ^ v))
    return a


def tensor():
    entries = json.loads((PRIOR / "residual_8x8x8.json").read_text(encoding="utf-8"))["core_entries"]
    F = np.zeros((8, 8, 8), dtype=np.int32)
    for a, b, c, w in entries:
        F[a, b, c] = w % 2
    # Invertible changes on the second and third contraction variables.
    for axis, basis in [(1, [14, 94, 12, 24, 126, 4, 65, 128]),
                        (2, [37, 39, 70, 62, 5, 86, 36, 255])]:
        require(rank(basis) == 8)
        F = np.moveaxis(np.tensordot(bits[basis], F, axes=(1, axis)), 0, axis) % 2
    return F


def slices(F, axis):
    f = np.transpose(F, (axis, (axis+1) % 3, (axis+2) % 3))
    return ((np.tensordot(bits, f, axes=1) % 2) @ (1 << np.arange(8))).tolist()


def extend(spaces):
    """Add a new least representative above every point of the old space."""
    parts = []
    for i in range(0, len(spaces), 256):
        s = spaces[i:i+256]
        y = np.arange(1, 256, dtype=np.uint8)
        keep = y > s.max(axis=1)[:, None]
        for col in s.T:
            keep &= (y ^ col[:, None]) > y
        j, k = np.where(keep)
        t = y[k, None]
        parts.append(np.hstack((s[j], t, s[j] ^ t)))
    return np.vstack(parts)


def quad_basis(planes):
    """Use the first independent point evaluations as coordinates for q."""
    pivots = [0] * 36
    rows = [Q[x] for g in planes for x in g if insert(pivots, Q[x])]
    free = 36 - len(rows)
    rows.extend(1 << j for j in range(36) if insert(pivots, 1 << j))
    require(len(rows) == 36)
    return np.array(transpose(inverse(rows)), dtype=np.uint64), free


def lower(A, lam):
    q = np.bitwise_count(A[:, None] & qrows) % 2
    return (R + (M[:, lam] + 2*q - R) % 4).astype(np.uint8)


def exclude_odd(G, spaces):
    n = 0
    for lam in range(1, 256):
        hit = M[G, lam].any(axis=1)
        v, free = quad_basis(G[hit])
        A = table(v[36-free:])
        n += len(A)
        L = lower(A, lam)
        for s in spaces[:280].reshape(-1, 20, 15):
            L = L[(L[:, s].sum(axis=2) <= 120).all(axis=1)]
            if not len(L):
                break
        require(not len(L))
    print("Nonzero parity vectors excluded", 255, "quadratics checked", n)


def evaluate(v, A):
    """Evaluate a binary linear map on 36-bit indices in three table lookups."""
    return (table(v[:12])[A & 4095] ^ table(v[12:24])[(A >> 12) & 4095]
            ^ table(v[24:])[A >> 24])


def even_candidates(G, spaces):
    # Only the order of enumeration depends on this permutation.
    g = G[[0, 1, 8, 14, 2, 3, 9, 13, 4, 5, 10, 15, 6, 7, 11, 12]]
    v, free = quad_basis(g)
    A = np.zeros(1, dtype=np.uint64)
    used = 0
    for points in g:
        masks = np.bitwise_count(v[:, None] & qrows[points]) % 2
        codes = (masks @ (1 << np.arange(7))).astype(np.uint8)
        end = max(used, int(np.flatnonzero(codes)[-1]) + 1)
        extra = np.arange(1 << (end - used), dtype=np.uint64) << used
        A = (A[:, None] ^ extra).ravel()
        used = end
        A = A[np.bitwise_count(evaluate(codes, A)) <= 2]
    require(used + free == 36)
    print("Even restrictions", len(A), "quadratics", len(A) << free)
    # For each of the 280 heaviest spaces, apply the 120 bound by popcount.
    # Each possible mismatch from the least even rank bound costs two.
    maps = []
    for s in spaces[:280]:
        bits15 = (1 << np.arange(15)).astype(np.uint16)
        u = (((qrows[s, None] >> np.arange(36, dtype=np.uint64)) & 1).T @ bits15)
        offset = ((R0[s] // 2) % 2) @ bits15
        require(R0[s].sum() == 108)
        maps.append((u.astype(np.uint16), int(offset)))
    out = []
    for j in range(1 << free):
        a = evaluate(v, A ^ (j << used))
        for u, offset in maps:
            a = a[np.bitwise_count(evaluate(u, a) ^ offset) <= 6]
        out.append(a)
    return np.concatenate(out)


def saturated(L, spaces, bound):
    """Return valid rows, permitted column masks and points forced to w=L."""
    valid = np.ones(len(L), dtype=bool)
    allowed = np.ones_like(L, dtype=bool)
    tight = np.zeros_like(allowed)
    batch = 16 if len(L) > 1000 else 128
    for i in range(0, len(spaces), batch):
        s = spaces[i:i+batch]
        z = L[:, s].sum(axis=2, dtype=np.uint16)
        valid &= z.max(axis=1) <= bound
        p, k = np.where(z == bound)
        if len(k):
            tight[p[:, None], s[k]] = True
            misses = ~M[s].any(axis=1)
            j, a = np.where(misses[k])
            allowed[p[j], a] = False
    return valid, allowed, tight


def space_mask(rows):
    return sum(1 << v for v in set(table(np.array(rows, dtype=np.uint8)).tolist()) if v)


def support_ok(H, allowed, tight):
    pivots = [0] * 8
    indices = np.flatnonzero(tight & (R < 8)).tolist()
    for a in np.flatnonzero(allowed).tolist():
        left = right = -1
        for x in indices:
            if (x & a).bit_count() & 1:
                b, c = H[x]
                left &= b
                right &= c
                if not left or not right:
                    break
        else:
            insert(pivots, a)
            if all(pivots):
                return True
    return False


def refine(A, S3, S4, matrices):
    L = lower(A, 0)
    spaces = [(S4[R0[S4].sum(axis=1) >= 102], 120),
              (S3[R0[S3].sum(axis=1) >= 46], 60),
              (S4[R0[S4].sum(axis=1) == 100], 120)]
    H = [[(space_mask(m), space_mask(transpose(m))) for m in ss] for ss in matrices]
    allowed = np.ones_like(L, dtype=bool)
    tight = np.zeros_like(allowed)
    for s, bound in spaces:
        valid, cols, points = saturated(L, s, bound)
        allowed &= cols
        tight |= points & (L == R)
        # Retain a case if it can survive on even one of the three axes.
        keep = [i for i in np.flatnonzero(valid)
                if any(support_ok(h, allowed[i], tight[i]) for h in H)]
        A, L, allowed, tight = (v[keep] for v in (A, L, allowed, tight))
        print("After", len(s), "spaces of size", s.shape[1]+1, "remaining", len(A))
    keep = []
    for i, l in enumerate(L):
        if A[i] == 0:
            continue  # A doubly-even binary code is self-orthogonal.
        x = (R >= 6) & (l >= 8)
        if l[x].sum() <= 15 * M[x].sum(axis=0).max():
            keep.append(i)
    print("After self-orthogonality and subset bounds", len(keep))
    return L[keep]


def compatible(ss, V, X, weights):
    # D[x,b,c] = c^T M_x^{-1} b for the cyclic order of this mode.
    Z = np.array([table(np.array(transpose(inverse(ss[x])), dtype=np.uint8))[V]
                  for x in X])
    D = np.packbits(M[Z][:, :, V], axis=2)
    result = np.zeros((len(V), len(V), D.shape[2]), dtype=np.uint8)
    for l in weights:
        for j, a in enumerate(V):
            active = (l[X] == 8) & (M[X, a] == 1)
            result[j] |= np.bitwise_and.reduce(D[active], axis=0)
    return np.unpackbits(result, axis=2, count=len(V)).astype(bool)


def check_span(F, matrices, G, L):
    require(len(L) == 24 and (L[:, G].sum(axis=2) == 60).all())
    X = np.unique(G)
    V = np.flatnonzero(M[G].any(axis=1).all(axis=0))
    allowed = np.ones((len(V),)*3, dtype=bool)
    for axis, ss in enumerate(matrices):
        U = compatible(ss, V, X, L)
        allowed &= np.transpose(U, tuple((i-axis) % 3 for i in range(3)))
    pivots = [0] * 512
    for i, j, k in zip(*np.where(allowed)):
        a, b, c = int(V[i]), int(V[j]), int(V[k])
        bc = sum(c << (8*t) for t in range(8) if b >> t & 1)
        insert(pivots, sum(bc << (64*t) for t in range(8) if a >> t & 1))
    dim = sum(bool(v) for v in pivots)
    target = sum(1 << int(i) for i in np.flatnonzero(F))
    require(insert(pivots, target))
    print("Possible triples", allowed.sum(), "span", dim, "with target", dim+1)
    print("PASS  GF(2) rank of the residual is at least 16")


if __name__ == "__main__":
    bits = (np.arange(256, dtype=np.int32)[:, None] >> np.arange(8)) & 1
    M = ((bits @ bits.T) % 2).astype(np.int16)
    F = tensor()
    matrices = [slices(F, i) for i in range(3)]
    R = np.array(list(map(rank, matrices[0])), dtype=np.int16)
    require(min(R[1:]) > 0 and all(np.array_equal(R, list(map(rank, ss))) for ss in matrices))
    R0 = R + R % 2
    Q = [sum(1 << i for i, (j, k) in enumerate(combinations(range(9), 2))
             if (x >> j) & (x >> k) & 1) for x in range(256, 512)]
    qrows = np.array(Q, dtype=np.uint64)
    S3 = extend(extend(np.arange(1, 256, dtype=np.uint8)[:, None]))
    S4 = extend(S3)
    S4 = S4[np.argsort(-R0[S4].sum(axis=1), kind="stable")]
    G = S3[(R[S3] == 8).all(axis=1)]
    require(len(G) == 16 and len(S3) == 97155 and len(S4) == 200787)
    exclude_odd(G, S4)
    A = even_candidates(G, S4)
    print("After the 280 heaviest spaces", len(A))
    L = refine(A, S3, S4, matrices)
    check_span(F, matrices, G, L)
