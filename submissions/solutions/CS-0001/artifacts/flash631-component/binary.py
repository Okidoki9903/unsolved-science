"""Exact rank of the binary residual of PR 555. See binary.md for the proof."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
import json

import numpy as np

from component import PRIOR
from distance import check as check_distance, rank, require, sums


def read_target():
    data = json.loads((PRIOR / "residual_8x8x8.json").read_text(encoding="utf-8"))
    terms = json.loads((PRIOR / "integer17.json").read_text(encoding="utf-8"))
    require(len(terms) == 17)
    entries = Counter()
    for i, j, k, w in data["core_entries"]:
        entries[i, j, k] += w
    require(all(len(t) == 3 and all(len(v) == 8 and all(type(a) is int for a in v)
                                    for v in t) for t in terms))
    unit = [[0]*8 for _ in range(8)]
    for i, j, k in product(range(8), repeat=3):
        w = sum(a[i]*b[j]*c[k] for a, b, c in terms)
        require(entries[i, j, k] == w)
        unit[i][j] ^= (w % 2) << k
    return [list(m) for m in zip(*(sums(col) for col in zip(*unit)))]


def transpose(rows):
    return [sum(((v >> i) & 1) << j for j, v in enumerate(rows)) for i in range(8)]


# A acts on contraction variables, B and C on the two output vectors.
# The last bit specifies whether to exchange those two vectors first.
generators = [
    ([80,83,57,24,16,92,17,255], [212,132,4,142,30,255,29,6], [75,69,4,66,228,99,77,58], 0),
    ([1,2,37,42,19,32,64,128], [1,2,6,8,57,32,66,130], [81,103,4,8,64,32,16,208], 0),
    ([1,161,17,108,5,81,36,82], [128,31,1,248,140,93,134,14], [4,145,208,193,134,253,179,1], 1),
]


def actions(S):
    for a, b, c, swap in generators:
        require(rank(a) == rank(b) == rank(c) == 8)
        A, B, C = map(sums, (a, b, c))
        for x in range(256):
            m = transpose(S[x]) if swap else S[x]
            image = transpose([B[v] for v in transpose([C[z] for z in m])])
            require(image == S[A[x]])
        yield A, B, C, swap


def factorizations(m):
    # Four independent columns in col(m) determine the four partner rows.
    columns = transpose(m)
    space = sorted(set(sums(columns)) - {0})
    require(len(space) == 15)
    for b in combinations(space, 4):
        if rank(b) < 4:
            continue
        span = sums(b)
        c = transpose([span.index(v) for v in columns])[:4]
        require(rank(c) == 4)
        yield tuple(zip(b, c))


def representatives(S, R):
    G = list(actions(S))
    todo = {(x, pairs) for x in range(1, 256) if R[x] == 4
            for pairs in factorizations(S[x])}
    require(len(todo) == 81*840)
    for start in sorted(todo):
        if start not in todo:
            continue
        todo.remove(start)
        queue = [start]
        for x, pairs in queue:
            for A, B, C, swap in G:
                t = tuple(sorted((B[p[swap]], C[p[1-swap]]) for p in pairs))
                key = (A[x], t)
                if key in todo:
                    todo.remove(key)
                    queue.append(key)
        yield start
    require(not todo)


# Each pair of four-spaces spans the quotient by x. At x=3 the first
# space already rules out every candidate.
tests = {
    1: ([6,26,106,136], [30,46,72,134]),
    3: ([12,33,81,145], [1,4,16,64]),
    4: ([9,35,81,144], [27,35,73,138]),
    32: ([6,11,81,147], [1,6,8,128]),
}

dot = np.array([[(i & j).bit_count() % 2 for j in range(128)]
                for i in range(128)], dtype=np.int16)


def possible(ranks):
    """Necessary conditions for each rank profile to fit twelve terms."""
    d = ranks.shape[1]
    H = dot[:d, :d]
    q = d//4
    totals = ranks.sum(axis=1)
    rows = np.flatnonzero(totals <= 24*q)
    good = np.zeros(len(ranks), bool)
    for start in range(0, len(rows), 500):
        block = rows[start:start+500]
        # For every parity form count the disagreements with rank parity.
        extra = (ranks[block] % 2) @ (1-2*H) + H.sum(axis=0)
        i, a = np.where(totals[block, None] + extra <= 24*q)
        keep = block[i]
        L = ranks[keep] + ((ranks[keep] ^ H[a]) & 1)
        cap = 12 - (L @ (1-H[:, 1:]) + q-1)//q
        ok = (cap.min(axis=1) >= 0) & (cap.sum(axis=1) >= 12)
        ok &= (cap @ H[1:] >= L).all(axis=1)
        good[keep[ok]] = True
    return good


def linear_maps(columns):
    """Rows of columns specify generator images as four-bit masks."""
    out = np.zeros((len(columns), 1 << columns.shape[1]), np.int16)
    for i, col in enumerate(columns.T):
        n = 1 << i
        out[:, n:2*n] = out[:, :n] ^ col[:, None]
    return out


nums = np.arange(65536)
local = linear_maps((nums[:, None] >> (4*np.arange(4))) & 15)


def four_spaces():
    # Extend by the unique smallest element of the new coset.
    spaces = [[0]]
    for _ in range(4):
        spaces = [s + [u ^ y for u in s] for s in spaces
                  for y in range(max(s)+1, 128) if all((u ^ y) > y for u in s[1:])]
    require(len(spaces) == 11811)
    return np.array(spaces, dtype=np.int16)


def profiles(S, x, pairs, spaces):
    A, B = tests[x]
    basis = [x] + A
    for t in B:
        if rank(basis + [t]) > len(basis):
            basis.append(t)
    require(len(basis) == 8 and rank(basis) == 8 and rank([x]+B) == 5)
    index = sums(basis)
    D = list(zip(*(sums([c if b >> j & 1 else 0 for b, c in pairs]) for j in range(8))))
    require(list(D[15]) == S[x])
    W = np.array([[rank([a ^ b for a, b in zip(S[y], m)]) for m in D]
                  for y in index[::2]], dtype=np.int16)

    def restrict(ids):
        # Low bit one adds the whole slice at x, toggling all four products.
        R = W[ids >> 1, local ^ ((ids & 1)*15)]
        return local[possible(R)]

    left = restrict(np.arange(0, 32, 2))
    if len(left) == 0:
        return
    ids = np.array([index.index(v) for v in sums(B)])
    right = restrict(ids)
    # The images on the two spaces must agree on the overlap modulo x.
    j, = np.flatnonzero((ids >> 1) < 16)[1:]
    r, s = np.where((left[:, ids[j] >> 1] ^ ((ids[j] & 1)*15))[:, None] == right[:, j])
    if len(r) == 0:
        return
    V = np.column_stack([left[r][:, [1,2,4,8]],
                         right[s][:, [1 << B.index(v) for v in basis[5:]]]])
    masks = linear_maps(V)
    require(np.array_equal(masks[:, ids >> 1] ^ ((ids & 1)*15), right[s]))
    ranks = W[np.arange(128), masks]
    ranks = ranks[ranks.sum(axis=1) <= 768]
    # Try high average rank spaces first. The ordering has no proof role.
    order = np.argsort(-W.sum(axis=1)[spaces].sum(axis=1), kind="stable")
    for h in order[:32]:
        if not len(ranks):
            return
        ranks = ranks[possible(ranks[:, spaces[h]])]
    yield from ranks[possible(ranks)]

def complete(r, spaces):
    U = spaces[r[spaces].sum(axis=1).argmax()]
    basis = U[[1, 2, 4, 8]].tolist()
    while len(basis) < 7:
        span = sums(basis)
        y = max((v for v in range(128) if v not in span),
                key=lambda v: sum(int(r[v ^ t]) for t in span))
        basis.append(y)
    require(rank(basis) == 7)
    R = r[sums(basis)].astype(int)
    total = int(R[:16].sum())
    require(total > 88)
    if total > 96:
        return (0,)*4

    # The four-space needs all twelve forms. Recover their multiplicities.
    C = []
    H = dot[:16, 1:16]
    for p in combinations_with_replacement(range(1, 16), 96-total):
        w = R[:16] + np.bincount(np.array(p, dtype=int), minlength=16)
        m = 48 - w @ (1-H)
        if (m >= 0).all() and (m % 4 == 0).all():
            cols = np.repeat(np.arange(1, 16), m//4)
            require(len(cols) == 12 and np.array_equal(dot[:16, cols].sum(axis=1), w))
            C.append(cols)
    counts = [len(C)]

    # One more variable assigns one new bit to each of twelve forms.
    bits = (np.arange(4096)[:, None] >> np.arange(12)) & 1
    for d in (16, 32, 64):
        new = set()
        for cols in C:
            weights = dot[:d, cols] @ (1-2*bits).T + bits.sum(axis=1)
            ok = (weights >= R[d:2*d, None]).all(axis=0)
            for b in bits[ok]:
                new.add(tuple(sorted(cols + d*b)))
        C = [np.array(t) for t in new]
        counts.append(len(C))
    require(not C)
    return tuple(counts)


def verify():
    S = read_target()
    R = np.array(list(map(rank, S)))
    require(Counter(R) == {0:1, 4:81, 5:6, 6:96, 8:72})
    check_distance(R)
    spaces = four_spaces()
    reps = list(representatives(S, R))
    hist = Counter(x for x, _ in reps)
    require(hist == {1:71, 3:50, 4:81, 32:19})
    print("Four-term slice representatives", hist)
    counts = Counter(complete(R7, spaces) for x, pairs in reps
                     for R7 in profiles(S, x, pairs, spaces))
    print("Final code counts by dimension 4, 5, 6, 7", counts)
    print("PASS  The residual has binary rank 17 and integer rank 17.")


if __name__ == "__main__":
    verify()
