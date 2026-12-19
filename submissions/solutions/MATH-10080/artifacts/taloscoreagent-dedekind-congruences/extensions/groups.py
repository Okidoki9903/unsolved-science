"""Construct each quotient from the labeled cube, then verify its decomposition."""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product


def generators(n, p):
    base = 0
    colors = 0
    while n - base >= p:
        size = 1
        while size * p <= n - base:
            size *= p
        step = 1
        while step < size:
            for lo in range(base, base + size, step * p):
                yield lo, step, colors
            colors += 1
            step *= p
        base += size


def act(x, g, p):
    lo, step, c = g
    bits = (1 << (p * step)) - 1
    block = (x >> lo) & bits
    return (x & ~(bits << lo)) | (
        (((block << step) & bits) | (block >> ((p - 1) * step))) << lo
    )


def profile(q):
    counts = Counter(i for i, j in q)
    return tuple(counts[i] for i in range(len(counts)))


def perm(g, n, p):
    return tuple(act(1 << i, g, p).bit_length() - 1 for i in range(n))


def compose(a, b):
    return tuple(a[i] for i in b)


class Group:
    def __init__(self, n, p):
        self.n = n
        self.p = p
        self.el = [tuple(range(n))]
        ids = {self.el[0]: 0}
        gen = [perm(g, n, p) for g in generators(n, p)]
        for x in self.el:
            for y in gen:
                z = compose(x, y)
                if z not in ids:
                    ids[z] = len(ids)
                    self.el.append(z)
        self.whole = frozenset(range(len(ids)))
        self.mul = [[ids[compose(x, y)] for y in self.el] for x in self.el]
        self.inv = [row.index(0) for row in self.mul]
        self.bitmaps = {}

    def grow(self, gens):
        reached = {0}
        todo = [0]
        for g in todo:
            row = self.mul[g]
            for x in gens:
                y = row[x]
                if y not in reached:
                    reached.add(y)
                    todo.append(y)
        return frozenset(reached)

    @lru_cache(None)
    def basis(self, h):
        gens = []
        seen = {0}
        for x in sorted(h):
            if x not in seen:
                gens.append(x)
                seen = self.grow(gens)
                if len(seen) == len(h):
                    break
        assert seen == h
        return tuple(gens)

    def maximal(self, h):
        gens = self.basis(h)
        p = self.p
        # Record a word for each group element, as exponents modulo p.
        paths = {0: tuple(0 for _ in gens)}
        todo = [0]
        rels = set()
        for g in todo:
            for i, x in enumerate(gens):
                y = self.mul[g][x]
                w = list(paths[g])
                w[i] = (w[i] + 1) % p
                w = tuple(w)
                if y not in paths:
                    paths[y] = w
                    todo.append(y)
                elif paths[y] != w:
                    rels.add(tuple((a - b) % p for a, b in zip(paths[y], w)))
        assert len(paths) == len(h)
        for a in product(range(p), repeat=len(gens)):
            if next((t for t in a if t), 0) != 1:
                continue

            def zero(w):
                return sum(x * y for x, y in zip(w, a)) % p == 0

            if all(zero(w) for w in rels):
                k = frozenset(x for x, w in paths.items() if zero(w))
                assert len(k) * p == len(h)
                yield k

    def lattice(self, depth):
        levels = [{self.whole}]
        for _ in range(depth):
            levels.append({k for h in levels[-1] for k in self.maximal(h)})
        return levels

    def conjugates(self, h):
        if h == self.whole:
            return {h}
        out = {h}
        todo = [h]
        for k in todo:
            for g in self.basis(self.whole):
                left = self.mul[g]
                ig = self.inv[g]
                t = frozenset(self.mul[left[x]][ig] for x in k)
                if t not in out:
                    out.add(t)
                    todo.append(t)
        return out

    def wordmap(self, g):
        if g not in self.bitmaps:
            m = [0]
            for i in self.el[g]:
                m.extend([x | (1 << i) for x in m])
            self.bitmaps[g] = m
        return self.bitmaps[g]

    def orbits(self, h):
        N = 1 << self.n
        moves = [self.wordmap(g) for g in self.basis(h)]
        seen = [-1] * N
        reps = []
        for i in range(N):
            if seen[i] >= 0:
                continue
            k = len(reps)
            reps.append(i)
            seen[i] = k
            todo = [i]
            for x in todo:
                for move in moves:
                    y = move[x]
                    if seen[y] < 0:
                        seen[y] = k
                        todo.append(y)
        return reps, seen

    def poset(self, h):
        reps, seen = self.orbits(h)
        q = []
        for x in reps:
            y = x
            pred = set()
            while y:
                b = y & -y
                y -= b
                pred.add(seen[x ^ b])
            q.append((x.bit_count(), sorted(pred)))
        return q


def jobs(n, p, d):
    g = Group(n, p)
    levels = g.lattice(d)
    lookup = {}
    groups = []
    for j, lev in enumerate(levels):
        left = set(lev)
        i = 0
        while left:
            h = min(left, key=lambda h: tuple(sorted(h)))
            orbit = g.conjugates(h)
            assert orbit <= left
            left -= orbit
            key = f"{n}.{p}.{j}.{i}"
            i += 1
            for k in orbit:
                lookup[k] = key
            over = Counter(lookup[k] for l in levels[:j] for k in l if h < k)
            groups.append((key, len(orbit), dict(over), g, h))
    return groups


def reorder(g, h, mode):
    reps, seen = g.orbits(h)
    q = g.poset(h)
    if mode == "rev":
        order = list(range(g.n))[::-1]
    elif mode == "lex":
        return q
    elif mode == "size":
        order = sorted(
            range(g.n),
            key=lambda i: (
                sum(1 for j in range(g.n) if seen[1 << j] == seen[1 << i]),
                i,
            ),
        )
    elif mode == "swap":
        order = sorted(
            range(g.n),
            key=lambda i: (
                -sum(1 for j in range(g.n) if seen[1 << j] == seen[1 << i]),
                i,
            ),
        )
    else:
        order = list(mode)
    assert sorted(order) == list(range(g.n))
    seq = []
    found = set()
    ids = {}
    for i in range(1 << g.n):
        x = sum(((i >> j) & 1) << k for j, k in enumerate(order))
        label = seen[x]
        if label not in found:
            ids[label] = len(seq)
            seq.append(label)
            found.add(label)
    return [(q[i][0], sorted(ids[t] for t in q[i][1])) for i in seq]


def factor(g, h, k):
    reps, seen = g.orbits(h)
    orbs = defaultdict(list)
    for i in range(g.n):
        orbs[seen[1 << i]].append(i)
    for ids in orbs.values():
        if len(ids) != k - 1:
            continue
        z = sum(1 << i for i in ids)
        base = [i for i, x in enumerate(reps) if x & z == 0]
        if len(base) * k != len(reps):
            continue
        q = g.poset(h)
        idx = {v: i for i, v in enumerate(base)}
        smaller = [(q[i][0], [idx[v] for v in q[i][1]]) for i in base]
        # Verify explicitly the proposed product on every orbit and every edge.
        iso = [(idx[seen[x & ~z]], (x & z).bit_count()) for x in reps]
        assert len(set(iso)) == len(reps)
        for i, (j, t) in enumerate(iso):
            expect = {(u, t) for u in smaller[j][1]}
            if t:
                expect.add((j, t - 1))
            assert {iso[p] for p in q[i][1]} == expect
        return smaller


def triangle(g, h):
    reps, seen = g.orbits(h)
    orbs = defaultdict(list)
    for i in range(g.n):
        orbs[seen[1 << i]].append(i)
    for ids in orbs.values():
        if len(ids) != 4:
            continue
        mask = sum(1 << i for i in ids)
        left = sorted({seen[x & ~mask] for x in reps})
        right = sorted({seen[x & mask] for x in reps})
        if len(right) != 6 or len(left) * 6 != len(reps):
            continue
        q = g.poset(h)

        def restrict(seq):
            ix = {v: i for i, v in enumerate(seq)}
            return [(q[i][0], sorted(ix[j] for j in q[i][1])) for i in seq]

        small = restrict(left)
        tri = restrict(right)
        assert profile(tri) == (1, 1, 2, 1, 1)
        for i, (rank, pred) in enumerate(tri):
            assert pred == [j for j, (r, _) in enumerate(tri) if r == rank - 1]
        iso = [(left.index(seen[x & ~mask]), right.index(seen[x & mask])) for x in reps]
        assert len(set(iso)) == len(reps)
        for k, (i, j) in enumerate(iso):
            assert {iso[t] for t in q[k][1]} == {(u, j) for u in small[i][1]} | {
                (i, u) for u in tri[j][1]
            }
        return small


def square(g, h):
    reps, seen = g.orbits(h)
    single = [i for i in range(g.n) if all(g.el[x][i] == i for x in g.basis(h))]
    if len(single) < 2:
        return
    z = (1 << single[0]) | (1 << single[1])
    q = g.poset(h)
    ix = {v: i for i, v in enumerate(j for j, x in enumerate(reps) if not x & z)}
    assert len(ix) * 4 == len(q)
    return [(q[j][0], [ix[k] for k in q[j][1]]) for j in ix]
