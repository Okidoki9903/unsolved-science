"""Enumerate small groups and check regular generating trinomials over F_2.

Run reglarge.py with assertions enabled.
Multiplication tables have identity 0. See regular.md for the coverage proof.
"""
from functools import cache
from itertools import combinations, product


def closure(t, generators):
    seen = {0}
    queue = [0]
    for x in queue:
        for g in generators:
            y = t[x][g]
            if y not in seen:
                seen.add(y)
                queue.append(y)
    return queue


def orders(t):
    return tuple(len(closure(t, [x])) for x in range(len(t)))


def isomorphisms(t, u):
    """All isomorphisms t -> u by images of one generating tuple."""
    n = len(t)
    generators = []
    reached = [0]
    while len(reached) < n:
        reached, g = max(
            ((closure(t, generators + [i]), i) for i in range(n) if i not in reached),
            key=lambda item: len(item[0]))
        generators.append(g)
    a, b = orders(t), orders(u)
    choices = [[h for h in range(n) if b[h] == a[g]] for g in generators]
    for images in product(*choices):
        f = [-1] * n
        f[0] = 0
        for x in reached:
            for g, h in zip(generators, images):
                y = t[x][g]
                z = u[f[x]][h]
                if f[y] == -1:
                    f[y] = z
                elif f[y] != z:
                    break
            else:
                continue
            break
        else:
            if len(set(f)) == n:
                yield tuple(f)


@cache
def automorphisms(t):
    return tuple(isomorphisms(t, t))


def extensions(t, p):
    """Elements h*x^i are numbered h + |H|*i."""
    r = len(t)
    seen = set()
    for f in automorphisms(t):
        powers = [tuple(range(r))]
        for _ in range(p):
            powers.append(tuple(f[h] for h in powers[-1]))
        for c in range(r):
            if f[c] != c or any(t[powers[p][h]][c] != t[c][h] for h in range(r)):
                continue
            if (f, c) in seen:
                continue
            # Relabel the normal subgroup via any automorphism u.
            for u in automorphisms(t):
                conjugate = [0] * r
                for h in range(r):
                    conjugate[u[h]] = u[f[h]]
                seen.add((tuple(conjugate), u[c]))
            yield tuple(tuple(
                t[t[g][powers[i][h]]][c if i+j >= p else 0] + r*((i+j) % p)
                for j in range(p) for h in range(r))
                for i in range(p) for g in range(r))


@cache
def groups(n):
    if n == 1:
        return (((0,),),)
    buckets = {}
    for p in range(2, n+1):
        if n % p or any(p % d == 0 for d in range(2, p)):
            continue
        for h in groups(n//p):
            for t in extensions(h, p):
                bucket = buckets.setdefault(tuple(sorted(orders(t))), [])
                if any(next(isomorphisms(t, u), None) is not None for u in bucket):
                    continue
                assert t[0] == tuple(range(n)) and all(row[0] == x and
                    sorted(row) == list(range(n)) for x, row in enumerate(t))
                assert all(t[t[x][y]][z] == t[x][t[y][z]]
                           for x, y, z in product(range(n), repeat=3))
                bucket.append(t)
    return tuple(t for bucket in buckets.values() for t in bucket)


def basis(vectors):
    pivots = {}
    for v in vectors:
        while v:
            k = v.bit_length()
            if k not in pivots:
                pivots[k] = v
                break
            v ^= pivots[k]
    return pivots


def blocks(t, pairs, left):
    m = len(t)
    for a, b in pairs:
        col = tuple((1 << i) ^ (1 << (t[a][i] if left else t[i][a])) ^
                    (1 << (t[b][i] if left else t[i][b])) for i in range(m))
        if len(basis(col)) == m:
            continue
        row = tuple(sum(((x >> i) & 1) << j for j, x in enumerate(col))
                    for i in range(m))
        yield (a, b), col, row


def codes(t, pairs, reps):
    m = len(t)
    right = list(blocks(t, pairs, False))
    for ab, a, at in blocks(t, reps, True):
        for cd, b, bt in right:
            hx = basis(x | (y << m) for x, y in zip(at, bt))
            hz = basis(x | (y << m) for x, y in zip(b, a))
            k = 2*m - len(hx) - len(hz)
            if k:
                yield ab, cd, k, a + b, bt + at, hx, hz


def short_logical(columns, trivial, half=3):
    seen = {0: 0}
    for size in range(1, half+1):
        for subset in combinations(range(len(columns)), size):
            s = v = 0
            for i in subset:
                s ^= columns[i]
                v |= 1 << i
            if s not in seen:
                seen[s] = v
                continue
            delta = v ^ seen[s]
            w = delta
            while w:
                pivot = trivial.get(w.bit_length())
                if pivot is None:
                    return delta
                w ^= pivot
    return None
