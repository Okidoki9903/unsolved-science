"""Certified orbit reduction for commuting triples. Run with assertions enabled."""
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement, permutations, product

from regular import automorphisms, basis, closure, groups, short_logical
from reglarge import dependencies, sampled
from witness import L72, R72, L136, R136


def apply(v, columns):
    out = 0
    while v:
        j = v.bit_length() - 1
        out ^= columns[j]
        v ^= 1 << j
    return out


def transpose(a):
    return [sum(((v >> i) & 1) << j for j, v in enumerate(a))
            for i in range(len(a))]


def pivots(rows, used=frozenset()):
    """Triangular submatrix with unit entries on the diagonal."""
    return max([0] + [1 + pivots(rows, used.union(row)) for row in rows
                      if any(row.count(i) == 1 and i not in used for i in row)])


def check_five():
    for p, q in combinations_with_replacement(permutations(range(5)), 2):
        reached = {0}
        for _ in range(4):
            reached |= {f[i] for i in reached for f in (p, q)}
        if len(reached) == 5:
            assert pivots([(i, p[i], q[i]) for i in range(5)]) >= 3


@cache
def shapes(r):
    """Each result is a tree, free edges, and a block rank multiplier."""
    if r == 1:
        return [([(0, 0)], [(0, 0), (0, 0)], 0)]
    if r == 2:
        return [([(0, 0), (0, 1), (1, 1)], [(0, 0), (1, 1), (1, 0)], 1)]
    perms = list(permutations(range(r)))
    forms = set()
    for p, q in combinations_with_replacement(perms, 2):
        rows = [(i, p[i], q[i]) for i in range(r)]
        forms.add(min(tuple(sorted(tuple(sorted(f[j] for j in row)) for row in rows))
                      for f in perms))
    result = []
    for form in sorted(forms):
        tree, free = [], []
        part = list(range(2*r))
        for i, row in enumerate(form):
            for j in row:
                a, b = part[i], part[r+j]
                if a == b:
                    free.append((i, j))
                else:
                    tree.append((i, j))
                    part = [a if k == b else k for k in part]
        if len(set(part)) == 1:
            result.append((tree, free, pivots(form)))
    return result


def columns(shape, labels, n):
    tree, free, _ = shape
    result = [[] for _ in range(n)]
    for i, j in tree:
        result[j].append((i, 0))
    for (i, j), g in zip(free, labels, strict=True):
        result[j].append((i, g))
    return result


def block(edges, images, length):
    """One block column, applied to a given basis in one layer."""
    result = [0]*len(images[0])
    for i, g in edges:
        for j, v in enumerate(images[g]):
            result[j] ^= v << (i*length)
    return tuple(result)


def matrix(t, cols, left):
    perms = t if left else list(zip(*t))
    images = [[1 << j for j in row] for row in perms]
    return [v for c in cols for v in block(c, images, len(t))]


def first_factors(t, r):
    h = len(t)
    for shape in shapes(r):
        seen = set()
        for g in product(range(h), repeat=r+1):
            if g in seen or len(closure(t, g)) != h:
                continue
            seen.update(tuple(f[i] for i in g) for f in automorphisms(t))
            yield columns(shape, g, r)


def quotient_dim(kernel, delta):
    words = [0]
    for v in kernel:
        words += [w ^ v for w in words]
    return len(kernel) - len(basis(w for w in words if w.bit_count() <= delta))


def actions(t, kernel, r):
    h = len(t)
    for g in range(h):
        perm = [1 << (i*h + t[x][g]) for i in range(r) for x in range(h)]
        yield [apply(v, perm) for v in kernel]


def second_factors(t, s, length, K, T, required):
    """Only descend to the next column if both rank budgets can still hold."""
    h, p = len(t), len(K)
    W = list(actions(t, K, length//h))
    dual = list(actions(t, T, length//h))
    U = [dual[row.index(0)] for row in t]
    budget = 2*s*p - required
    for tree, free, rank in shapes(s):
        if 2*rank*p > budget:
            continue
        allowed = range(h)
        if s == 3:
            # Only the all-single shape remains. Normalize the first row and column.
            assert tree == [(0, 0), (0, 1), (0, 2), (1, 0), (2, 0)]
            def cost(V, g):
                return len(basis(u ^ v for u, v in zip(V[0], V[g])))
            allowed = [g for g in range(h) if cost(W, g)+cost(U, g) <= budget-2*p]
            if len(closure(t, allowed)) < h:
                continue
        cap = budget - rank*p
        options = []
        for j in range(s):
            base = [(i, 0) for i, k in tree if k == j]
            todo = [i for i, k in free if k == j]
            opts = []
            for e in product(allowed, repeat=len(todo)):
                edges = base + list(zip(todo, e))
                opts.append((edges, block(edges, W, length)))
            options.append((j, opts))
        options.sort(key=lambda pair: len(pair[1]))
        cols = [None]*s

        def search(q, old):
            if q < s:
                j, opts = options[q]
                for edges, col in opts:
                    new = basis((*old.values(), *col))
                    if len(new) <= cap:
                        cols[j] = edges
                        yield from search(q+1, new)
                return
            if len(closure(t, [g for c in cols for _, g in c])) < h:
                return
            rows = [[] for _ in range(s)]
            for j, c in enumerate(cols):
                for i, g in c:
                    rows[i].append((j, g))
            k = 2*s*p - len(old) - len(basis(w for row in rows for w in block(row, U, length)))
            if k >= required:
                yield list(cols), k

        yield from search(0, {})

def census(s, delta):
    stats = Counter()
    for length in range(12 if delta == 6 else 21, 72//s + 1):
        m = s*length
        required = ((m+5)//6 if delta == 12 else
                    3*m//14 + 1 if m <= 36 else (4*m+16)//17)
        for r in range(1, s+1):
            if length % r or (r <= 2 and length in (16, 32)):
                continue
            for t in groups(length//r):
                for left in first_factors(t, r):
                    stats["local"] += 1
                    a = matrix(t, left, True)
                    mult = s - min(rank for _, _, rank in shapes(s))
                    if 2*mult*(length-len(basis(a))) < required:
                        continue
                    K = list(dependencies(a))
                    T = list(dependencies(transpose(a)))
                    p, q = quotient_dim(K, delta), quotient_dim(T, delta)
                    if mult*(p+q) < required:
                        continue
                    stats["passed"] += 1
                    assert len(K) == p == q == len(T), (s, r, length, len(K), p, q)
                    for right, k in second_factors(t, s, length, K, T, required):
                        stats[r, length, k] += 1
                        yield t, left, right, k
    print('delta', delta, 's', s, dict(stats), flush=True)

def checks(t, left, right):
    """Expand on (i,j,x), then return both check matrices by columns and row bases."""
    a, b = matrix(t, left, True), matrix(t, right, False)
    h = len(t)
    r, s = len(a)//h, len(b)//h
    m = r*s*h
    A = [0]*m
    B = [0]*m
    for j in range(s):
        index = [(i*s+j)*h+x for i in range(r) for x in range(h)]
        location = [1 << i for i in index]
        for i, v in zip(index, a):
            A[i] = apply(v, location)
    for i in range(r):
        for j, v in enumerate(b):
            B[i*s*h+j] = v << (i*s*h)
    assert all(apply(u, B) == apply(v, A) for u, v in zip(A, B))
    at, bt = transpose(A), transpose(B)
    hx = basis(x | (y << m) for x, y in zip(at, bt))
    hz = basis(x | (y << m) for x, y in zip(B, A))
    return 2*m-len(hx)-len(hz), A+B, bt+at, hx, hz


def normalize4(cols, f=range(4)):
    a = [[0]*3 for _ in range(3)]
    for j, col in enumerate(cols):
        assert sorted(i for i, _ in col) == [0, 1, 2]
        for i, g in col:
            a[i][j] = f[g]
    return min(tuple((a[i][j]-a[p[0]][j]-a[i][q[0]]+a[p[0]][q[0]]) % 4
                     for i in p[1:] for j in q[1:])
               for p, q in product(permutations(range(3)), repeat=2))


def normalize17(cols):
    ((i, x), (j, u), (k, c)), ((a, y), (b, z), (d, v)) = cols
    assert (i, j, k, a, b, d, x, y, z) == (0, 0, 1, 0, 1, 1, 0, 0, 0)
    return min(((-l if e else l) % 17, (-r if f else r) % 17, (c-e*l-f*r) % 17)
               for l, r in [(u, v), (v, u)] for e, f in product(range(2), repeat=2))


def key(t, left, right):
    h = len(t)
    if (h, len(left), len(right)) == (4, 3, 3):
        f = (0, 2, 1, 3)
        assert all(f[t[i][j]] == (f[i]+f[j]) % 4 for i, j in product(range(4), repeat=2))
        return tuple(sorted(normalize4(cols, f) for cols in (left, right)))
    if (h, len(left), len(right)) == (17, 2, 2):
        assert all(t[i][j] == (i+j) % h for i, j in product(range(h), repeat=2))
        return tuple(sorted(map(normalize17, (left, right))))
    return None


def normalized_witness(pair, normal):
    def as_columns(a):
        return [[(i, g) for i, entries in enumerate(col) for g in entries]
                for col in zip(*a)]
    return tuple(sorted(normal(as_columns(a)) for a in pair))


def main():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    check_five()
    survivors = {}
    for s, delta in [(2, 6), (3, 6), (4, 6), (2, 12)]:
        weights, seen = Counter(), set()
        for t, left, right, expected in census(s, delta):
            label = key(t, left, right)
            if label is not None:
                if label in seen:
                    continue
                seen.add(label)
            k, x, z, hx, hz = checks(t, left, right)
            assert k == expected
            w = sampled(x, z, hx, hz)
            if w > delta:
                assert delta == 6
                v = short_logical(x, hz) or short_logical(z, hx)
                if v:
                    w = v.bit_count()
                else:
                    assert label is not None and label not in survivors
                    survivors[label] = (len(x), k)
            weights[w] += 1
        print('weights after equivalences', dict(sorted(weights.items())), flush=True)
    print('remaining', survivors)
    assert survivors == {
        normalized_witness((L136, R136), normalize17): (136, 16),
        normalized_witness((L72, R72), normalize4): (72, 8)}


if __name__ == '__main__':
    main()
