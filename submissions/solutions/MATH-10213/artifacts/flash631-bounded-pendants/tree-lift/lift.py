"""Edge-triangulated trees with a specified graceful tree labeling."""
from collections import Counter, defaultdict
from itertools import combinations, permutations


def verify(rows):
    """Rows are (a,b,p,q) with a<b. Check tree and every literal triangle."""
    n = len(rows)
    if not n:
        raise ValueError("empty input")
    hook = int(n % 4 in (2, 3))
    slots = set(range(1, 2*n+1))
    spectrum = set(range(1, 3*n+1))
    if hook:
        slots.remove(2*n)
        slots.add(2*n+1)
        spectrum.remove(3*n)
        spectrum.add(3*n+1)
    if sorted(x for _, _, p, q in rows for x in (p, q)) != sorted(slots):
        raise ValueError("wrong slot inventory")
    adj = defaultdict(set)
    apices, low_gaps, edges, differences = set(), set(), set(), []
    for a, b, p, q in rows:
        if not 0 <= a < b <= n or b-a != q-p:
            raise ValueError("tree and row gap disagree")
        low_gaps.add(b-a)
        apex = n+a+q
        if not n < apex <= 3*n+hook or hook and apex == 3*n or apex in apices:
            raise ValueError("apex repeated, outside range, or at the hook")
        apices.add(apex)
        adj[a].add(b)
        adj[b].add(a)
        for u, v in combinations((a, b, apex), 2):
            edges.add((u, v))
            differences.append(v-u)
    if low_gaps != set(range(1, n+1)) or set(adj) != set(range(n+1)):
        raise ValueError("low labels or differences not exhaustive")
    parent = {0: None}
    stack = [0]
    while stack:
        u = stack.pop()
        for v in adj[u]:
            if v not in parent:
                parent[v] = u
                stack.append(v)
    if len(parent) != n+1:
        raise ValueError("disconnected tree")
    if len(edges) != 3*n or sorted(differences) != sorted(spectrum):
        raise ValueError("incorrect literal edge spectrum")
    return parent, adj


RULERS = {
    6: ((0, 1, 4, 6),),
    24: ((0, 1, 7, 23), (0, 2, 14, 19), (0, 3, 13, 21), (0, 4, 15, 24)),
    48: ((0, 3, 23, 37), (0, 4, 30, 40), (0, 5, 21, 43), (0, 6, 31, 39),
         (0, 7, 18, 42), (0, 9, 28, 41), (0, 15, 27, 44), (0, 1, 46, 48)),
}


def matrix(s):
    groups = [[(0, 0, 0)]]
    for ruler in RULERS[s]:
        group = []
        for indices in permutations(range(4)):
            if sum(a > b for a, b in combinations(indices, 2)) % 2 == 0:
                base = ruler[indices[0]]
                group.append(tuple(ruler[i]-base for i in indices[1:]))
        groups.append(group)
    union = []
    for group in groups:
        supports = [sorted((0, *col)[j]-(0, *col)[i] for col in group)
                    for i, j in combinations(range(4), 2)]
        if any(d != supports[0] for d in supports) or supports[0] != sorted(-x for x in supports[0]):
            raise ValueError("incorrect symmetric column group")
        union.extend(supports[0])
    if sorted(union) != list(range(-s, s+1)):
        raise ValueError("matrix leaves a gap")
    return groups


def expand(seed, cap, broadcasts=()):
    """Root edges broadcast. Other (gap, group) pairs may also broadcast."""
    parent, _ = verify(seed)
    verify(cap)
    s, n = len(cap), len(seed)
    if n % 4 in (2, 3):
        raise ValueError("full ordinary seed slots required")
    t = 2*s+1
    groups = matrix(s)
    selected = set(broadcasts)
    result = []
    for a, b, p, q in seed:
        for index, group in enumerate(groups):
            broadcast = a == 0 or (b-a, index) in selected
            for r, h, apex in group:
                delta = h-r
                left, right = r, h
                if broadcast:
                    left, right = (0, delta) if parent[b] == a else (-delta, 0)
                result.append((t*a+left, t*b+right, t*p-s+apex-h, t*q-s+apex-r))
    result.extend((a, b, 2*t*n+p, 2*t*n+q) for a, b, p, q in cap)
    return result


def fan_expand(seed, cap, reversed_gaps=()):
    """Use only complete permutations, for any positive cap order."""
    parents, _ = verify(seed)
    verify(cap)
    n, s = len(seed), len(cap)
    if n % 4 >= 2:
        raise ValueError("full ordinary seed slots required")
    t = 2*s+1
    reversed_gaps = set(reversed_gaps)
    def perm(u):
        return -s-u if u <= 0 else s+1-u
    result = []
    for a, b, p, q in seed:
        for u in range(-s, s+1):
            v = -perm(-u) if b-a in reversed_gaps else perm(u)
            delta = v-u
            left, right = (0, delta) if parents[b] == a else (-delta, 0)
            result.append((t*a+left, t*b+right, t*p-s+u, t*q-s+v))
    result.extend((a, b, 2*t*n+p, 2*t*n+q) for a, b, p, q in cap)
    return result


def folded(rows, loads):
    """Take a published Skolem/Bang/O'Keefe/Hilton bank in any row order."""
    n = len(rows)
    e = (0, 1, 2, -1)[n % 4]
    m = (n-e)//4
    eligible = [k for k in range((4*m+2)//3+5, 2*m-4) if k % 2 == int(e != 2)]
    if any(type(k) is not int or k < 1 for k in loads) or sum(loads) > len(eligible):
        raise ValueError("invalid loads or too few free labels")
    edges = {k:(0,k) for k in range(1,n+1)}
    for load in loads:
        block = eligible[:load]
        del eligible[:load]
        for gap, child in zip(block, reversed(block), strict=True):
            edges[gap] = child, child+gap
    return [(*edges[q-p],p,q) for p,q in rows]


def spider(mids, tips, pairs):
    tree = [(0, mid) for mid in mids]+[tuple(sorted((mid, leaf))) for mid, leaf in zip(mids, tips, strict=True)]
    by_gap = {q-p: (p, q) for p, q in pairs}
    return [(a, b, *by_gap[b-a]) for a, b in tree]


def arm_lengths(rows):
    _, adj = verify(rows)
    counts = Counter()
    for child in adj[0]:
        previous, vertex = 0, child
        length = 1
        while len(adj[vertex]) > 1:
            if len(adj[vertex]) != 2:
                raise ValueError("branch away from center")
            next_vertex, = adj[vertex]-{previous}
            previous, vertex = vertex, next_vertex
            length += 1
        counts[length] += 1
    return dict(sorted(counts.items()))


def apex_set(rows):
    return frozenset(len(rows)+a+q for a, _, _, q in rows)
