"""Enumerate and exclude the Case II pools described in twelve.md."""

from itertools import combinations


def flags():
    # Merge A=0,B=1 first at level 6. All other nonanchors indistinguishable.
    def rec(step, nodes):
        if step == 0:
            yield nodes[0]
            return
        seen = set()
        for i, j in combinations(range(len(nodes)), 2):
            a, b = sorted((nodes[i], nodes[j]))
            if (a, b) in seen:
                continue
            seen.add((a, b))
            yield from rec(
                step - 1,
                sorted(
                    [v for k, v in enumerate(nodes) if k not in (i, j)] + [(step, a, b)]
                ),
            )

    def parse(tree):
        T = [[8] * 7 for _ in range(7)]
        free = iter([2, 3, 4, 5])

        def walk(t):
            if t[0] == 6:
                T[0][1] = T[1][0] = 6
                return [0, 1]
            if t[0] <= 0:
                return [6 if t[0] < 0 else next(free)]
            L = walk(t[1])
            R = walk(t[2])
            for i in L:
                for j in R:
                    T[i][j] = T[j][i] = t[0]
            return L + R

        walk(tree)
        return T

    for tree in rec(5, [(6, (0,), (0,)), (-1,)] + [(0,)] * 4):
        yield parse(tree)


def rules(T):
    # Order by most recently separated coordinates, with the anchor assigned.
    L = [6]
    while len(L) < 7:
        L.append(
            max(
                (i for i in range(6) if i not in L),
                key=lambda i: (
                    max(T[i][j] for j in L),
                    max(T[i][j] for j in range(7) if i != j),
                ),
            )
        )
    a = [6] * 7

    def rec(depth, avail, loss, got):
        if depth == 7:
            yield tuple(a), got
            return
        i = L[depth]
        for y in (*avail, 6):
            if y == 6 and loss >= 4:
                continue
            lifts = got
            for j in L[:depth]:
                if T[y][a[j]] < T[i][j] - 1:
                    break
                if T[y][a[j]] == T[i][j] - 1:
                    lifts |= 1 << T[i][j]
            else:
                a[i] = y
                yield from rec(depth + 1, avail - {y}, loss + (y == 6), lifts)

    yield from rec(1, set(range(6)), 0, 0)


def actions(T):
    for a, got in rules(T):
        dest = tuple(a.index(i) if i in a else 6 for i in range(6))
        for flip in (0, 1):
            levels = got | (2 * flip)
            if 0 in a:
                yield dest, levels, 1
            yield dest, levels, 0


def allows(d, split, H):
    if split and d[0] not in H:
        return False
    return all(d[i] in H for i in H if not split or i > 1)


def viable(L, H):
    active = 0
    breaker = exit_e = False
    reach = [1 << x for x in range(7)]
    for d, l, split in L:
        active |= l
        if split:
            breaker |= d[1] < 6
            exit_e |= d[1] not in H
        for i in range(2 if split else 0, 6):
            reach[i] |= 1 << d[i]
    if not (breaker and exit_e and active == 126):
        return False
    for i in range(6):
        for j in range(6):
            if reach[j] >> i & 1:
                reach[j] |= reach[i]
    return not any((reach[i] & 64 == 0) != (i in H) for i in range(6))


def pools(trees):
    for k, t in enumerate(trees):
        acts = list(actions(t))
        for mask in range(1, 64):
            if not mask & 3:
                continue
            h = frozenset(i for i in range(6) if mask >> i & 1)
            letters = [l for l in acts if allows(l[0], l[2], h)]
            if viable(letters, h):
                yield k, t, h, letters


def expanded(T, letter):
    dest, levels, split = letter
    zero = tuple(i + 6 * bool((levels & 2) and T[i][6] == 1) for i in range(6))
    holes = [i for i in range(6) if i not in dest]
    a = [0] * 12

    def dfs(i, unused):
        if i == 6:
            f = a[:]
            if split:
                f[6], f[7] = f[7], f[6]
            yield (
                tuple(f),
                tuple(zero[j] for j in unused),
                levels,
                (dest[0] if split else 6),
            )
            return
        if dest[i] != 6:
            a[i] = zero[dest[i]]
            a[i + 6] = (a[i] + 6) % 12
            yield from dfs(i + 1, unused)
            return
        a[i] = a[i + 6] = 12 + i
        yield from dfs(i + 1, unused)
        for j in unused:
            a[i] = a[i + 6] = zero[j]
            yield from dfs(i + 1, unused - {j})

    yield from dfs(0, set(holes))


def name(k, H):
    return str(k) + "-" + "".join(map(str, sorted(H)))


pairs = list(combinations(range(12), 2))
ID = {p: j for j, p in enumerate(pairs)}


def pair(x, y):
    return ID[min(x, y), max(x, y)]


slots = [pair(i, i + 6) for i in range(6)]
which = [(min(x % 6, y % 6), max(x % 6, y % 6)) for x, y in pairs]


class Letter:
    def __init__(self, j, l):
        f, v, bits, split = l
        self.idx = j
        self.f = f
        self.v = v
        self.split = split
        self.features = bits >> 1
        self.danger = set()
        self.merge = []
        self.pre = [[] for _ in pairs]
        self.adj = [set() for _ in range(13)]
        self.adj[12].update(v)
        for i, y in enumerate(f):
            self.adj[i].add(min(y, 12))
        for z in v:
            for x in range(12):
                if f[x] < 12:
                    self.danger.add(pair(z, f[x]))
        for z, w in combinations(v, 2):
            self.danger.add(pair(z, w))
        for i, (x, y) in enumerate(pairs):
            if f[x] == f[y]:
                self.merge.append(i)
            elif f[x] < 12 and f[y] < 12:
                target = pair(f[x], f[y])
                if target != i:
                    self.pre[target].append(i)
        # Nontrivial incoming and outgoing
        for i, V in enumerate(self.adj):
            for t in V - {i}:
                self.features |= (1 << (6 + i)) | (1 << (19 + t))
        if split != 6:
            self.features |= 1 << 32
            if f[1] != f[6]:
                self.features |= 1 << 39
        for i in range(6):
            x, y = f[i], f[i + 6]
            if x == y or (x < 12 and y < 12 and slots[i] != pair(x, y)):
                self.features |= 1 << (33 + i)


# Propagate known merge bounds backwards through the selected letters.
def upper(L, limit=14, seed=()):
    d = [99] * 66
    buckets = [[] for _ in range(limit + 1)]

    def known(i, v):
        if d[i] > v:
            d[i] = v
            buckets[v].append(i)

    for e, r in seed:
        known(e, r)
    for a in L:
        for e in a.merge:
            known(e, 1)
    for r in range(1, limit):
        for e in buckets[r]:
            if d[e] == r:
                for a in L:
                    for t in a.pre[e]:
                        known(t, r + 1)
    return d


def possible(L):
    d = upper(L, 20, seed)
    gate = set()
    for a in L:
        if a.split < 6 and d[slots[a.split]] < 14:
            return False
        if any(d[i] < 14 for i in a.danger):
            return False
    for i, v in enumerate(d):
        if v < low[i]:
            return False
        if v <= 14:
            if which[i] in gate:
                return False
            gate.add(which[i])
    return True


# Test whether the remaining pool can still meet the necessary conditions.
def covers(L):
    bits = 0
    for a in L:
        bits |= a.features
    if bits != (1 << 40) - 1:
        return False
    d = upper(L)
    if any(d[s] > 14 for s in slots):
        return False
    if any(d[slots[i]] > m for i in outside):
        return False
    reach = [{i} for i in range(13)]
    for a in L:
        for i in range(13):
            reach[i] |= a.adj[i]
    for i in range(13):
        for j in range(13):
            if i in reach[j]:
                reach[j] |= reach[i]
    return all(len(q) == 13 for q in reach)


def seek(chosen, L, need):
    global nodes
    nodes += 1
    if nodes > 50000:
        raise OverflowError(nodes)
    if not covers(L):
        return
    if not need:
        return [a.idx for a in chosen]
    # Branch on the least frequent missing requirement.
    best = min(
        ([a for a in L if a.features >> j & 1] for j in range(40) if need >> j & 1),
        key=len,
    )
    prev = set()
    for a in best:
        nxt = chosen + [a]
        rest = [b for b in L if b not in prev and (b in nxt or possible(nxt + [b]))]
        r = seek(nxt, rest, need & ~a.features)
        if r is not None:
            return r
        prev.add(a)


def check_full():
    """Run the finite search and raise if its recorded results change."""
    global seed, low, outside, nodes, m

    trees = list(flags())
    if len(trees) != 211:
        raise RuntimeError(f"Expected 211 flags, found {len(trees)}")
    pool_count = 0
    map_count = 0
    valid_count = 0
    total_nodes = 0
    for k, T, H, L in pools(trees):
        # Preserve the original tuple-set order used by the search.
        entries = list({letter for rule in L for letter in expanded(T, rule)})
        m = 6 - len(H)
        outside = set(range(6)) - set(H)
        seed = [(slots[i], m if i in outside else 14) for i in range(6)] + [
            (pair(6, 1), m + 1)
        ]
        low = [21 if y < 6 else 15 if (x, y) == (0, 7) else 1 for x, y in pairs]
        nodes = 0
        allmaps = [Letter(j, letter) for j, letter in enumerate(entries)]
        valid = [letter for letter in allmaps if possible([letter])]
        result = seek([], valid, (1 << 40) - 1)
        if result is not None:
            raise RuntimeError(f"Survivor in pool {name(k, H)}: {result}")
        pool_count += 1
        map_count += len(entries)
        valid_count += len(valid)
        total_nodes += nodes
        print(name(k, H), len(entries), len(valid), nodes, result, flush=True)

    counts = (pool_count, map_count, valid_count)
    if counts != (88, 4652, 2706):
        raise RuntimeError(f"Expected counts (88, 4652, 2706), found {counts}")
    print(
        f"Flags: {len(trees)}, pools: {pool_count}, maps: {map_count}, valid: {valid_count}, nodes: {total_nodes}"
    )


if __name__ == "__main__":
    check_full()
