"""Verify three-hub path labelings using integer arithmetic only."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
import sys


FULL_ORDERS = [*range(4,46), 46,48,49,51,53,54,55,56,58,63,65,68]


def require(test, detail):
    if not test:
        raise ValueError(detail)


def loads(n):
    return {(a, b, c) for b in range(1, n) for c in range(b, n)
            if (a := n - 2 - b - c) >= 0}


def check_order(row):
    n = row['n']
    hooked = n % 4 >= 2
    high = 3*n + hooked
    positions = set(range(1, 2*n + 1))
    weights = set(range(1, 3*n + 1))
    if hooked:
        positions ^= {2*n, 2*n + 1}
        weights ^= {3*n, 3*n + 1}
    pairings = []
    for starts in row['starts']:
        pairs = [(p, p+d) for d, p in enumerate(starts, 1)]
        require(len(pairs) == n and {x for pair in pairs for x in pair} == positions,
                'invalid source pairing')
        pairings.append(pairs)
    seen = set()
    for a, b, layout_id, word in row['plans']:
        target = a, b, n-2-a-b
        require(0 <= a and 1 <= b <= target[2] and target not in seen, 'load index')
        seen.add(target)
        require(0 <= layout_id < len(row['layouts']), 'layout index')
        pairing_id, hubs, first, second = row['layouts'][layout_id]
        require(0 <= pairing_id < len(pairings) and len(hubs) == 3, 'pairing or hubs')
        pairs = pairings[pairing_id]
        links = [(hubs[0], hubs[1], first[1]), (hubs[0], hubs[2], second[1])]
        skip = {first[0], second[0]}
        require(len(skip) == 2 and min(skip) >= 0 and max(skip) < n, 'link indices')
        require(len({v for tri in links for v in tri}) == 5, 'link vertices')
        for tri, (i, _) in zip(links, (first, second)):
            p, q = pairs[i]
            require(sorted(abs(u-v) for u, v in combinations(tri, 2)) ==
                    sorted([q-p, n+p, n+q]), 'link differences')
        remaining = [pair for i, pair in enumerate(pairs) if i not in skip]
        require(len(remaining) == len(word), 'petal count')
        triangles = links.copy()
        count = [0]*3
        for symbol, (p, q) in zip(word, remaining):
            hub, mode = divmod('0123456789ABCDEFGH'.index(symbol), 6)
            anchor, negative = divmod(mode, 2)
            count[hub] += 1
            source = (0, n+p, n+q)
            private = [hubs[hub] + (1-2*negative)*(x-source[anchor])
                       for j, x in enumerate(source) if j != anchor]
            triangles.append((hubs[hub], *private))
        require((count[0], *sorted(count[1:])) == target, 'hub loads')
        labels = {v for tri in triangles for v in tri}
        require(len(labels) == 2*n+1 and 0 <= min(labels) and max(labels) <= high,
                'vertex labels or triangle incidence')
        diff = Counter(abs(u-v) for tri in triangles for u, v in combinations(tri, 2))
        require(diff == Counter(weights), 'edge differences')
    return seen


def verify(rows, complete=False):
    checked = {}
    for row in rows:
        n = row['n']
        require(n >= 4 and n not in checked, 'order')
        covered = check_order(row)
        if complete:
            require(covered == loads(n), 'incomplete order')
        checked[n] = len(covered)
    return checked


if __name__ == '__main__':
    filename = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name('path.json')
    result = verify(json.loads(filename.read_bytes()), complete=True)
    require(list(result) == FULL_ORDERS, 'complete finite order range')
    print(json.dumps({'orders': result, 'total': sum(result.values())}))
