"""Check the finite windmill certificates with Python's standard library."""

import argparse
import gzip
import json
from base64 import b64decode
from collections import Counter
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from struct import unpack


HERE = Path(__file__).resolve().parent


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def spectrum(n):
    edge_count = 3 * n
    return list(range(1, edge_count)) + [edge_count + int(n % 4 in (2, 3))]


def expected_profiles(n):
    return {
        (n - 2 * single - 3 * double, single, double)
        for single in range(n // 2 + 1)
        for double in range((n - 2 * single) // 3 + 1)
    }


def verify_partition(n, partition):
    require(len(partition) == n, (n, 'partition length'))
    for a, b, c in partition:
        require(0 < a < b < c and a + b == c, (n, 'partition shape', (a, b, c)))
    require(sorted(d for row in partition for d in row) == spectrum(n), (n, 'partition spectrum'))
    require(sorted(a for a, _, _ in partition) == list(range(1, n + 1)), (n, 'Skolem gaps'))
    slots = sorted(slot - n for _, b, c in partition for slot in (b, c))
    expected = list(range(1, 2 * n + 1))
    expected[-1] += int(n % 4 in (2, 3))
    require(slots == expected, (n, 'Skolem slots'))


def verify_witness(n, partition, profile, witness):
    context = n, profile
    require(len(witness) == n, (context, 'triangle count'))
    labels = {label for triangle in witness for label in triangle}
    require(0 in labels and labels - {0} <= set(spectrum(n)), (context, 'vertex labels'))
    require(len(labels) == 2 * n + 1, (context, 'vertex count'))
    if n % 4 in (2, 3):
        require(3 * n not in labels, (context, 'hook used as vertex label'))

    edges = set()
    blocks = []
    for triangle, prescribed in zip(witness, partition):
        require(len(triangle) == 3 and triangle[0] < triangle[1] < triangle[2], (context, 'triangle labels'))
        pairs = list(combinations(triangle, 2))
        require(not edges.intersection(pairs), (context, 'repeated edge'))
        edges.update(pairs)
        require(sorted(y - x for x, y in pairs) == prescribed, (context, 'triangle partition mismatch'))
        blocks.append(set(triangle))
    require(sorted(y - x for x, y in edges) == spectrum(n), (context, 'edge spectrum'))

    vanes = [block - {0} for block in blocks if 0 in block]
    roots = {label for vane in vanes for label in vane}
    require(len(roots) == 2 * len(vanes), (context, 'vanes share a noncentral label'))
    private = set()
    ntips = set()
    for pendant in (block for block in blocks if 0 not in block):
        join = pendant & roots
        require(len(join) == 1, (context, 'pendant does not meet exactly one vane tip'))
        require(not ntips.intersection(join), (context, 'multiple pendants at one tip'))
        ntips.update(join)
        leaves = pendant - join
        require(not private.intersection(leaves), (context, 'pendants share a private vertex'))
        private.update(leaves)

    sizes = Counter(len(vane & ntips) for vane in vanes)
    require(tuple(sizes[k] for k in range(3)) == profile, (context, 'incorrect graph profile'))


def decode(partition, encoded):
    codes = unpack(f'<{len(partition)}H', b64decode(encoded, validate=True))
    triangles = []
    for (a, b, c), code in zip(partition, codes):
        start, flip = divmod(code, 2)
        triangles.append((start, start + (b if flip else a), start + c))
    return triangles


def verify(archive, orders):
    payload = archive.read_bytes()
    data = json.loads(gzip.decompress(payload))
    require(set(map(int, data)) == set(orders), 'certificate order inventory')
    counts = {}
    for n in sorted(orders):
        entry = data[str(n)]
        partition = entry['triples']
        verify_partition(n, partition)
        witnesses = {tuple(map(int, key.split(','))): value for key, value in entry['witnesses'].items()}
        require(witnesses.keys() == expected_profiles(n), (n, 'certificate profile inventory'))
        for profile, encoded in witnesses.items():
            verify_witness(n, partition, profile, decode(partition, encoded))
        counts[n] = len(witnesses)
    return {'archive_sha256': sha256(payload).hexdigest(), 'orders': counts, 'total': sum(counts.values())}


def order_set(text):
    orders = set()
    for spec in text.split(','):
        first, separator, last = spec.partition('-')
        start = int(first)
        stop = int(last) if separator else start
        require(0 < start <= stop, ('invalid order interval', spec))
        orders.update(range(start, stop + 1))
    return orders


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', type=Path, default=HERE / 'finite.json.gz')
    parser.add_argument('--orders', default='1-67')
    args = parser.parse_args()
    print(json.dumps(verify(args.archive, order_set(args.orders)), indent=2))


if __name__ == '__main__':
    main()
