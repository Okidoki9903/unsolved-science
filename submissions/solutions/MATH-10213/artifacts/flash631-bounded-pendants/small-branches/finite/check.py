"""Replay finite rooted triangular-cactus certificates with five branch shapes."""

import argparse
import gzip
import json
from base64 import b64decode
from collections import Counter, defaultdict
from functools import lru_cache
from hashlib import sha256
from itertools import permutations
from pathlib import Path
from struct import unpack


FIRST, LAST = 6, 67
ARCHIVE = Path(__file__).resolve().with_name('five-shapes.json.gz')
ZERO = (0, 0, 0, 0)
WEIGHTS = (1, 2, 3, 3, 3)


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def spectrum(n):
    return set(range(1, 3 * n)) | {3 * n + int(n % 4 in (2, 3))}


def signature(row):
    x, y, z = row
    return tuple(sorted((y - x, z - y, z - x)))


def verify_partition(n, partition):
    require(len(partition) == n, (n, 'partition size'))
    for a, b, c in partition:
        require(all(type(x) is int for x in (a, b, c)) and 0 < a < b < c and a + b == c,
                (n, 'invalid difference triple', (a, b, c)))
    require(sorted(x for triple in partition for x in triple) == sorted(spectrum(n)),
            (n, 'partition does not use each required difference once'))


def classify(rows):
    """Recover all branches using the actual nonhub vertex incidences."""
    at = defaultdict(list)
    for i, row in enumerate(rows):
        for label in row:
            if label:
                at[label].append(i)
    seen = set()
    for i, root in enumerate(rows):
        if root[0] != 0:
            continue
        group, todo = {i}, [i]
        while todo:
            for label in rows[todo.pop()]:
                for j in at.get(label, ()):
                    if j not in group:
                        group.add(j)
                        todo.append(j)
        require(not group & seen and sum(rows[j][0] == 0 for j in group) == 1,
                'a branch does not meet the hub exactly once')
        size = len(group)
        require(1 <= size <= 3, ('too many triangles in a branch', size))
        marks = {label for j in group for label in rows[j]}
        require(len(marks) == 2 * size + 1, 'a branch has an invalid vertex count')
        shared = [label for label in marks if label and len(at[label]) > 1]
        if size == 1:
            kind = 0
        elif size == 2:
            require(len(shared) == 1 and len(at[shared[0]]) == 2, 'invalid single branch')
            kind = 1
        elif len(shared) == 1:
            require(len(at[shared[0]]) == 3 and shared[0] in root, 'invalid stack branch')
            kind = 3
        else:
            require(len(shared) == 2 and all(len(at[label]) == 2 for label in shared),
                    'invalid three-triangle path')
            degree = sum(label in root for label in shared)
            require(degree in (1, 2), 'root triangle is disconnected from its path')
            kind = 2 if degree == 2 else 4
        seen.update(group)
        yield tuple(sorted(group)), kind
    require(len(seen) == len(rows), 'disconnected triangles')


def verify_rows(n, partition, rows):
    require(len(rows) == n, (n, 'triangle count'))
    for row, triple in zip(rows, partition):
        require(len(row) == 3 and all(type(x) is int for x in row) and 0 <= row[0] < row[1] < row[2],
                (n, 'invalid triangle labels', row))
        require(signature(row) == triple, (n, 'incorrect difference triple', row, triple))
    marks = {x for row in rows for x in row}
    require(len(marks) == 2 * n + 1 and 0 in marks and marks <= spectrum(n) | {0},
            (n, 'incorrect vertex inventory'))
    return list(classify(rows))


def decode(partition, code):
    raw = b64decode(code, validate=True)
    require(len(raw) == 2 * len(partition), 'incorrect encoded witness size')
    values = unpack(f'<{len(partition)}H', raw)
    return tuple((v // 2, v // 2 + (b if v % 2 else a), v // 2 + c)
                 for v, (a, b, c) in zip(values, partition))


def attached(triple, host, room):
    a, b, c = triple
    for step in (a, b):
        offsets = (0,) if host == 0 else (0, step, c)
        for offset in offsets:
            x = host - offset
            row = (x, x + step, x + c)
            private = frozenset(row) - {host}
            if private <= room:
                yield row, private


def branch_options(partition, indices, old, free):
    """Choose one concrete replacement per profile of a two- or three-triangle branch."""
    best = {}

    def save(profile, order, rows):
        marks = {x for row in rows for x in row} - {0}
        extra = marks - old
        rank = len(extra), sorted(extra), rows
        if profile not in best or rank < best[profile][0]:
            best[profile] = rank, extra, tuple(zip(order, rows))

    room = old | free
    for order in permutations(indices):
        for root, u in attached(partition[order[0]], 0, room):
            for host in (0, *sorted(u)):
                for middle, v in attached(partition[order[1]], host, room - u):
                    if len(indices) == 2:
                        save((int(host != 0), 0, 0, 0), order, (root, middle))
                        continue
                    if host == 0:
                        sites = [(0, ZERO)]
                    else:
                        other, = u - {host}
                        sites = [(0, (1, 0, 0, 0)), (other, (0, 1, 0, 0)), (host, (0, 0, 1, 0))]
                        sites.extend((tip, (0, 0, 0, 1)) for tip in sorted(v))
                    for tip, profile in sites:
                        for end, _ in attached(partition[order[2]], tip, room - u - v):
                            save(profile, order, (root, middle, end))

    result = {}
    for profile, (_, extra, changes) in best.items():
        local = [row for _, row in changes]
        counts = Counter(kind for _, kind in classify(local))
        require(tuple(counts[k] for k in range(1, 5)) == profile, 'incorrect local profile')
        require(all(partition[i] == signature(row) for i, row in changes), 'changed difference triple')
        require(extra <= free, 'replacement claims unavailable labels')
        result[profile] = extra, changes
    return result


def menus(n, partition, rows, branches, reverse):
    free = spectrum(n) - {x for row in rows for x in row}
    for indices, kind in sorted(branches, key=lambda x: (-len(x[0]), x[0]), reverse=reverse):
        if len(indices) == 1:
            continue
        old = {x for i in indices for x in rows[i]} - {0}
        alternatives = branch_options(partition, indices, old, free)
        require(tuple(int(kind == k) for k in range(1, 5)) in alternatives,
                (n, 'original profile missing from a branch menu'))
        # All alternatives reserve their extra labels before the next branch is considered.
        for extra, _ in alternatives.values():
            free.difference_update(extra)
        yield {profile: changes for profile, (_, changes) in alternatives.items()}


def expand(choices):
    states = {ZERO}
    for options in choices:
        states = {(s + a, d + b, p + c, q + e) for s, d, p, q in states for a, b, c, e in options}
    return states


def wanted(n):
    return {(s, d, p, c) for p in range(1, n // 3 + 1) for c in range(1, (n - 3 * p) // 3 + 1)
            for d in range((n - 3 * (p + c)) // 3 + 1)
            for s in range((n - 3 * (d + p + c)) // 2 + 1)}


def read_archive(path):
    packet = path.read_bytes()
    archive = json.loads(gzip.decompress(packet))
    require(archive['schema'] == 1, 'unknown archive schema')
    orders = archive['orders']
    require(set(orders) == {str(n) for n in range(FIRST, LAST + 1)}, 'incorrect archive order inventory')
    return sha256(packet).hexdigest(), orders


def order_data(orders, n):
    source = orders[str(n)]
    partition = tuple(map(tuple, source['partition']))
    verify_partition(n, partition)
    require(source['seeds'], (n, 'missing seed witnesses'))
    return partition, source['seeds']


def replay(path, first=FIRST, last=LAST):
    digest, orders = read_archive(path)
    counts = {}
    for n in range(first, last + 1):
        partition, codes = order_data(orders, n)
        missing = wanted(n)
        counts[n] = len(missing)
        for code in codes:
            rows = decode(partition, code)
            branches = verify_rows(n, partition, rows)
            if missing:
                for reverse in (False, True):
                    missing.difference_update(expand(menus(n, partition, rows, branches, reverse)))
                    if not missing:
                        break
        require(not missing, (n, 'uncovered profiles', sorted(missing)))
    return {'archive_sha256': digest, 'first': first, 'last': last, 'total': sum(counts.values()), 'orders': counts}


def select(choices, target):
    @lru_cache(maxsize=None)
    def choose(i, remaining):
        if i == len(choices):
            return () if remaining == ZERO else None
        for profile, changes in choices[i].items():
            after = tuple(a - b for a, b in zip(remaining, profile))
            if min(after) >= 0:
                retained = choose(i + 1, after)
                if retained is not None:
                    return changes + retained
        return None

    return choose(0, target)


def reconstruct(path, profile):
    require(len(profile) == 5 and min(profile) >= 0, 'profile requires five nonnegative counts')
    require(profile[3] >= 1 and profile[4] >= 1, 'profile requires a stack and a chain')
    n = sum(a * b for a, b in zip(WEIGHTS, profile))
    require(FIRST <= n <= LAST, 'profile order is outside the archive')
    digest, orders = read_archive(path)
    partition, codes = order_data(orders, n)
    for code in codes:
        rows = decode(partition, code)
        branches = verify_rows(n, partition, rows)
        for reverse in (False, True):
            changes = select(list(menus(n, partition, rows, branches, reverse)), profile[1:])
            if changes is None:
                continue
            result = list(rows)
            for i, row in changes:
                result[i] = row
            counts = Counter(kind for _, kind in verify_rows(n, partition, result))
            require(tuple(counts[k] for k in range(5)) == profile, 'reconstructed profile is incorrect')
            return {'archive_sha256': digest, 'n': n, 'profile': profile, 'partition': partition, 'triangles': result}
    raise ValueError((n, 'uncovered profile', profile))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', type=Path, default=ARCHIVE)
    parser.add_argument('--first', type=int, default=FIRST)
    parser.add_argument('--last', type=int, default=LAST)
    parser.add_argument('--profile', metavar='B,S,D,P,C', help='print one checked witness')
    args = parser.parse_args()
    if args.profile is None:
        if not FIRST <= args.first <= args.last <= LAST:
            parser.error(f'order range must be within {FIRST}–{LAST}')
        output = replay(args.archive, args.first, args.last)
    else:
        try:
            output = reconstruct(args.archive, tuple(map(int, args.profile.split(','))))
        except ValueError as error:
            parser.error(str(error))
    print(json.dumps(output, indent=2))
