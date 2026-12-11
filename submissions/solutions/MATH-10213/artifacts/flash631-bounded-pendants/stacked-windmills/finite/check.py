"""Replay compact literal labelings for finite windmills with stacked pendants."""

import argparse
import gzip
import json
from base64 import b64decode
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
from struct import unpack


HERE = Path(__file__).resolve().parent
SPLIT_ORDERS = (68, 69, 70)


def need(condition, detail):
    if not condition:
        raise ValueError(detail)


def spectrum(n):
    return set(range(1, 3 * n)) | {3 * n + int(n % 4 in (2, 3))}


def expected(n):
    return {
        (n - 2 * s - 3 * d - 3 * p, s, d, p)
        for p in range(1, n // 3 + 1)
        for d in range((n - 3 * p) // 3 + 1)
        for s in range((n - 3 * d - 3 * p) // 2 + 1)
    }


def classify(n, partition, witness):
    """Recover the vane counts from the concrete graph and check its labels."""
    need(len(witness) == n, (n, 'triangle count'))
    marks = spectrum(n)
    labels = {x for triangle in witness for x in triangle}
    need(0 in labels and labels <= marks | {0}, (n, 'vertex label range or hook'))
    need(len(labels) == 2 * n + 1, (n, 'vertex count'))
    edges = set()
    for triangle, row in zip(witness, partition):
        need(len(triangle) == 3 and triangle[0] < triangle[1] < triangle[2], (n, 'triangle vertices'))
        pairs = list(combinations(triangle, 2))
        need(not edges.intersection(pairs), (n, 'repeated edge'))
        edges.update(pairs)
        need(tuple(sorted(y - x for x, y in pairs)) == row, (n, 'partition mismatch'))
    lengths = {y - x for x, y in edges}
    need(len(edges) == 3 * n and lengths == marks, (n, 'edge spectrum'))

    vanes = [(x, y) for z, x, y in witness if z == 0]
    tips = {x for vane in vanes for x in vane}
    need(len(tips) == 2 * len(vanes), (n, 'shared vane tip'))
    private = set()
    loads = Counter()
    for triangle in witness:
        if triangle[0] != 0:
            join = tips.intersection(triangle)
            need(len(join) == 1, (n, 'pendant meets wrong number of tips'))
            loads[next(iter(join))] += 1
            leaves = set(triangle) - join
            need(not private.intersection(leaves), (n, 'reused private label'))
            private.update(leaves)
    counts = [0] * 4
    for x, y in vanes:
        load = loads[x] + loads[y]
        need(load <= 2, (n, 'too many pendants at one vane'))
        counts[3 if load == 2 and not min(loads[x], loads[y]) else load] += 1
    return tuple(counts)


def row_options(row, tips, room):
    a, b, c = row
    for host in (0, *tips):
        for step in (a, b):
            for offset in (0,) if host == 0 else (0, step, c):
                start = host - offset
                triangle = (start, start + step, start + c)
                private = frozenset(triangle) - {host}
                if private <= room:
                    yield host, triangle, private


def menus(n, partition, witness, flexible=False):
    """Give each vane an exclusive pool of replacement labels."""
    vanes = {(x, y): i for i, (z, x, y) in enumerate(witness) if z == 0}
    vane_at = {label: vane for vane in vanes for label in vane}
    children = defaultdict(list)
    for i, triangle in enumerate(witness):
        if triangle[0]:
            [host] = vane_at.keys() & set(triangle)
            children[vane_at[host]].append((i, host, triangle))
    free = spectrum(n) - {x for triangle in witness for x in triangle}
    for vane in sorted(vanes, key=lambda tips: (-len(children[tips]), tips)):
        branches = children[vane]
        old = {x for _, host, triangle in branches for x in triangle if x != host}
        room = free | old
        i = vanes[vane]
        root_choices = [(i, witness[i], frozenset(vane))]
        if flexible:
            old.update(vane)
            room.update(vane)
            root_choices = [
                (index, triangle, leaves)
                for index in (i, *(j for j, _, _ in branches))
                for _, triangle, leaves in row_options(partition[index], (), room)
            ]
        best = {}
        for index, root, root_labels in root_choices:
            indices = [j for j, _, _ in branches if j != index]
            if i != index:
                indices.append(i)
            pools = [list(row_options(partition[j], root[1:], room - root_labels)) for j in indices]
            for choice in product(*pools):
                new = set(root_labels) if flexible else set()
                for _, _, leaves in choice:
                    if new.intersection(leaves):
                        break
                    new.update(leaves)
                else:
                    joined = [host for host, _, _ in choice if host]
                    bare = len(branches) - len(joined)
                    kind = len(joined) + int(len(joined) == 2 and joined[0] == joined[1])
                    profile = [bare, 0, 0, 0]
                    profile[kind] += 1
                    replacements = [(index, root), *((j, t) for j, (_, t, _) in zip(indices, choice))]
                    changes = tuple((j, t) for j, t in sorted(replacements) if t != witness[j])
                    cost = len(new - old), len(changes), changes
                    key = tuple(profile)
                    if key not in best or cost < best[key][0]:
                        best[key] = cost, new, changes
        reserved = {label for _, selected, _ in best.values() for label in selected}
        free.difference_update(reserved)
        yield {profile: changes for profile, (_, _, changes) in best.items()}


def expand(n, partition, witness, flexible=False):
    totals = {(0, 0, 0, 0): ()}
    for menu in menus(n, partition, witness, flexible):
        next_totals = {}
        for (b, s, d, p), before in totals.items():
            for (bi, si, di, pi), after in menu.items():
                next_totals.setdefault((b + bi, s + si, d + di, p + pi), before + after)
        totals = next_totals
    return totals


def decode(partition, encoded):
    codes = unpack(f'<{len(partition)}H', b64decode(encoded, validate=True))
    return tuple((code // 2, code // 2 + (b if code % 2 else a), code // 2 + c)
                 for code, (a, b, c) in zip(codes, partition))


def verify_partition(n, raw):
    partition = tuple(map(tuple, raw))
    need(len(partition) == n and all(0 < a < b < c and a + b == c for a, b, c in partition),
         (n, 'difference partition shape'))
    need(sorted(d for triple in partition for d in triple) == sorted(spectrum(n)),
         (n, 'difference partition coverage'))
    return partition


def replay_split_addon(archive, stacked=None):
    payload = archive.read_bytes()
    data = json.loads(gzip.decompress(payload))
    need(set(data) == {str(n) for n in SPLIT_ORDERS}, 'split add-on order inventory')
    counts = {}
    for n in SPLIT_ORDERS:
        order = str(n)
        group = data[order]
        partition = verify_partition(n, group['triples'])
        if stacked is not None:
            need(group['triples'] == stacked[order]['triples'], (n, 'different split and stacked partitions'))
        missing = {(n - 2 * s - 3 * d, s, d, 0) for d in range(n // 3 + 1)
                   for s in range((n - 3 * d) // 2 + 1)}
        counts[n] = len(missing)
        for key, encoded in group['witnesses'].items():
            requested = (*map(int, key.split(',')), 0)
            actual = classify(n, partition, decode(partition, encoded))
            need(actual == requested and actual in missing, (n, 'invalid split add-on profile', key))
            missing.remove(actual)
        need(not missing, (n, 'uncovered split add-on profiles', sorted(missing)))
    return dict(archive_sha256=sha256(payload).hexdigest(), orders=counts, total=sum(counts.values()))


def replay(archive, last, split_addon=None):
    payload = archive.read_bytes()
    data = json.loads(gzip.decompress(payload))
    need(set(map(int, data)) == set(range(1, last + 1)), 'incomplete order inventory')
    counts = {}
    seeds = 0
    for n in range(1, last + 1):
        missing = expected(n)
        counts[n] = len(missing)
        group = data[str(n)]
        if not missing:
            need(group is None, (n, 'unexpected stack archive entry'))
            continue
        partition = verify_partition(n, group['triples'])
        for encoded in group['seeds']:
            witness = decode(partition, encoded)
            classify(n, partition, witness)
            seeds += 1
            for flexible in (False, True):
                if not missing:
                    break
                for profile, changes in expand(n, partition, witness, flexible).items():
                    if profile in missing:
                        derived = list(witness)
                        for i, row in changes:
                            derived[i] = row
                        need(classify(n, partition, derived) == profile, (n, profile, 'wrong reconstructed graph'))
                        missing.remove(profile)
        need(not missing, (n, 'uncovered profiles', sorted(missing)))
    result = dict(archive_sha256=sha256(payload).hexdigest(), orders=counts, total=sum(counts.values()), seeds=seeds)
    if split_addon is not None:
        result['split_addon'] = replay_split_addon(split_addon, data)
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', type=Path, default=HERE / 'stacks.json.gz')
    parser.add_argument('--last', type=int, default=70)
    parser.add_argument('--split-addon', type=Path, default=HERE / 'split-68-70.json.gz')
    parser.add_argument('--split-only', action='store_true')
    args = parser.parse_args()
    if args.split_only:
        result = replay_split_addon(args.split_addon)
    else:
        result = replay(args.archive, args.last, args.split_addon if args.last >= 70 else None)
    print(json.dumps(result, indent=2))
