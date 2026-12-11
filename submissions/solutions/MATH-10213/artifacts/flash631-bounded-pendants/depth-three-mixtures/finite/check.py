"""Verify finite certificates for windmills with three-triangle chain branches."""

import argparse
import gzip
import json
from base64 import b64decode
from collections import defaultdict
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
from struct import unpack


HERE = Path(__file__).resolve().parent


def need(test, detail):
    if not test:
        raise ValueError(detail)


def spectrum(n):
    return set(range(1, 3 * n)) | {3 * n + int(n % 4 in (2, 3))}


def profiles(n):
    return {(n - 2 * s - 3 * d - 3 * c, s, d, c) for c in range(1, n // 3 + 1)
            for d in range((n - 3 * c) // 3 + 1) for s in range((n - 3 * c - 3 * d) // 2 + 1)}


def graph_branches(rows):
    labels = defaultdict(list)
    for i, row in enumerate(rows):
        for label in row:
            if label:
                labels[label].append(i)
    neighbours = [set() for _ in rows]
    for incident in labels.values():
        need(len(incident) <= 2, 'nonhub vertex belongs to three triangles')
        if len(incident) == 2:
            a, b = incident
            need(b not in neighbours[a], 'triangles share more than one nonhub vertex')
            neighbours[a].add(b)
            neighbours[b].add(a)
    seen, result = set(), []
    for j, row in enumerate(rows):
        if row[0] != 0:
            continue
        need(j not in seen, 'two hub triangles in one branch')
        branch = {j}
        todo = [j]
        while todo:
            for k in neighbours[todo.pop()] - branch:
                branch.add(k)
                todo.append(k)
        size = len(branch)
        need(size <= 3 and sum(len(neighbours[k]) for k in branch) == 2 * (size - 1),
             'branch is not a path of up to three triangles')
        kind = size - 1 + int(size == 3 and len(neighbours[j]) == 1)
        result.append((tuple(sorted(branch)), kind))
        seen.update(branch)
    need(len(seen) == len(rows), 'disconnected branch')
    return result


def verify(n, partition, rows):
    need(len(rows) == n and all(0 <= x < y < z for x, y, z in rows), (n, 'triangle labels'))
    labels = {x for row in rows for x in row}
    need(len(labels) == 2 * n + 1 and 0 in labels and labels <= spectrum(n) | {0}, (n, 'vertex inventory'))
    edges = set()
    for row, lengths in zip(rows, partition):
        pairs = list(combinations(row, 2))
        need(not edges.intersection(pairs), (n, 'repeated edge'))
        edges.update(pairs)
        need(tuple(sorted(y - x for x, y in pairs)) == lengths, (n, 'partition mismatch'))
    need(len(edges) == 3 * n and {y - x for x, y in edges} == spectrum(n), (n, 'spectrum'))
    result = [0] * 4
    for _, kind in graph_branches(rows):
        result[kind] += 1
    return tuple(result)


def placements(lengths, marks):
    a, b, c = lengths
    for x in sorted(marks):
        if x + c in marks:
            for d in (a, b):
                if x + d in marks:
                    yield (x, x + d, x + c)


def group_variants(rows, partition, available, only=None):
    """Find the best replacement for each profile within a single small branch."""
    size = len(rows)
    original = set().union(*(set(row) for row in rows)) - {0}
    if size == 1:
        return {(1, 0, 0, 0): (frozenset(), rows)}
    marks = available | original | {0}
    options = [[(row, frozenset(row) - {0}) for row in placements(lengths, marks)] for lengths in partition]
    roots = [[option for option in opts if not option[0][0]] for opts in options]
    others = [[option for option in opts if option[0][0]] for opts in options]
    best = {}
    for i in range(size):
        for choice in product(*others[:i], roots[i], *options[i + 1:]):
            union = set().union(*(labels for _, labels in choice))
            if len(union) != 2 * size:
                continue
            data = [row for row, _ in choice]
            joins = [0] * size
            for j, k in combinations(range(size), 2):
                shared = choice[j][1] & choice[k][1]
                if len(shared) > 1 or (shared and not data[j][0] and not data[k][0]):
                    break
                if shared:
                    joins[j] += 1
                    joins[k] += 1
            else:
                rooted = sum(not row[0] for row in data)
                if sum(joins) != 2 * (size - rooted):
                    continue
                if size == rooted:
                    profile = (size, 0, 0, 0)
                elif size - rooted == 1:
                    profile = (rooted - 1, 1, 0, 0)
                elif joins[i] == 2:
                    profile = (0, 0, 1, 0)
                elif joins[i] == 1:
                    profile = (0, 0, 0, 1)
                else:
                    continue
                claims = union - original
                candidate = tuple(data)
                if only is not None:
                    if profile == only:
                        return {profile: (claims, candidate)}
                    continue
                cost = len(claims), sum(a != b for a, b in zip(rows, data)), candidate
                if profile not in best or cost < best[profile][0]:
                    best[profile] = cost, claims, candidate
    return {profile: (claims, candidate) for profile, (_, claims, candidate) in best.items()}


def menus(n, partition, seed, reversed_order=False):
    free = spectrum(n) - {label for row in seed for label in row}
    branches = graph_branches(seed)
    branches.sort(key=lambda entry: (-len(entry[0]), entry[1], entry[0] if not reversed_order
                                      else tuple(-x for x in entry[0])))
    for indices, _ in branches:
        rows = tuple(seed[j] for j in indices)
        choices = group_variants(rows, [partition[j] for j in indices], free)
        need(choices, 'empty branch menu')
        for marks, _ in choices.values():
            free.difference_update(marks)
        yield {p: tuple((j, row) for j, row in zip(indices, candidate) if row != seed[j])
               for p, (_, candidate) in choices.items()}


def expand(n, partition, seed, reversed_order=False):
    possible = {(0, 0, 0, 0): ()}
    for menu in menus(n, partition, seed, reversed_order):
        after = {}
        for (b, s, d, c), previous in possible.items():
            for (bi, si, di, ci), change in menu.items():
                after.setdefault((b + bi, s + si, d + di, c + ci), previous + change)
        possible = after
    return possible


def decode(partition, code):
    values = unpack(f'<{len(partition)}H', b64decode(code, validate=True))
    return tuple((i // 2, i // 2 + (b if i % 2 else a), i // 2 + c) for i, (a, b, c) in zip(values, partition))


def replay(archive, last):
    encoded = archive.read_bytes()
    data = json.loads(gzip.decompress(encoded))
    need(set(data) == {str(n) for n in range(1, last + 1)}, 'order inventory')
    counts, seeds = {}, 0
    for n in range(1, last + 1):
        missing = profiles(n)
        counts[n] = len(missing)
        if not missing:
            need(data[str(n)] is None, ('unexpected certificate order', n))
            continue
        entry = data[str(n)]
        partition = tuple(map(tuple, entry['triples']))
        need(len(partition) == n and all(0 < a < b < c and a + b == c for a, b, c in partition)
             and sorted(x for lengths in partition for x in lengths) == sorted(spectrum(n)), (n, 'invalid partition'))
        for code in entry['seeds']:
            seed = decode(partition, code)
            verify(n, partition, seed)
            seeds += 1
            for reverse in (False, True):
                if not missing:
                    break
                for p, changes in expand(n, partition, seed, reverse).items():
                    if p in missing:
                        rows = list(seed)
                        for j, row in changes:
                            rows[j] = row
                        need(verify(n, partition, rows) == p, (n, p, 'wrong reconstructed profile'))
                        missing.remove(p)
        need(not missing, (n, 'uncovered profiles', sorted(missing)))
    return dict(archive_sha256=sha256(encoded).hexdigest(), orders=counts, total=sum(counts.values()), seeds=seeds)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', type=Path, default=HERE / 'depth-three.json.gz')
    parser.add_argument('--last', type=int, default=67)
    options = parser.parse_args()
    print(json.dumps(replay(options.archive, options.last), indent=2))
