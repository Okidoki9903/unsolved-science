"""Independently check the deletion witnesses from terminal complements."""

import argparse
import csv
from functools import cache
from itertools import combinations, product
from pathlib import Path
from random import Random


def decode(label):
    n = ord(label[0]) - 63
    bits = "".join(f"{ord(char) - 63:06b}" for char in label[1:])
    pairs = ((u, v) for v in range(n) for u in range(v))
    edges = frozenset(pair for pair, bit in zip(pairs, bits) if bit == "1")
    return n, edges


def neighbors(n, edges):
    adjacency = [set() for _ in range(n)]
    for u, v in edges:
        adjacency[u].add(v)
        adjacency[v].add(u)
    return adjacency


def connected(n, edges):
    adjacency = neighbors(n, edges)
    reached = {0}
    for _ in range(n - 1):
        reached |= {v for u in reached for v in adjacency[u]}
    return len(reached) == n


@cache
def fool_number(n, edges):
    """Search independent target sets by asking whether their duals can reduce."""
    adjacency = neighbors(n, edges)
    jumps = [
        ((1 << first) | (1 << center), 1 << last)
        for center in range(n)
        for first in adjacency[center]
        for last in adjacency[center] - {first}
    ]
    edge_masks = [(1 << u) | (1 << v) for u, v in edges]

    @cache
    def reduces_to_singleton(occupied):
        if occupied.bit_count() == 1:
            return True
        return any(
            reduces_to_singleton((occupied ^ removals) | arrival)
            for removals, arrival in jumps
            if occupied & removals == removals and occupied & arrival == 0
        )

    full = (1 << n) - 1
    for size in range(n - 1, -1, -1):
        for target in combinations(range(n), size):
            mask = sum(1 << vertex for vertex in target)
            if any(mask & edge == edge for edge in edge_masks):
                continue
            if reduces_to_singleton(full ^ mask):
                return size
    raise AssertionError("no terminal state found")


def check_witnesses(path):
    expected = {}
    with path.open(newline="") as report:
        for row in csv.DictReader(report):
            label = row["graph6"]
            n, original = decode(label)
            edge = int(row["edge_u"]), int(row["edge_v"])
            modified = original - {edge}
            assert n == int(row["order"]) and edge in original
            assert connected(n, original) and connected(n, modified)
            before, after = int(row["original"]), int(row["after_deletion"])
            assert fool_number(n, original) == before > after == fool_number(n, modified)
            assert (label, edge) not in expected
            expected[label, edge] = before, after
    return expected


def check_unreported_deletions(directory, expected):
    random = Random(21192)
    examined = {"graphs": 0, "connected_deletions": 0}
    for order in range(2, 10):
        labels = (directory / f"graph{order}.g6").read_text().splitlines()
        labels = [label for label in labels if label and label != ">>graph6<<"]
        if order > 6:
            labels = random.sample(labels, 40)
        for label in labels:
            n, original = decode(label)
            assert n == order
            if not connected(n, original):
                continue
            examined["graphs"] += 1
            before = fool_number(n, original)
            for edge in original:
                modified = original - {edge}
                if connected(n, modified):
                    after = fool_number(n, modified)
                    recorded = expected.get((label, edge))
                    assert recorded == ((before, after) if before > after else None)
                    examined["connected_deletions"] += 1
    return examined


def check_counted_family():
    checked = 0
    for n in range(6, 10):
        b = (n - 2) // 2
        a = n - b
        universal = {(u, v) for u in range(2) for v in range(a, n)}
        prescribed = {(u, a + ((u - 2) % b)) for u in range(2, a)}
        free = sorted(set(product(range(2, a), range(a, n))) - prescribed)
        for selection in product((False, True), repeat=len(free)):
            edges = frozenset(universal | prescribed | {e for e, chosen in zip(free, selection, strict=True) if chosen})
            assert fool_number(n, edges) == a - 1
            assert fool_number(n, edges | {(a, a + 1)}) == a
            checked += 1
    return checked


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("graph6_directory", type=Path)
    parser.add_argument("witnesses", type=Path)
    options = parser.parse_args()
    expected = check_witnesses(options.witnesses)
    print(f"Reported witnesses independently reproduced: {len(expected)}")
    examined = check_unreported_deletions(options.graph6_directory, expected)
    print(f"Independent graph and deletion checks: {examined}")
    print(f"Labelled members of the counted family verified: {check_counted_family()}")
