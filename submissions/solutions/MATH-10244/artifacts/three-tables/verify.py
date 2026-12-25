"""Expand every seating schedule and check all neighboring pairs, using Python 3."""
import json
from itertools import combinations, pairwise
import re
from pathlib import Path

HERE = Path(__file__).parent


def relabel(n, t):
    m = (n - 1) // 2
    labels = [(x // m) * m + (x + t) % m for x in range(2 * m)] + [2 * m]
    if n == 101 and t >= 25:
        labels[25], labels[75] = labels[75], labels[25]
    return labels


def validate(n):
    starters = json.loads((HERE / f'starters-{n}.json').read_text())
    m = (n - 1) // 2
    expected_types = {(a, b, n - a - b) for a in range(3, n) for b in range(a, n)
                      if b <= n - a - b}
    maps = [relabel(n, t) for t in range(m)]
    all_pairs = {a * n + b for a, b in combinations(range(n), 2)}
    lean = (HERE / 'OberwolfachThreeTables.lean').read_text()
    groups = {int(group): re.findall(r'\((\d+), (\d+), (\d+)\)', body)
              for group, body in re.findall(
                  rf'private def rows{n}_(\d+) : List Starter := \[(.*?)\]', lean, re.S)}
    packed = {a: iter(rows) for a, rows in groups.items()}
    total = 0
    for starter in starters:
        shape = tuple(map(len, starter))
        if shape not in expected_types:
            raise ValueError('unexpected or repeated table sizes', n, shape)
        expected_types.remove(shape)
        def encoding(cycle):
            word = 1
            for v in reversed(cycle):
                word = 128 * word + v
            return str(word)
        if next(packed[shape[0]], None) != tuple(encoding(c) for c in starter):
            raise ValueError('JSON and packed Lean witnesses disagree', n, shape)
        if sorted(v for cycle in starter for v in cycle) != list(range(n)):
            raise ValueError('starter misses or repeats a guest', n, shape)
        used = set()
        for labels in maps:
            for cycle in starter:
                table = [labels[v] for v in cycle]
                for a, b in pairwise(table + table[:1]):
                    edge = min(a, b) * n + max(a, b)
                    if edge in used:
                        raise ValueError('repeated neighboring pair', n, shape, a, b)
                    used.add(edge)
        if used != all_pairs:
            raise ValueError('incorrect neighboring pairs', n, shape)
        total += len(used)
    if any(next(rows, None) is not None for rows in packed.values()):
        raise ValueError('extra Lean witness', n)
    if expected_types:
        raise ValueError('missing table sizes', n, expected_types)
    print(f'{n} vertices, {len(starters)} types, {m * len(starters)} rounds, {total} neighboring pairs')
    return total


if __name__ == '__main__':
    print('Total neighboring pairs checked:', validate(101) + validate(103))
