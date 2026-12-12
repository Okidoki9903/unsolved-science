"""Exact certificate for all twisted rings of n >= 3 claws.

Use four bit matrices per prefix. Row x records the possible outputs
from input x. Each matrix works at one value of the incoming sum.
"""

from functools import lru_cache
from itertools import combinations, permutations, product
import json


def subset_images(rows):
    """Table of unions of the rows selected by each input bit mask."""
    table = [0]
    for row in rows:
        table += [mask | row for mask in table]
    return table


def certify(group):
    def add(x, y):
        return x ^ y if group == "V4" else (x + y) % 4

    def total(values):
        value = 0
        for x in values:
            value = add(value, x)
        return value

    states = [[] for _ in range(4)]
    for triple in product(range(1, 4), repeat=3):
        states[total(triple)].append(triple)

    def transfer(b, s):
        """b lists the center first. The three spokes must be nonzero."""
        target = states[add(s, total(b))]
        return tuple(sum(1 << j for j, y in enumerate(target)
                         if all(y[i] != add(x[i], b[i + 1]) for i in range(3)))
                     for x in states[s])

    @lru_cache(maxsize=100_000)
    def paired(rows, end):
        size = len(states[end])
        return any((a & b).bit_count() >= size - 1 for a, b in combinations(rows, 2))

    letters = list(product(range(4), repeat=4))
    tables = {}
    pair_checks = 0
    for b in letters:
        blocks = []
        for s in range(4):
            rows = transfer(b, s)
            # Pull each pair of outputs back through this one step.
            for i, j in combinations(range(len(states[add(s, total(b))])), 2):
                chosen = (1 << i) | (1 << j)
                if sum(bool(row & chosen) for row in rows) < 2:
                    raise AssertionError((group, b, s, i, j))
                pair_checks += 1
            blocks.append(subset_images(rows))
        tables[b] = (total(b), blocks)

    identity = tuple(tuple(1 << i for i in range(len(layer))) for layer in states)
    frontier = {(0, identity): [()]}
    unresolved = []
    for depth in range(1, 5):
        following = {}
        for (shift, blocks), words in frontier.items():
            for b in letters[1:] if depth == 1 else letters:
                change, maps = tables[b]
                end = add(shift, change)
                result = []
                for s, rows in enumerate(blocks):
                    extend = maps[add(s, shift)]
                    new = tuple(extend[row] for row in rows)
                    if paired(new, add(s, end)):
                        break
                    result.append(new)
                else:
                    # Retain the words as well, for the n=3 classification.
                    key = (end, tuple(result))
                    following.setdefault(key, []).extend(w + (b,) for w in words)
        frontier = following
        unresolved.append(len(frontier))
        if depth == 3:
            exceptional = three_claws(frontier, states, total)
    if frontier:
        raise AssertionError("Four claws did not suffice")
    return {"group": group, "output_pairs": pair_checks,
            "unresolved_products": unresolved,
            "three_claw_exceptions_with_nonzero_first": exceptional}


def three_claws(frontier, states, total):
    """For each seam check the exact exceptional words with first letter nonzero."""
    exceptions = {}
    for perm in permutations(range(3)):
        failed = set()
        for (shift, blocks), words in frontier.items():
            if shift != 0:
                continue
            if not any(row & (1 << layer.index(tuple(x[i] for i in perm)))
                       for layer, rows in zip(states, blocks) for x, row in zip(layer, rows)):
                failed.update(words)
        fixed = [i for i in range(3) if perm[i] == i]
        expected = set()
        if len(fixed) == 1:
            def one(value):
                return tuple(value if j == fixed[0] + 1 else 0 for j in range(4))
            expected = {(one(a), one(b), one(c)) for a in range(1, 4)
                        for b, c in product(range(4), repeat=2) if total((a, b, c)) == 0}
        if failed != expected:
            raise AssertionError((perm, failed ^ expected))
        exceptions["".join(map(str, perm))] = len(failed)
    return exceptions


if __name__ == "__main__":
    print(json.dumps([certify(g) for g in ("V4", "Z4")], indent=2))
