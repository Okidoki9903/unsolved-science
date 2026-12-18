"""Replay the ten-row trade on the four published pure-snake constructions."""

import argparse
import json
import runpy
from collections import Counter, deque
from itertools import combinations, product
from pathlib import Path


PERMUTATION = (0, 1, 2, 4, 3, 5, 7, 6, 8, 9)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def witness(rows, start):
    """Return the ten translations if the block meets the common local formula."""
    subset = rows[start : start + 10]
    for sign in (1, -1):
        canonical = [sorted(sign * x for x in row) for row in subset]
        left, private, right = canonical[0]
        for j, row in enumerate(canonical):
            step = (j + 1) // 2
            if row != [left + step, private + step - 2 * j, right + step - j]:
                break
        else:
            entry = sign * left
            exit_vertex = sign * (left + 5)
            all_labels = {x for row in subset for x in row}
            if (all_labels.intersection(rows[start - 1]) != {entry}
                    or all_labels.intersection(rows[start + 10]) != {exit_vertex}):
                continue
            return [sign * (canonical[p][1] - canonical[j][1])
                    for j, p in enumerate(PERMUTATION)]
    return None


def menu(rows):
    sites = {}
    start = 1
    while start + 10 < len(rows):
        shift = witness(rows, start)
        if shift is None:
            start += 1
        else:
            sites[start] = shift
            start += 12
    return sites


def replace(rows, sites, word):
    changed = list(rows)
    for (start, shifts), choice in zip(sites.items(), word, strict=True):
        if choice:
            for i, shift in enumerate(shifts, start):
                changed[i] = tuple(x + shift for x in rows[i])
    return changed


def inventory(rows):
    return tuple(tuple(b - a for a, b in combinations(row, 2)) for row in rows)


def verify(seed, rows, sites):
    n = len(rows)
    differences = inventory(rows)
    require(differences == inventory(seed), "indexed directed differences")
    values = sorted(abs(d) for row in differences for d in row)
    require(values == list(range(1, 3*n)) + [3*n + (n % 4 >= 2)], "spectrum")
    labels = {x for row in rows for x in row}
    require(labels == {x for row in seed for x in row}, "vertex inventory")
    require(n % 4 < 2 or 3 * n not in labels, "hooked forbidden label")
    require(len(labels) == 2*n+1, "wrong vertex count")

    # Negative integers identify block nodes, so even vertex zero needs no escape.
    adjacency = {x: [] for x in labels}
    for i, row in enumerate(rows, 1):
        adjacency[-i] = list(row)
        for x in row:
            adjacency[x].append(-i)
    degree = 2 * max(len(adjacency[x]) for x in labels)
    require(degree <= 6, "degree bound")
    start = min(set(seed[0]) - set(seed[1]))
    end = min(set(seed[-1]) - set(seed[-2]))
    parent = {start: None}
    pending = deque([start])
    while pending:
        vertex = pending.popleft()
        for child in adjacency[vertex]:
            if child not in parent:
                parent[child] = vertex
                pending.append(child)
    require(len(parent) == 3*n+1, "incidence graph disconnected")
    # This connected graph on 3n+1 nodes has exactly 3n edges, so it is a tree.
    path = []
    vertex = end
    while vertex is not None:
        path.append(vertex)
        vertex = parent[vertex]
    spine = path[::-1][::2]
    index = position = 0
    word = []
    while index < n:
        if index in sites:
            value = len(adjacency[spine[position+1]])
            require(value in (2, 3), "unreadable switched window")
            word.append(int(value == 3))
            position += 4 if value == 3 else 10
            index += 10
        else:
            position += 1
            index += 1
    require(position + 1 == len(spine), "wrong spine length")
    return tuple(word), degree


def main():
    parser = argparse.ArgumentParser()
    default = Path(__file__).with_name("seed-check.py")
    parser.add_argument("--seed-check", type=Path, default=default,
                        help="path to the pinned #3794 pure-snake checker")
    args = parser.parse_args()
    source = runpy.run_path(str(args.seed_check))
    build = [source["construct_" + name] for name in ("zero", "one", "two", "three")]
    degrees = Counter()
    example = {}
    order_count = families = words_checked = 0
    minimum_surplus = None
    for n in [*range(28, 261), 401, 602, 803, 1000, 1001, 1002, 1003]:
        m, residue = divmod(n, 4)
        seed = [tuple(row) for row in build[residue](m)]
        source["verify"](n, seed)
        sites = menu(seed)
        k = len(sites)
        require(12 * k >= n - 94, "uniform lower bound")
        surplus = 12 * k - n + 94
        minimum_surplus = surplus if minimum_surplus is None else min(surplus, minimum_surplus)
        if 1 <= k <= 6:
            words = product((0, 1), repeat=k)
            families += 1
        else:
            words = sorted({(0,) * k, (1,) * k, tuple(i % 2 for i in range(k)),
                            tuple((i % 3) == 0 for i in range(k))})
        for word in words:
            actual, degree = verify(seed, replace(seed, sites, word), sites)
            require(actual == word, "incidence decoding failed")
            degrees[degree] += 1
            words_checked += 1
        order_count += 1
        if n >= 1000:
            example[n] = k
    print(json.dumps({"orders": order_count, "through_consecutive": 260,
                      "exhaustive_nontrivial_families": families,
                      "word_checks": words_checked, "degrees": degrees,
                      "minimum_sampled_surplus_over_12k_ge_N_minus_94": minimum_surplus,
                      "sites": example}, indent=2))


if __name__ == "__main__":
    main()
