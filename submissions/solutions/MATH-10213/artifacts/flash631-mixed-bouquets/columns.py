"""Replay independent seed substitutions in each of 49 outer columns.

Run with Python 3.10 or newer. This script uses only the standard library.
The fixed inputs and their construction sources are given in COLUMNS.md.
"""

from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations, permutations, product
import json


SNAKE = ((0, 1, 15), (1, 6, 14), (14, 2, 4), (2, 9, 13), (9, 3, 12))
SUM_TRIPLES = ((1, 5, 6), (2, 8, 10), (3, 9, 12), (4, 7, 11))
INNER_CAP = ((0, 5, 9), (0, 7, 10), (0, 6, 8), (0, 11, 12))
RULERS = ((0, 1, 7, 23), (0, 2, 14, 19), (0, 3, 13, 21), (0, 4, 15, 24))
LANGFORD = {
    0: ((1, 9), (3, 10), (5, 11), (2, 7), (8, 12), (13, 16), (4, 6), (14, 15)),
    1: ((1, 11), (3, 12), (5, 13), (7, 14), (2, 8), (4, 9), (6, 10)),
}
HOOKED_SKOLEM = ((1, 4), (5, 7), (2, 3))
PAIRS = ((0, 1), (1, 2), (0, 2))


def check(condition, message):
    if not condition:
        raise ValueError(message)


def directed(rows):
    return [tuple(row[j] - row[i] for i, j in PAIRS) for row in rows]


def literal_vertices(rows):
    return {v for row in rows for v in row}


def tree(rows):
    """Root the full incidence graph at label zero. Negative IDs denote triangles."""
    adj = defaultdict(list)
    for i, row in enumerate(rows, 1):
        check(len(set(row)) == 3 and min(row) >= 0, "invalid triangle")
        adj[-i].extend(row)
        for v in row:
            adj[v].append(-i)
    order, parent = [0], {0: None}
    for v in order:
        for w in adj[v]:
            if w == parent[v]:
                continue
            check(w not in parent, "incidence cycle")
            parent[w] = v
            order.append(w)
    check(len(order) == len(adj) == 3 * len(rows) + 1, "incomplete incidence tree")
    # Parentheses encode the unordered rooted tree exactly. Node type follows from depth.
    size, code = {}, {}
    for v in reversed(order):
        children = [w for w in adj[v] if w != parent[v]]
        size[v] = 1 + sum(size[w] for w in children)
        code[v] = "(" + "".join(sorted(code[w] for w in children)) + ")"
    return [(size[t], code[t]) for t in adj[0]]


def verify_spectrum(rows, hooked=False):
    n = len(rows)
    q = 3 * n
    values = literal_vertices(rows)
    check(len(values) == 2 * n + 1 and min(values) == 0 and max(values) == q + hooked,
          "vertex inventory or extremes")
    if hooked:
        check(q not in values, "hooked vertex hole")
    gaps = sorted(abs(x) for triple in directed(rows) for x in triple)
    check(gaps == [*range(1, q), q + hooked], "edge-difference spectrum")


def seed_inputs():
    perm = {0: 0}
    for a, b, c in SUM_TRIPLES:
        cycle = (-a, -c, -b, a, c, b)
        perm.update(zip(cycle, cycle[1:] + cycle[:1]))
    check(set(perm) == set(perm.values()) == set(range(-12, 13)), "inner offset set")
    old_color = {0: 1}
    for z, x, y in SNAKE:
        old_color[x], old_color[y] = [i for i in (1, 2, 3) if i != old_color[z]]
    color = {25 * v + u: i for v, i in old_color.items() if v for u in perm}
    color[0] = old_color[0]
    for _, x, y in INNER_CAP:
        color[x], color[y] = [i for i in (1, 2, 3) if i != old_color[0]]
    top = max(color)
    color[top] = 0
    return perm, {top - v: i for v, i in color.items()}, top


def make_seed(states, perm, top):
    groups = (set(), {-1, -5, 6}, {-1, -5, 6, -6, 1, 5})
    rows = []
    for (z, x, y), state in zip(SNAKE, (0, *states), strict=True):
        for u, v in perm.items():
            h = -u - v if u in groups[state] else 0
            rows.append((25 * z + h, 25 * x + u + h, 25 * y + v + h))
    return [tuple(top - v for v in row) for row in [*rows, *INNER_CAP]]


def outer_columns():
    columns = [(0, 0, 0, 0)]
    for marks in RULERS:
        for p in permutations(range(4)):
            inversions = sum(p[i] > p[j] for i, j in combinations(range(4), 2))
            if inversions % 2 == 0:
                columns.append(tuple(marks[p[i]] - marks[p[0]] for i in range(4)))
    for i, j in combinations(range(4), 2):
        check(sorted(d[j] - d[i] for d in columns) == list(range(-24, 25)),
              "outer difference inventory")
    return columns


def assemble(seeds, columns, color, b):
    result = []
    for seed, digits in zip(seeds, columns, strict=True):
        result.extend(tuple(49 * v + digits[color[v]] for v in row) for row in seed)
    r, d = 3 * b, 8 - b
    top = 3 * len(result) + 24
    result.extend((0, r + d + p, r + d + q) for p, q in LANGFORD[b])
    if b:
        result.extend((0, top + p, top + q) for p, q in HOOKED_SKOLEM)
    return result


def digest(data):
    return sha256(json.dumps(data, separators=(",", ":")).encode("ascii")).hexdigest()


def main():
    verify_spectrum(SNAKE)
    tree(SNAKE)
    perm, color, top = seed_inputs()
    columns = outer_columns()
    seeds, codes = [], set()
    n = 25 * len(SNAKE) + 4
    for states in product(range(3), repeat=4):
        seed = make_seed(states, perm, top)
        verify_spectrum(seed)
        branches = tree(seed)
        check(len(branches) == 1 and branches[0][0] == 3 * n, "private seed root")
        check(literal_vertices(seed) == set(color), "seed label domain")
        colors = [tuple(color[v] for v in row) for row in seed]
        check(all(len(set(row)) == 3 for row in colors), "proper seed rows")
        if not seeds:
            edge_reference, color_reference = directed(seed), colors
        check(directed(seed) == edge_reference and colors == color_reference,
              "changed directed differences or endpoint rows")
        code = branches[0][1]
        if code not in codes:
            seeds.append(seed)
            codes.add(code)
    check(len(seeds) >= len(columns), "too few distinct rooted seeds")
    mixed = seeds[:len(columns)]
    wanted = Counter(tree(seed)[0][1] for seed in mixed)
    experiments = []
    for b in (0, 1):
        control = assemble([mixed[0]] * len(columns), columns, color, b)
        output = assemble(mixed, columns, color, b)
        for rows, expected in ((control, Counter({tree(mixed[0])[0][1]: 49})), (output, wanted)):
            verify_spectrum(rows, hooked=bool(b))
            branches = tree(rows)
            check(all(2 * size < 3 * len(rows) + 1 for size, _ in branches), "centroid")
            check(Counter(size for size, _ in branches) == {3 * n: 49, 3: 8 + 2 * b},
                  "centroid branch sizes")
            check(Counter(code for size, code in branches if size == 3 * n) == expected,
                  "recovered seed multiset")
        check(literal_vertices(control) == literal_vertices(output), "outer label set")
        check(directed(control) == directed(output), "indexed oriented outer differences")
        partition = sorted(sorted(abs(x) for x in triple) for triple in directed(output))
        experiments.append(dict(order=len(output), hooked=bool(b), B=b,
                                vertices=len(literal_vertices(output)), seed_branches=49,
                                distinct_mixed_branches=len(wanted), bare_branches=8 + 2 * b,
                                distinct_seed_branches_per_ruler=[12] * 4,
                                vertex_labels_sha256=digest(sorted(literal_vertices(output))),
                                triangle_partition_sha256=digest(partition),
                                indexed_directed_triples_sha256=digest(directed(output)),
                                control_triangle_rows_sha256=digest(control),
                                mixed_triangle_rows_sha256=digest(output)))
    return dict(base_snake=SNAKE, seed_order=n, seed_inputs_checked=81,
                distinct_rooted_seeds=len(seeds), experiments=experiments)


if __name__ == "__main__":
    print(json.dumps(main(), indent=2))
