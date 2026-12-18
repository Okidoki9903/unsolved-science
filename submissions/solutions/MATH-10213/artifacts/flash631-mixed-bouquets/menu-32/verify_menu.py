"""Check the independent menu on literal pure snakes and decode unlabelled graphs."""

import argparse
from collections import Counter
import hashlib
from itertools import combinations
import json
from pathlib import Path
import random
import runpy
import subprocess


SIZE = 32
HALF = SIZE // 2
COUNTS = {
    4: (488, 486), 6: (1712, 1712), 8: (8510, 8491), 10: (19690, 19674),
    12: (16875, 16845), 14: (11310, 11296), 16: (6249, 6238), 18: (2400, 2400),
    20: (935, 932), 22: (188, 184), 24: (91, 91), 26: (20, 20), 32: (1, 1),
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def find_sites(rows):
    """Identify formula windows from literal rows, including right-hand windows."""
    sites = {}
    start = 1
    while start + SIZE < len(rows):
        segment = rows[start:start + SIZE]
        for sign in (1, -1):
            a, q, r = sorted(sign * vertex for vertex in segment[0])
            expected = [
                [a + (j + 1) // 2, q + (j + 1) // 2 - 2 * j, r - j // 2]
                for j in range(SIZE)
            ]
            if [sorted(sign * v for v in row) for row in segment] != expected:
                continue
            vertices = {vertex for row in segment for vertex in row}
            if vertices.intersection(rows[start - 1]) != {sign * a}:
                continue
            if vertices.intersection(rows[start + SIZE]) != {sign * (a + HALF)}:
                continue
            sites[start] = (sign, sign * a, sign * (a + HALF))
            start += SIZE
            break
        else:
            start += 1
    return sites


def translate(rows, sign, permutation):
    require(sorted(permutation) == list(range(SIZE)), "private assignment is not a permutation")
    ordered = [sorted(sign * v for v in row) for row in rows]
    shifts = [sign * (ordered[p][1] - ordered[j][1]) for j, p in enumerate(permutation)]
    return [tuple(v + shift for v in row) for row, shift in zip(rows, shifts, strict=True)]


def differences(rows):
    return tuple(tuple(b - a for a, b in combinations(row, 2)) for row in rows)


def census(rows, marks, *, shuffle=None):
    """Extract triangle nodes from simple graph edges; row order is discarded."""
    values = sorted({v for row in rows for v in row})
    ids = list(range(len(values)))
    if shuffle is not None:
        random.Random(shuffle).shuffle(ids)
    rename = dict(zip(values, ids, strict=True))
    adjacency = [set() for _ in ids]
    for row in rows:
        a, b, c = (rename[v] for v in row)
        require(a != b and b != c and a != c, "degenerate triangle")
        for u, v in ((a, b), (b, c), (c, a)):
            require(v not in adjacency[u], "reused graph edge")
            adjacency[u].add(v)
            adjacency[v].add(u)
    triangles = [
        (u, v, w) for u, neighbors in enumerate(adjacency) for v in neighbors
        if u < v for w in neighbors.intersection(adjacency[v]) if v < w
    ]
    require(len(triangles) == len(rows), "graph has an unexpected triangle")
    require(len(values) == 2 * len(rows) + 1, "wrong cactus vertex count")
    blocks = len(values)
    incidence = [[] for _ in range(blocks + len(triangles))]
    for node, triple in enumerate(triangles, start=blocks):
        incidence[node].extend(triple)
        for vertex in triple:
            incidence[vertex].append(node)
    peak = max(map(len, incidence[:blocks]))
    require(peak <= 3, "too many triangles at one vertex")
    for vertex, neighbors in enumerate(adjacency):
        require(len(neighbors) == 2 * len(incidence[vertex]), "wrong graph degree")
    first, last = (rename[v] for v in marks)
    require(first != last, "coincident end marks")
    require(len(incidence[first]) == len(incidence[last]) == 1, "end mark is not a leaf")
    return incidence, blocks, first, last, peak


def marked_path(incidence, first, last):
    parent = {first: None}
    pending = [first]
    for vertex in pending:
        for neighbor in incidence[vertex]:
            if neighbor in parent:
                continue
            parent[neighbor] = vertex
            pending.append(neighbor)
    require(len(parent) == len(incidence), "disconnected incidence graph")
    # Census supplies exactly one fewer edge than nodes.
    path = [last]
    while path[-1] != first:
        path.append(parent[path[-1]])
    path.reverse()
    return path


def code(incidence, first, last, blocks, excluded=frozenset()):
    """Canonical code of a rooted, colored tree with an ordered marked endpoint."""
    def visit(node, prev):
        kind = "E" if node == last else "T" if node >= blocks else "V"
        children = sorted(visit(u, node) for u in incidence[node]
                          if u != prev and (node, u) not in excluded)
        return kind + "".join(children) + "."
    return visit(first, None)


def charge_path(incidence, blocks, path):
    """Partition the incidence tree into path steps with their hanging trees."""
    def off_path_triangles(root, parent):
        total = 0
        pending = [(root, parent)]
        for vertex, previous in pending:
            total += vertex >= blocks
            pending.extend((u, vertex) for u in incidence[vertex] if u != previous)
        return total

    prefix = [0]
    for i in range(0, len(path) - 1, 2):
        vertex, triangle, following = path[i:i + 3]
        incoming = None if i == 0 else path[i - 1]
        side_count = sum(off_path_triangles(u, vertex) for u in incidence[vertex]
                         if u != incoming and u != triangle)
        triangle_side_count = sum(off_path_triangles(u, triangle) for u in incidence[triangle]
                                  if u != vertex and u != following)
        prefix.append(prefix[-1] + 1 + side_count + triangle_side_count)
    require(prefix[-1] == len(incidence) - blocks, "path charges do not partition the triangles")
    return prefix


def decode(incidence, blocks, first, last, starts):
    """Recover window codes using only the graph, end marks, and row offsets."""
    path = marked_path(incidence, first, last)
    total = len(incidence) - blocks
    positions = {charge: 2 * step for step, charge in enumerate(
        charge_path(incidence, blocks, path))}
    recovered = []
    previous_end = 0
    for start in starts:
        require(start > 0 and start >= previous_end and start + SIZE < total,
                "windows must be ordered, disjoint, and interior")
        require(start in positions and start + SIZE in positions, "window boundary missed")
        entry, exit_ = positions[start], positions[start + SIZE]
        excluded = {(path[entry], path[entry - 1]), (path[exit_], path[exit_ + 1])}
        require(len(incidence[path[entry]]) == len(incidence[path[exit_]]) == 2,
                "window port carries a hanging tree")
        recovered.append(((exit_ - entry) // 2,
                          code(incidence, path[entry], path[exit_], blocks, excluded)))
        previous_end = start + SIZE
    return recovered


def check_local(menu):
    """Check representative translations independently of the C# search."""
    seed = [((i + 1) // 2, 100 + (i + 1) // 2 - 2 * i, 200 - i // 2)
            for i in range(SIZE)]
    layers = [set(row[i] for row in seed) for i in range(3)]
    examples = []
    for distance, bucket in menu.items():
        codes = set()
        for index, permutation in enumerate(bucket["samples"]):
            moved = translate(seed, 1, permutation)
            require(differences(moved) == differences(seed), "local directed differences")
            require([set(row[i] for row in moved) for i in range(3)] == layers, "local label sets")
            incidence, blocks, first, last, _ = census(moved, (0, HALF), shuffle=index)
            path = marked_path(incidence, first, last)
            require(len(path) == 2 * distance + 1, "representative distance")
            signature = code(incidence, first, last, blocks)
            require(signature not in codes, "repeated local class")
            codes.add(signature)
            examples.append((distance, permutation, signature))
    return examples


def check_word(seed, sites, word, serial):
    rows = list(seed)
    for (start, (sign, _, _)), (_, permutation, _) in zip(sites.items(), word, strict=True):
        rows[start:start + SIZE] = translate(seed[start:start + SIZE], sign, permutation)
    require(differences(seed) == differences(rows), "full indexed directed differences")
    n = len(rows)
    spectrum = sorted(abs(d) for triple in differences(rows) for d in triple)
    require(spectrum == list(range(1, 3 * n)) + [3 * n + int(n % 4 >= 2)], "full spectrum")
    labels = {v for row in rows for v in row}
    require(labels == {v for row in seed for v in row}, "full label set")
    require(n % 4 < 2 or 3 * n not in labels, "hooked forbidden mark")
    marks = (min(set(seed[0]) - set(seed[1])), min(set(seed[-1]) - set(seed[-2])))
    incidence, blocks, first, last, peak = census(rows, marks, shuffle=serial)
    recovered = decode(incidence, blocks, first, last, sites)
    expect_word(recovered, [(distance, signature) for distance, _, signature in word])
    return incidence, blocks, first, last, peak, recovered


def expect_word(recovered, expected):
    require(recovered == expected, "recovered window classes differ")


def check_rejection(label, expected, function, *args):
    try:
        function(*args)
    except ValueError as error:
        require(str(error) == expected, f"{label} rejected by the wrong check: {error}")
        return label
    raise ValueError(f"accepted negative control: {label}")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("independent_exe", type=Path)
    parser.add_argument("--seed-check", type=Path,
                        default=Path(__file__).resolve().parent.parent / "ten-row" / "seed-check.py")
    args = parser.parse_args()
    raw_output = subprocess.check_output([args.independent_exe.resolve()], text=True)
    enumeration = json.loads(raw_output)
    menu = {int(d): data for d, data in enumeration["by_distance"].items()}
    require(enumeration["rows"] == SIZE, "wrong menu size")
    require({d: (item["raw"], item["classes"]) for d, item in menu.items()} == COUNTS,
            "enumeration differs from expected counts")
    examples = check_local(menu)
    identity = next(example for example in examples if example[0] == SIZE)
    short = examples[0]
    seed_source = runpy.run_path(str(args.seed_check))
    constructors = [seed_source["construct_" + name] for name in ("zero", "one", "two", "three")]
    orders = [*range(28, 261), *range(400, 404), *range(1000, 1004)]
    controls = []
    sign_windows, tested_words, graph_degrees = Counter(), Counter(), Counter()
    adjacent_orders, minimum_surplus = set(), None
    site_counts = {}
    serial = 0

    for n in orders:
        m, residue = divmod(n, 4)
        seed = list(map(tuple, constructors[residue](m)))
        seed_source["verify"](n, seed)
        sites = find_sites(seed)
        starts = list(sites)
        sign_windows.update(sign for sign, _, _ in sites.values())
        if any(b - a == SIZE for a, b in zip(starts, starts[1:])):
            adjacent_orders.add(n)
        k = len(sites)
        surplus = SIZE * k - n + 208
        require(surplus >= 0, "uniform window bound")
        minimum_surplus = surplus if minimum_surplus is None else min(minimum_surplus, surplus)
        if n >= 400:
            site_counts[n] = k
        words = [
            [identity] * k,
            [short] * k,
            [examples[(3 * i + residue) % len(examples)] for i in range(k)],
        ] if k else [[]]
        if 400 <= n < 404:
            require(k > 1 and n in adjacent_orders, "sample family needs adjacent windows")
            words.extend([example, *words[-1][1:]] for example in examples)
        for word in words:
            serial += 1
            result = check_word(seed, sites, word, serial)
            incidence, blocks, first, last, peak, recovered = result
            tested_words[residue] += 1
            graph_degrees[2 * peak] += 1
            if n == 400 and word == [short] * k and not controls:
                prefix = charge_path(incidence, blocks, marked_path(incidence, first, last))
                missing = next(i for i in range(starts[0] + 1, starts[0] + SIZE) if i not in prefix)
                controls.append(check_rejection(
                    "cut inside a charged step", "window boundary missed",
                    decode, incidence, blocks, first, last, [missing],
                ))
                controls.append(check_rejection(
                    "same distance, wrong tree class", "recovered window classes differ",
                    expect_word, recovered, [(examples[1][0], examples[1][2]), *recovered[1:]],
                ))

    controls.append(check_rejection(
        "cyclic block arrangement", "graph has an unexpected triangle",
        census, [(0, 1, 3), (1, 2, 4), (0, 2, 5)], (3, 5),
    ))
    controls.append(check_rejection(
        "four incident triangles", "too many triangles at one vertex",
        census, [(0, 1, 2), (0, 3, 4), (0, 5, 6), (0, 7, 8)], (1, 8),
    ))
    controls.append(check_rejection(
        "duplicate private mark", "private assignment is not a permutation",
        translate, [], 1, [0] * SIZE,
    ))
    require(len(controls) == 5, "negative control coverage")
    require(sign_windows[1] > 0 and sign_windows[-1] > 0, "both reflection cases required")
    report = {
        "menu": {
            "rows": SIZE,
            "search_states": enumeration["states"],
            "raw_permutations": sum(item["raw"] for item in menu.values()),
            "ordered_classes": sum(item["classes"] for item in menu.values()),
            "by_distance": {
                d: {key: value for key, value in item.items() if key != "samples"}
                for d, item in menu.items()
            },
            "python_checked_literal_representatives": len(examples),
        },
        "full_graphs": {
            "seed_source_sha256": hashlib.sha256(args.seed_check.read_bytes()).hexdigest(),
            "orders_checked": len(orders),
            "consecutive_orders": [28, 260],
            "words_checked": serial,
            "words_by_residue": dict(sorted(tested_words.items())),
            "max_degree_counts": dict(sorted(graph_degrees.items())),
            "site_sign_counts": dict(sorted(sign_windows.items())),
            "orders_with_adjacent_windows": len(adjacent_orders),
            "by_order_site_counts": site_counts,
            "minimum_sampled_surplus_over_32k_ge_N_minus_208": minimum_surplus,
            "negative_controls_rejected": controls,
        },
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
