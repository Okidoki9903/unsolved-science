"""Literal checks for the 4m and 4m+3 nested Skolem constructions."""

from collections import deque
from itertools import combinations, product
import json
from pathlib import Path
from random import Random


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def binary_steps(pair_count, bits):
    require(len(bits) == pair_count // 2 and set(bits) <= {0, 1}, "binary choices")
    chunks = "".join("RRLL" if bit else "RLRL" for bit in bits)
    return chunks + "RL" * (pair_count % 2)


def ordinary_parameters(m):
    pairs = [(12 * m - j, 4 * m - 2 * j) for j in range(2 * m)]
    pairs += [(10 * m, 4 * m - 1), (8 * m - 1, 2 * m - 1)]
    pairs += [(8 * m - 1 - a, 4 * m - 1 - 2 * a) for a in range(1, m)]
    pairs += [(7 * m - 1 - b, 2 * m - 3 - 2 * b) for b in range(m - 2)]
    return pairs + [(5 * m + 1, 1)]


def hooked_parameters(m):
    pairs = [(12 * m + 10, 2 * m + 1)]
    pairs += [(12 * m + 8 - j, 4 * m + 1 - 2 * j - 2 * (j >= m))
              for j in range(2 * m - 1)]
    pairs += [(10 * m + 8, 4 * m + 3), (9 * m + 8, 1)]
    return pairs + [(8 * m + 6 - j, 4 * m + 2 - 2 * j) for j in range(2 * m + 1)]


def verify_pairing(pairs, hooked):
    n = len(pairs)
    positions = sorted(value for w, g in pairs for value in (w - n - g, w - n))
    target = list(range(1, 2 * n)) + [2 * n + hooked]
    require(positions == target, "Skolem pairing positions")
    require(sorted(g for _, g in pairs) == list(range(1, n + 1)), "Skolem pairing gaps")


def nested(pairs, moves, from_right):
    require(len(moves) + 1 == len(pairs), "width and move counts")
    left, right = 0, pairs[0][0]
    triangles = []
    for i, (width, gap) in enumerate(pairs):
        if i and moves[i - 1] == "R":
            right = left + width
        elif i:
            left = right - width
        private = right - gap if from_right(i, left, gap) else left + gap
        triangles.append((left, right, private))
    return triangles


def ordinary(m, bits):
    pairs = ordinary_parameters(m)
    require(len(pairs) == 4 * m, "ordinary order")
    verify_pairing(pairs, False)
    moves = binary_steps(m, bits) + "L" + "RL" * (m - 2) + "RR"
    return nested(pairs, moves, lambda i, left, gap:
                  i in (2 * m, 2 * m + 1) or (i < 2 * m and left + gap > 3 * m))


def hooked(m, bits):
    pairs = hooked_parameters(m)
    require(len(pairs) == 4 * m + 3, "hooked order")
    verify_pairing(pairs, True)
    suffix = ("RLL" * ((2 * m + 2) // 3))[:2 * m]
    moves = "R" + binary_steps(m - 1, bits) + "RLL" + suffix
    return nested(pairs, moves, lambda i, left, gap:
                  i == 2 * m or (0 < i < 2 * m and left + gap > 2 * m - 2))


def tree_code(tree):
    """Canonicalize a colored incidence tree independently of its move sequence."""
    pending = deque(v for v in tree if len(tree[v]) == 1)
    degrees = {v: len(tree[v]) for v in tree}
    remaining = len(tree)
    while remaining > 2:
        size = len(pending)
        require(size > 0, "tree has a leaf")
        remaining -= size
        for _ in range(size):
            leaf = pending.popleft()
            for neighbor in tree[leaf]:
                degrees[neighbor] -= 1
                if degrees[neighbor] == 1:
                    pending.append(neighbor)

    def encode(v, parent):
        children = sorted(encode(w, v) for w in tree[v] if w != parent)
        return ("B" if v < 0 else "V") + "(" + "".join(children) + ")"

    return min(encode(center, None) for center in pending)


def labeled_graph(triangles):
    """Check the label spectrum and return the vertex and block incidence graphs."""
    n = len(triangles)
    hooked = n % 4 >= 2
    incidence, graph = {}, {}
    differences = []
    for i, row in enumerate(triangles, 1):
        require(len(set(row)) == 3, "three distinct labels in each triangle")
        incidence[-i] = set(row)
        for label in row:
            incidence.setdefault(label, set()).add(-i)
        for a, b in combinations(row, 2):
            graph.setdefault(a, set()).add(b)
            graph.setdefault(b, set()).add(a)
            differences.append(abs(a - b))
    require(sorted(differences) == list(range(1, 3 * n)) + [3 * n + hooked], "literal spectrum")
    require(len(graph) == 2 * n + 1 and min(graph) == 0 and max(graph) == 3 * n + hooked,
            "label count and range")
    require(not hooked or 3 * n not in graph, "omitted hooked vertex")
    seen = {0}
    queue = [0]
    for v in queue:
        for w in incidence[v] - seen:
            seen.add(w)
            queue.append(w)
    require(len(seen) == len(incidence), "connected incidence tree")
    return graph, incidence


def check(triangles, use_code=False):
    n = len(triangles)
    graph, incidence = labeled_graph(triangles)
    degree = max(map(len, graph.values()))
    require(degree <= 8, "degree bound")
    cuts = {v for v in graph if len(incidence[v]) > 1}
    require(3 * len(cuts) >= n - 1, "cut count")
    cut_neighbors = {v: graph[v] & cuts for v in cuts}
    if len(cuts) >= 2:
        ends = [v for v in cuts if len(cut_neighbors[v]) == 1]
        require(len(ends) == 2 and max(map(len, cut_neighbors.values())) <= 2, "cut path degrees")
        path = [ends[0]]
        while following := cut_neighbors[path[-1]] - set(path[-2:-1]):
            (next_vertex,) = following
            require(next_vertex not in path, "cut path has no cycle")
            path.append(next_vertex)
        require(set(path) == cuts, "cut path visits every cut vertex")
        signature = tuple(len(graph[v]) for v in path)
        signature = min(signature, signature[::-1])
    else:
        signature = tuple(len(graph[v]) for v in cuts)
    return degree, signature, tree_code(incidence) if use_code else None


def census(build, residue, first_m):
    exact = {}
    degree_six = {}
    degree = 0
    for m in range(first_m, 15):
        width = (m - (residue == 3)) // 2
        signatures, encodings = set(), set()
        restricted = set()
        for bits in product((0, 1), repeat=width):
            current, sig, code = check(build(m, bits), True)
            degree = max(degree, current)
            signatures.add(sig)
            encodings.add(code)
            if degree_six_choice(m, residue, bits):
                require(current <= 6 and 2 * len(sig) >= 4 * m + residue - 1, "degree-six subfamily")
                restricted.add(code)
        require(len(signatures) == len(encodings) == 2**width, "pairwise nonisomorphic")
        fixed = int(residue == 3 or m % 2 == 0)
        require(len(restricted) == 2 ** (width - fixed), "degree-six choice count")
        exact[4 * m + residue] = 2**width
        degree_six[4 * m + residue] = len(restricted)

    rng = Random(10213 + residue)
    sampled = 0
    for m in (15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 129, 256, 257):
        width = (m - (residue == 3)) // 2
        choices = [(0,) * width, (1,) * width]
        choices += [tuple(rng.randrange(2) for _ in range(width)) for _ in range(8)]
        for bits in choices:
            current, sig, _ = check(build(m, bits))
            degree = max(degree, current)
            if degree_six_choice(m, residue, bits):
                require(current <= 6 and 2 * len(sig) >= 4 * m + residue - 1, "degree-six subfamily")
            sampled += 1
    return {
        "distinctTypesByOrder": exact,
        "degreeSixTypesByOrder": degree_six,
        "exhaustiveLabelings": sum(exact.values()),
        "sampledLabelings": sampled,
        "largestSample": 4 * 257 + residue,
        "maximumDegree": degree,
    }


def degree_six_choice(m, residue, bits):
    return (m % 2 != 0 or bits[-1] == 0) if residue == 0 else bits[0] == 0


def main():
    small = json.loads(Path(__file__).with_name("small.json").read_text(encoding="utf-8"))
    base_orders = sorted(map(int, small["literalBase"]))
    require(base_orders == [2, 3, 4], "base orders")
    for n, rows in small["literalBase"].items():
        require(len(rows) == int(n), "small fixture order")
        degree, signature, _ = check(rows, True)
        require(degree <= 6 and 2 * len(signature) >= int(n) - 1, "degree-six base")
    degree, signature, _ = check(hooked(1, ()), True)
    require(degree <= 6 and 2 * len(signature) >= 6, "degree-six order-seven base")
    small_counts = {}
    for degree_bound, bucket in ((8, "hookedSmall"), (6, "degreeSixHookedSmall")):
        counts = {7: 1}
        require(sorted(map(int, small[bucket])) == [11, 15, 19, 23, 27],
                "small hooked order inventory")
        for key, witnesses in small[bucket].items():
            n = int(key)
            m = (n - 3) // 4
            pairs = hooked_parameters(m)
            require(len(pairs) == n, "small hooked order")
            verify_pairing(pairs, True)
            codes = set()
            for witness in witnesses:
                moves = witness["moves"]
                right_set = set(witness["rightPrivateRows"])
                require(set(moves) <= {"L", "R"} and right_set <= set(range(n)), "small witness format")
                rows = nested(pairs, moves, lambda i, *_: i in right_set)
                degree, signature, code = check(rows, True)
                require(degree <= degree_bound, "small hooked degree bound")
                if degree_bound == 6:
                    require(2 * len(signature) >= n - 1, "small degree-six cut count")
                codes.add(code)
            exponent = max(0, (m - 1) // 2 - (degree_bound == 6))
            require(len(witnesses) == len(codes) == 2 ** exponent, "small hooked lower count")
            counts[n] = len(codes)
        small_counts[degree_bound] = counts
    results = {
        "ordinary": census(ordinary, 0, 2),
        "hooked": census(hooked, 3, 7),
        "literalBases": base_orders,
        "smallHookedTypesByDegreeBound": small_counts,
    }
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
