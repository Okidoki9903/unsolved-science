"""Construct and independently check graceful nested cacti of order 4*m+1."""

from collections import Counter, deque
from itertools import combinations, product
import json
from random import Random


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def direction_word(m, bits):
    require(m >= 2 and len(bits) == m // 2 and set(bits) <= {0, 1}, "choice domain")
    initial = "".join("RRLL" if bit else "RLRL" for bit in bits)
    return initial + "RL" * (m % 2) + "L" + "RL" * (m - 1) + "R"


def build(m, bits):
    """Return the triangle triples, each written with its endpoints first."""
    word = direction_word(m, bits)
    widths_and_gaps = [(12 * m + 3 - j, 4 * m - 2 * j) for j in range(2 * m)]
    widths_and_gaps += [(10 * m + 3, 4 * m + 1), (8 * m + 2, 2 * m - 1)]
    widths_and_gaps += [(8 * m + 2 - a, 4 * m + 1 - 2 * a) for a in range(1, m + 1)]
    widths_and_gaps += [(7 * m + 2 - b, 2 * m - 1 - 2 * b) for b in range(1, m - 1)]
    widths_and_gaps += [(5 * m + 3, 1)]
    rows = []
    left, right = 0, widths_and_gaps[0][0]
    for j, (width, gap) in enumerate(widths_and_gaps):
        if j:
            if word[j - 1] == "L":
                left = right - width
            else:
                right = left + width
        from_right = j in (2 * m, 2 * m + 1) or (j < 2 * m and left + gap > 3 * m)
        private = right - gap if from_right else left + gap
        rows.append((left, right, private))
    return rows


def graph_and_signature(rows):
    """Check literal labels and recover the cut path from graph edges alone."""
    order = len(rows)
    adjacency = {}
    differences = []
    for row in rows:
        require(len(set(row)) == 3, "distinct labels per triangle")
        for a, b in combinations(row, 2):
            if a not in adjacency:
                adjacency[a] = set()
            if b not in adjacency:
                adjacency[b] = set()
            require(b not in adjacency[a], "repeated edge")
            adjacency[a].add(b)
            adjacency[b].add(a)
            differences.append(abs(a - b))
    require(sorted(differences) == list(range(1, 3 * order + 1)), "graceful differences")
    require(len(adjacency) == 2 * order + 1, "cactus vertex count")
    require(min(adjacency) == 0 and max(adjacency) == 3 * order, "graceful label range")
    require(max(map(len, adjacency.values())) <= 8, "degree bound")
    seen = {0}
    queue = [0]
    for v in queue:
        for w in adjacency[v] - seen:
            seen.add(w)
            queue.append(w)
    require(len(seen) == len(adjacency), "connected graph")

    cuts = {v for v, neighbors in adjacency.items() if len(neighbors) > 2}
    if not cuts:
        require(order == 1, "single-block control")
        return ()
    cut_edges = {v: adjacency[v] & cuts for v in cuts}
    ends = [v for v, neighbors in cut_edges.items() if len(neighbors) == 1]
    require(len(ends) == 2 and max(map(len, cut_edges.values())) == 2, "induced cut path")
    path = [ends[0]]
    while True:
        previous = set(path[-2:-1])
        onward = cut_edges[path[-1]] - previous
        if not onward:
            break
        (next_vertex,) = onward
        require(next_vertex not in path, "induced cut path has no cycle")
        path.append(next_vertex)
    require(set(path) == cuts, "induced cut path visits all cut vertices")
    degree_sequence = tuple(len(adjacency[v]) for v in path)
    return min(degree_sequence, degree_sequence[::-1])


def incidence_tree_code(rows):
    """Canonicalize the unrooted colored incidence tree without the cut-path formula."""
    tree = {}
    for i, row in enumerate(rows, 1):
        block = -i
        tree[block] = set(row)
        for label in row:
            tree.setdefault(label, set()).add(block)
    degrees = {v: len(neighbors) for v, neighbors in tree.items()}
    leaves = deque(v for v in tree if degrees[v] == 1)
    remaining = len(tree)
    while remaining > 2:
        layer = len(leaves)
        require(layer > 0, "incidence component is a tree")
        remaining -= layer
        for _ in range(layer):
            leaf = leaves.popleft()
            for neighbor in tree[leaf]:
                degrees[neighbor] -= 1
                if degrees[neighbor] == 1:
                    leaves.append(neighbor)

    def encode(vertex, parent):
        children = sorted(encode(w, vertex) for w in tree[vertex] if w != parent)
        return ("B" if vertex < 0 else "V") + "(" + "".join(children) + ")"

    return min(encode(center, None) for center in leaves)


def main():
    small = {
        1: [(0, 1, 3)],
        5: [(0, 1, 15), (1, 14, 6), (14, 2, 4), (2, 9, 13), (9, 3, 12)],
    }
    for rows in small.values():
        signature = graph_and_signature(rows)
        require(max(signature, default=2) <= 6 and 2 * len(signature) >= len(rows) - 1,
                "degree-six base")
        incidence_tree_code(rows)
    exhaustive = {}
    degree_six = {}
    for m in range(2, 15):
        signatures, canonical = set(), set()
        restricted = set()
        for bits in product((0, 1), repeat=m // 2):
            rows = build(m, bits)
            signature = graph_and_signature(rows)
            code = incidence_tree_code(rows)
            signatures.add(signature)
            canonical.add(code)
            if m % 2 or not bits[-1]:
                require(max(signature) <= 6 and 2 * len(signature) >= 4 * m, "degree-six subfamily")
                restricted.add(code)
        require(len(signatures) == len(canonical) == 2 ** (m // 2), "all choices are nonisomorphic")
        require(len(restricted) == 2 ** (m // 2 - (m % 2 == 0)), "degree-six choice count")
        exhaustive[4 * m + 1] = len(canonical)
        degree_six[4 * m + 1] = len(restricted)

    rng = Random(10213)
    sampled = 0
    max_degree = 0
    for m in (15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 129, 256, 257):
        width = m // 2
        samples = [(0,) * width, (1,) * width]
        samples += [tuple(rng.randrange(2) for _ in range(width)) for _ in range(8)]
        for bits in samples:
            rows = build(m, bits)
            signature = graph_and_signature(rows)
            if m % 2 or not bits[-1]:
                require(max(signature) <= 6 and 2 * len(signature) >= 4 * m, "degree-six subfamily")
            max_degree = max(max_degree, 2 * max(Counter(v for row in rows for v in row).values()))
            sampled += 1
    print(json.dumps({
        "smallOrders": sorted(small),
        "exhaustiveNonisomorphicByOrder": exhaustive,
        "degreeSixTypesByOrder": degree_six,
        "exhaustiveLabelings": sum(exhaustive.values()),
        "sampledLabelings": sampled,
        "maximumSampledOrder": 4 * 257 + 1,
        "observedMaximumDegree": max_degree,
    }, indent=2))


if __name__ == "__main__":
    main()
