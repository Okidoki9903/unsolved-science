"""Exact 3-dimensional Weisfeiler--Leman refinement, with a common color palette."""
from collections import Counter
import json


def parity_graph(fibers, odd):
    vertices = [
        (i, bits)
        for i in range(fibers)
        for bits in range(1 << fibers)
        if not ((bits >> i) & 1) and bits.bit_count() % 2 == int(odd and i == 0)
    ]
    return [
        [i != j and (left >> j) % 2 == (right >> i) % 2 for j, right in vertices]
        for i, left in vertices
    ]


def clique_count(graph, size):
    def extend(candidates, needed):
        if needed == 1:
            return len(candidates)
        return sum(
            extend([w for w in candidates[index + 1:] if graph[v][w]], needed - 1)
            for index, v in enumerate(candidates)
        )

    return extend(list(range(len(graph))), size)


def compare_3wl(left, right):
    n = len(left)
    assert len(right) == n

    def atomic(graph):
        def pair(i, j):
            return 0 if i == j else 1 if graph[i][j] else 2
        return [
            (pair(i, j), pair(i, k), pair(j, k))
            for i in range(n) for j in range(n) for k in range(n)
        ]

    initial = [atomic(left), atomic(right)]
    palette = {signature: i for i, signature in enumerate(sorted(set(initial[0] + initial[1])))}
    colors = [[palette[s] for s in signatures] for signatures in initial]
    history = []
    while True:
        histograms = [Counter(c) for c in colors]
        same = histograms[0] == histograms[1]
        history.append({"joint_classes": len(palette), "equal_histograms": same})
        if not same:
            return history

        # Intern full exact tuples in a shared mapping. Old colors are retained, so
        # unchanged joint class count implies a stable joint partition.
        previous_count = len(palette)
        palette = {}
        refined = []
        for c in colors:
            next_colors = []
            for i in range(n):
                for j in range(n):
                    for k in range(n):
                        # For the SAME replacement w keep the three coordinate colors together.
                        # Pack this ordered triple injectively, then sort for the multiset.
                        replacements = [
                            (c[(w * n + j) * n + k] * previous_count + c[(i * n + w) * n + k])
                            * previous_count + c[(i * n + j) * n + w]
                            for w in range(n)
                        ]
                        sig = (c[(i * n + j) * n + k], tuple(sorted(replacements)))
                        next_colors.append(palette.setdefault(sig, len(palette)))
            refined.append(next_colors)
        colors = refined
        if len(palette) == previous_count:
            assert Counter(colors[0]) == Counter(colors[1])
            return history


def main():
    outcomes = []
    for fibers, expect_equal, expected_cliques in [(4, False, 8), (5, True, 64)]:
        left, right = (parity_graph(fibers, odd) for odd in (False, True))
        # Both sides are plain adjacency arrays; the WL and clique routines do not
        # receive the vertex assignments, fiber colors, or parity constraints.
        counts = [clique_count(graph, fibers) for graph in (left, right)]
        assert counts == [expected_cliques, 0]
        degrees = {sum(row) for graph in (left, right) for row in graph}
        assert len(degrees) == 1
        history = compare_3wl(left, right)
        assert history[-1]["equal_histograms"] == expect_equal
        outcomes.append({"base_size": fibers, "vertices": len(left), "degree": degrees.pop(),
                         "base_size_cliques": counts, "refinement": history})

    # Relabel the odd 16-vertex graph to check invariance.
    graph = parity_graph(4, True)
    perm = [(7 * i + 1) % len(graph) for i in range(len(graph))]
    reordered = [[graph[i][j] for j in perm] for i in perm]
    assert compare_3wl(graph, reordered)[-1]["equal_histograms"]
    print(json.dumps(outcomes, indent=2))


if __name__ == "__main__":
    main()
