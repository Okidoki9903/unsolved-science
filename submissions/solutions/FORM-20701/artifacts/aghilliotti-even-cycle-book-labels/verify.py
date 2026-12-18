"""Reproduce the total labels from alternating-extremes positions."""

from itertools import product


def book_labels(r, triangles):
    total_vertices = 4 * r + triangles + 2
    total_edges = 6 * r + 2 * triangles + 1
    left, right = 1, total_vertices
    lowest = r + 3
    used = {left, right}
    edges = [(left, right)]

    positions = [j // 2 if j % 2 == 0 else r - j // 2 for j in range(r + 1)]
    assert sorted(positions) == list(range(r + 1))
    for j, (a, b) in enumerate(zip(positions, positions[1:])):
        shift = r + 2 + r * (j % 2)
        lower, upper = sorted((a + shift, b + shift))
        distance = r - j
        assert upper - lower == distance
        labels = [lower, distance + 1, right - distance, upper]
        assert len(set(labels)) == 4 and used.isdisjoint(labels)
        used.update(labels)
        for u, v in zip(labels[::2], labels[1::2]):
            edges.extend(((left, u), (u, v), (v, right)))

    triangle_labels = sorted(set(range(1, right + 1)) - used)
    assert len(triangle_labels) == triangles
    for label in triangle_labels:
        edges.extend(((left, label), (label, right)))
    assert len(set(edges)) == len(edges) == total_edges
    assert {v for edge in edges for v in edge} == set(range(1, right + 1))
    magic = total_vertices + total_edges + lowest
    edge_labels = [magic - a - b for a, b in edges]
    assert sorted(edge_labels) == list(range(right + 1, right + total_edges + 1))
    return magic


if __name__ == "__main__":
    inputs = list(product(range(1, 81), range(1, 81)))
    inputs += [(1, 10_000), (10_000, 1), (997, 1_003)]
    for squares_halved, triangles in inputs:
        assert book_labels(squares_halved, triangles) == 11 * squares_halved + 3 * triangles + 6
    print(f"Verified total labels in {len(inputs)} books, including three large controls.")
