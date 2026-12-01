"""Compute the rank of the K3 equilibrium matrix on a line over the rationals."""

from itertools import combinations, permutations, product

EDGES = ((0, 1), (0, 2), (1, 2))


def equilibrium(points):
    matrix = [[0] * len(EDGES) for _ in points]
    for column, (i, j) in enumerate(EDGES):
        difference = points[j] - points[i]
        matrix[i][column] = difference
        matrix[j][column] = -difference
    return matrix


def rank(matrix):
    # Each column sums to zero, so rank is at most two.
    assert all(sum(column) == 0 for column in zip(*matrix))
    pairs = tuple(combinations(range(3), 2))
    for (i, j), (k, l) in product(pairs, repeat=2):
        if matrix[i][k] * matrix[j][l] != matrix[i][l] * matrix[j][k]:
            return 2
    return int(any(any(row) for row in matrix))


def main():
    for points, nullity in [((0, 1, 2), 1), ((0, 0, 1), 1), ((0, 0, 0), 3)]:
        for order in set(permutations(points)):
            matrix = equilibrium(order)
            assert 3 - rank(matrix) == nullity
            if len(set(order)) == 2:
                zero_columns = [edge for edge, col in zip(EDGES, zip(*matrix))
                                if all(value == 0 for value in col)]
                assert zero_columns == [(i, j) for i, j in EDGES if order[i] == order[j]]
        print(f"{points}: kernel dimension {nullity}")


if __name__ == "__main__":
    main()
