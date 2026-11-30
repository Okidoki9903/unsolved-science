"""Replay the six-point counterexample using only exact integers and fractions."""

from fractions import Fraction
from itertools import combinations, product


DISTANCE = (
    (0, 14, 30, 15, 23, 30),
    (14, 0, 16, 29, 29, 24),
    (30, 16, 0, 19, 18, 30),
    (15, 29, 19, 0, 30, 18),
    (23, 29, 18, 30, 0, 12),
    (30, 24, 30, 18, 12, 0),
)
IMAGES = ({1, 5}, {2, 4}, {3, 5}, {0, 4}, {0, 3}, {1, 2})


def main():
    points = range(len(DISTANCE))
    assert len(IMAGES) == len(DISTANCE)
    for i in points:
        assert len(DISTANCE[i]) == len(DISTANCE)
        assert len(IMAGES[i]) == 2 and IMAGES[i] <= set(points) and i not in IMAGES[i]
        for j in points:
            assert DISTANCE[i][j] == DISTANCE[j][i]
            assert (DISTANCE[i][j] == 0) == (i == j)
            assert DISTANCE[i][j] >= 0
    for i, j, k in product(points, repeat=3):
        assert DISTANCE[i][j] <= DISTANCE[i][k] + DISTANCE[k][j]

    def near(point, image):
        return min(DISTANCE[point][x] for x in IMAGES[image])

    ratios = []
    for i, j in combinations(points, 2):
        hausdorff = max(
            max(near(k, j) for k in IMAGES[i]),
            max(near(k, i) for k in IMAGES[j]),
        )
        source_max = max(DISTANCE[i][j], near(i, i), near(j, j), near(i, j), near(j, i))
        assert 5 * hausdorff <= 4 * source_max
        ratios.append(Fraction(hausdorff, source_max))
        print(f"({i},{j}): H={hausdorff}, M={source_max}")
    assert max(ratios) == Fraction(4, 5)
    print("All triangles and pairs verified. Maximum H/M is 4/5 and no point belongs to its image.")


if __name__ == "__main__":
    main()
