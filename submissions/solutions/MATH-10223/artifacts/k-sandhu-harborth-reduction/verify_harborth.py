import math
from fractions import Fraction
from itertools import combinations


def common_leg(n):
    """Scale the triples (k²-1, 2k, k²+1) to one common leg."""
    leg = math.lcm(*(2 * k for k in range(2, n + 2)))
    triples = [((k * k - 1) * (leg // (2 * k)), leg,
                (k * k + 1) * (leg // (2 * k)))
               for k in range(2, n + 2)]
    assert len({x for x, _, _ in triples}) == n
    for x, y, h in triples:
        assert x > 0 and x * x + y * y == h * h
    return triples


def orientation(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def on_segment(a, b, p):
    return (orientation(a, b, p) == 0 and
            min(a[0], b[0]) <= p[0] <= max(a[0], b[0]) and
            min(a[1], b[1]) <= p[1] <= max(a[1], b[1]))


def intersects(a, b, c, d):
    ab_c, ab_d = orientation(a, b, c), orientation(a, b, d)
    cd_a, cd_b = orientation(c, d, a), orientation(c, d, b)
    if ab_c * ab_d < 0 and cd_a * cd_b < 0:
        return True
    return (on_segment(a, b, c) or on_segment(a, b, d) or
            on_segment(c, d, a) or on_segment(c, d, b))


def integral_edge(a, b):
    squared = (a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2
    return math.isqrt(squared) ** 2 == squared


def verify_drawing(points, edges):
    assert len(set(points)) == len(points)
    for u, v in edges:
        assert integral_edge(points[u], points[v])
    for (a, b), (c, d) in combinations(edges, 2):
        if len({a, b, c, d}) == 4:
            assert not intersects(points[a], points[b], points[c], points[d])
    for u, v in edges:
        for w in range(len(points)):
            if w not in (u, v):
                assert not on_segment(points[u], points[v], points[w])


def bipartite(n):
    triples = common_leg(n)
    y = triples[0][1]
    points = [(0, y), (0, -y)] + [(x, 0) for x, _, _ in triples]
    edges = [(u, v) for u in (0, 1) for v in range(2, n + 2)]
    return points, edges


def verify_scaling():
    # Rational coordinates AND rational lengths are needed for integral lengths.
    pts = [(Fraction(0), Fraction(0)),
           (Fraction(3, 10), Fraction(2, 5)),
           (Fraction(3, 10), Fraction(0))]
    lengths = [Fraction(1, 2), Fraction(3, 10), Fraction(2, 5)]
    pairs = [(0, 1), (0, 2), (1, 2)]
    factor = math.lcm(*(z.denominator for p in pts for z in p),
                      *(d.denominator for d in lengths))
    scaled = [(int(factor * x), int(factor * y)) for x, y in pts]
    for (i, j), d in zip(pairs, lengths):
        dx, dy = pts[i][0] - pts[j][0], pts[i][1] - pts[j][1]
        assert dx * dx + dy * dy == d * d
        assert (factor * d).denominator == 1
        assert integral_edge(scaled[i], scaled[j])


def main():
    for n in range(1, 11):
        common_leg(n)
    for n in (3, 4, 5):
        verify_drawing(*bipartite(n))
    cycles = {
        3: [(0, 0), (3, 0), (3, 4)],
        4: [(0, 0), (6, 0), (6, 4), (0, 4)],
        5: [(0, 0), (3, 0), (6, 0), (6, 4), (0, 4)],
        6: [(0, 0), (3, 0), (6, 0), (6, 4), (3, 4), (0, 4)],
    }
    for n, points in cycles.items():
        verify_drawing(points, [(i, (i + 1) % n) for i in range(n)])
    for n in (4, 5):
        verify_drawing(*bipartite(n))
    verify_scaling()
    print('All exact arithmetic checks passed.')


if __name__ == '__main__':
    main()
