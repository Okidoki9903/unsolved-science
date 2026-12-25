"""Bound the number of missing sums for the transverse 45-cap placement family in AG(6, 3).

The family is from iis:2611.00053, steps 4–5. The 45-cap is built from
the Hill model in Holden (arXiv:2611.19543, Sections 2 and 4).
"""

from collections import Counter
from itertools import combinations, product
from math import prod


if not __debug__:
    raise SystemExit("Run without -O so that assertions are checked.")

VECTORS = tuple(product(range(3), repeat=5))
WIDTH = 81
SIZE = 243
POWERS = (1, 3, 9, 27)


def encode(vector):
    point = 0
    for coordinate in vector:
        point = 3 * point + coordinate % 3
    return point


def dot(u, v):
    return sum(a * b for a, b in zip(u, v)) % 3


def addition_table(dimension):
    vectors = tuple(product(range(3), repeat=dimension))
    return tuple(tuple(encode(a + b for a, b in zip(u, v)) for v in vectors) for u in vectors)


ADD = addition_table(5)
NEG = tuple(row.index(0) for row in ADD)


def cap(points, add=ADD, neg=NEG):
    points = set(points)
    return all(neg[add[a][b]] not in points for a, b in combinations(points, 2))


def normals(start, stop):
    for normal in VECTORS[start:stop]:
        if next(c for c in normal if c) == 1:
            yield normal


def fibers(points, normal):
    sections = [[], [], []]
    for point in points:
        sections[dot(VECTORS[point], normal)].append(point)
    return sections


def cube(points):
    origin = points[0]
    shifted = {ADD[p][NEG[origin]] for p in points}
    for a, b, c in combinations(shifted - {0}, 3):
        ab, ac, bc = ADD[a][b], ADD[a][c], ADD[b][c]
        if shifted == {0, a, b, c, ab, ac, bc, ADD[ab][c]}:
            return True
    return False


def double_cube(points):
    for normal in normals(1, WIDTH):
        sections = sorted(fibers(points, normal), key=len)
        if list(map(len, sections)) == [2, 8, 8] and all(cube(s) for s in sections[1:]):
            return True
    return False


def template():
    supports = ('123', '124', '135', '146', '156', '236', '245', '256', '345', '346')
    hill = set()
    for support in supports:
        for signs in product((1, 2), repeat=3):
            point = [0] * 6
            for index, value in zip(support, signs):
                point[int(index) - 1] = value
            hill.add(tuple(point))
    hill.update(p for p in product((1, 2), repeat=6) if prod(p) % 3 == 1)
    add6 = addition_table(6)
    neg6 = tuple(row.index(0) for row in add6)
    assert len(hill) == 112 and cap(map(encode, hill), add6, neg6)
    section = sorted(encode(p[:2] + p[3:]) for p in hill if sum(p[2:5]) % 3 == 1)
    assert len(section) == 45 and cap(section)
    count_18918 = 0
    a2 = []
    for normal in normals(1, SIZE):
        sections = fibers(section, normal)
        sizes = list(map(len, sections))
        if sorted(sizes) != [9, 18, 18]:
            continue
        count_18918 += 1
        pivot = next(i for i, c in enumerate(normal) if c)
        offset = sizes.index(9)

        def project(p):
            vector = VECTORS[p]
            return encode(vector[:pivot] + vector[pivot + 1:])

        # Thackeray Lemma 2.2 and the property after Lemma 2.3 give 45 A2 directions, all satisfying
        # the double-cube test on both 18-point corners.
        if all(double_cube([project(p) for p in s]) for s in sections if len(s) == 18):
            a2.append((normal, pivot, offset))
    assert count_18918 == 55 and len(a2) == 45
    normal, pivot, offset = a2[0]
    points = sorted(((dot(normal, VECTORS[p]) - offset) % 3) * WIDTH
                    + encode(VECTORS[p][:pivot] + VECTORS[p][pivot + 1:]) for p in section)
    assert [sum(p // WIDTH == j for p in points) for j in range(3)] == [9, 18, 18]
    assert cap(points)
    return points, normal


def extend(span, direction):
    return (span + tuple(ADD[p][direction] for p in span)
            + tuple(ADD[p][NEG[direction]] for p in span))


def corner_maps(source, target):
    """Find all linear parts of affine bijections from source onto target."""
    span = (min(source),)
    checks = []
    for _ in POWERS:
        larger_spans = (extend(span, ADD[p][NEG[span[0]]]) for p in source if p not in span)
        enlarged = max(larger_spans, key=lambda new: sum(p in source for p in new))
        checks.append(tuple(i for i in range(len(span), len(enlarged)) if enlarged[i] in source))
        span = enlarged
    assert len(span) == WIDTH and len(set(span)) == WIDTH
    standard_basis = [span.index(ADD[span[0]][i]) for i in POWERS]

    linear_parts = set()

    def visit(images, depth):
        origin = images[0]
        if depth == len(POWERS):
            linear_parts.add(tuple(ADD[images[i]][NEG[origin]] for i in standard_basis))
            return
        for point in target:
            if point in images:
                continue
            new = extend(images, ADD[point][NEG[origin]])
            if all(new[i] in target for i in checks[depth]):
                visit(new, depth + 1)

    for point in target:
        visit((point,), 0)
    return linear_parts


def linear_image(columns, point):
    image = 0
    for column, power in zip(columns, POWERS):
        coefficient = point // power % 3
        if coefficient:
            image = ADD[image][column if coefficient == 1 else NEG[column]]
    return image


def linear_parts(points):
    corners = {j: {p % WIDTH for p in points if p // WIDTH == j} for j in (1, 2)}
    maps = {(i, j): corner_maps(corners[i], corners[j]) for i, j in product((1, 2), repeat=2)}
    assert all(len(parts) == 16 for parts in maps.values())
    # A transverse template's corners at r and 3-r meet left corner l
    # and right corner h. Compose the resulting h -> 3-r and r -> l linear parts
    # on their shared four-dimensional translation space.
    parts = {tuple(linear_image(p, column) for column in q)
             for r, l, h in product((1, 2), repeat=3)
             for p in maps[r, l] for q in maps[h, 3 - r]}
    assert len(parts) == 64, len(parts)
    return sorted(parts)


def placements(points, parts):
    coordinates = tuple(divmod(p, WIDTH) for p in points)
    for part in parts:
        images = [linear_image(part, y) for y in range(WIDTH)]
        for sign, skew in product((1, 2), range(WIDTH)):
            shifts = (0, skew, NEG[skew])
            yield tuple((sign * j % 3) * WIDTH + ADD[images[y]][shifts[j]]
                        for j, y in coordinates)


def delta():
    # Barycentric coordinates i, j, 2-i-j. Axes over each vertex, cubes over midpoints.
    points = []
    for i, j in product(range(3), repeat=2):
        if i+j <= 2:
            vertex = 2 in (i, j, 2-i-j)
            for v in product(range(3), repeat=3):
                if v.count(0) == (2 if vertex else 0):
                    points.append(encode((i, j)+v))
    assert len(points) == 42 and cap(points)
    counts = Counter()
    for u in normals(1, SIZE):
        sections = fibers(points, u)
        sizes = tuple(sorted(map(len, sections)))
        for r in sections:
            if len(r) == 18:
                assert any(len(s) == 9 for v in normals(1, SIZE) if v != u for s in fibers(r, v))
                counts[sizes] += 1
    assert counts == {(6, 18, 18): 8, (7, 17, 18): 18, (12, 12, 18): 6}
    assert any(len(s) == 20 for v in normals(1, SIZE) for s in fibers(points, v))
    print("Delta 18-sections containing a 9-point three-flat", dict(counts))


def check():
    points, normal = template()
    parts = linear_parts(points)
    counts = Counter()
    for right in placements(points, parts):
        pairs = [[] for _ in range(SIZE)]
        for i, x in enumerate(points):
            for j, y in enumerate(right):
                pairs[ADD[x][y]].append((i, j))
        holes = [NEG[s] for s, edges in enumerate(pairs) if not edges]
        if len(holes) == 22 and all(not e or len(e) > 4 for e in pairs):
            assert cap(holes)
            counts["Hill"] += 1
            continue

        # To erase a sum of multiplicity k <= 4, at least one endpoint
        # of each pair must disappear. Each endpoint carries 12/k units.
        load = [0] * 90
        for edges in pairs:
            if 1 <= len(edges) <= 4:
                for i, j in edges:
                    load[i] += 12 // len(edges)
                    load[45+j] += 12 // len(edges)
        upper = len(holes) + sum(sorted(load)[-4:]) // 12
        assert upper <= 7
        counts[upper] += 1

    assert counts == {"Hill": 16, 2: 144, 3: 1488, 4: 3856, 5: 3488, 6: 1216, 7: 160}
    print("Normal", normal, "linear parts", len(parts), "placements", sum(counts.values()))
    print("Upper bounds on available middle positions", dict(counts))


if __name__ == "__main__":
    delta()
    check()
