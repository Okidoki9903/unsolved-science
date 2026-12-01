"""Exactly check the stress and anchoring certificate on finite test cases."""

import argparse
import json
from collections import Counter
from fractions import Fraction
from itertools import combinations

DIRECTIONS = ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))
INWARD = ((1, 0), (0, 1), (-1, -1))


def barycentric(point, side):
    x, y = point
    return x, y, side - x - y


def edge(p, q):
    return tuple(sorted((p, q)))


def subtract(p, q):
    return p[0] - q[0], p[1] - q[1]


def norm_squared(p):
    x, y = p
    return x*x + x*y + y*y


def triangle_stress(points, weights):
    for p, q in combinations(points, 2):
        a, = set(points) - {p, q}
        x, y = subtract(p, a)
        z, t = subtract(q, a)
        determinant = abs(x*t - y*z)
        weights[edge(p, q)] += Fraction(2*x*z + x*t + y*z + 2*y*t, determinant)


def check(side, hole):
    points = {(x, y) for x in range(side + 1) for y in range(side - x + 1)}
    points.remove(hole)
    neighbors = [(hole[0] + x, hole[1] + y) for x, y in DIRECTIONS]
    neighbors = [q for q in neighbors if q in points]
    corner = len(neighbors) == 2
    weights = Counter()
    faces = Counter()

    def add(face):
        if hole not in face:
            triangle_stress(face, weights)
            faces.update(edge(p, q) for p, q in combinations(face, 2))

    for x in range(side):
        for y in range(side - x):
            add(((x, y), (x+1, y), (x, y+1)))
            if x+y < side-1:
                add(((x+1, y), (x, y+1), (x+1, y+1)))
    for i in range(1, len(neighbors) - 1):
        add((neighbors[0], neighbors[i], neighbors[i + 1]))

    reactions = Counter()
    for (p, q), degree in faces.items():
        if degree == 2:
            continue
        assert degree == 1
        common = [i for i, (a, b) in enumerate(zip(barycentric(p, side), barycentric(q, side))) if a == b == 0]
        if common:
            wall, = common
            length_sq = norm_squared(subtract(p, q))
            assert length_sq in (1, 4)
            scaled_half_length = 3 if length_sq == 1 else 6
            reactions[p, wall] += scaled_half_length
            reactions[q, wall] += scaled_half_length
        else:
            assert corner and (p, q) == edge(*neighbors)
            weights[p, q] += 3
            for endpoint in (p, q):
                wall, = [i for i, value in enumerate(barycentric(endpoint, side)) if value == 0]
                reactions[endpoint, wall] += 6

    contacts = {edge((x, y), (x+dx, y+dy)) for x, y in points for dx, dy in DIRECTIONS if (x+dx, y+dy) in points}
    walls = {(p, i) for p in points for i, c in enumerate(barycentric(p, side)) if c == 0}
    assert contacts == {e for e, w in weights.items() if w != 0}
    assert all(weights[e] >= 1 for e in contacts)
    assert set(reactions) == walls and all(r >= 3 for r in reactions.values())
    assert sum(weights.values()) == 3 * side * side

    balance = {p: [0, 0] for p in points}
    for (p, q), weight in weights.items():
        x, y = subtract(p, q)
        a, b = 2*x + y, x + 2*y
        balance[p][0] += weight * a
        balance[p][1] += weight * b
        balance[q][0] -= weight * a
        balance[q][1] -= weight * b
    for (p, wall), weight in reactions.items():
        a, b = INWARD[wall]
        balance[p][0] += weight * a
        balance[p][1] += weight * b
    assert all(total == [0, 0] for total in balance.values())

    # Check that each boundary site has an intact chain to a retained corner.
    for p, wall in walls:
        position = barycentric(p, side)
        found = False
        for target in range(3):
            if target == wall:
                continue
            other, = {0, 1, 2} - {wall, target}
            for step in range(position[other] + 1):
                next_position = list(position)
                next_position[target] += step
                next_position[other] -= step
                if tuple(next_position[:2]) == hole:
                    break
            else:
                found = True
        assert found

    vacancy = barycentric(hole, side)
    for p in points:
        position = barycentric(p, side)
        assert sum(a != b for a, b in zip(position, vacancy)) >= 2
    return len(points), len(contacts), len(walls)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--max-side', type=int, default=28)
    parser.add_argument('--all-orientations', action='store_true')
    args = parser.parse_args()
    counts = Counter()
    points = contacts = walls = 0
    for side in range(2, args.max_side + 1):
        for x in range(side + 1):
            for y in range(side - x + 1):
                z = side - x - y
                if not args.all_orientations and not x <= y <= z:
                    continue
                n, c, w = check(side, (x, y))
                points += n
                contacts += c
                walls += w
                counts[('corner', 'edge', 'interior')[sum(v > 0 for v in (x, y, z)) - 1]] += 1
    print(json.dumps({
        'max_side': args.max_side,
        'all_orientations': args.all_orientations,
        'vacancy_cases': sum(counts.values()),
        'cases_by_type': dict(counts),
        'point_equilibria_checked': points,
        'contact_weights_checked': contacts,
        'wall_weights_checked': walls,
    }, indent=2))


if __name__ == '__main__':
    main()
