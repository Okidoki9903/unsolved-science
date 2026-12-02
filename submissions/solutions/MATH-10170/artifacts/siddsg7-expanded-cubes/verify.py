"""Verify tripod centers by independent pair and occupied-cell checks."""

import hashlib
import itertools
import json
from pathlib import Path

DIR = Path(__file__).resolve().parent
COUNTS = {26: 144, 27: 148, 28: 156, 29: 161, 30: 169, 31: 175,
          32: 186, 33: 194, 34: 202, 35: 211}
PUBLISHED = [0, 1, 2, 5, 8, 11, 14, 19, 23, 28, 32, 38, 43, 49, 55, 61,
             68, 75, 80, 87, 95, 104, 110, 121, 126, 136, 144]


def simple_constructions(last_size):
    best = PUBLISHED + [0] * (last_size + 1 - len(PUBLISHED))
    for size in range(1, last_size + 1):
        for factor in range(1, size):
            best[size] = max(best[size], best[factor] + best[size - factor])
            if factor > 1 and size % factor == 0:
                best[size] = max(best[size], best[factor] * best[size // factor])
    return best


def verify(path, size, count):
    points = [tuple(map(int, row.split())) for row in path.read_text().splitlines() if row.strip()]
    assert len(points) == count and len(set(points)) == count
    assert all(len(p) == 3 and all(0 <= x < size for x in p) for p in points)
    for a, b in itertools.combinations(points, 2):
        less = sum(x < y for x, y in zip(a, b))
        more = sum(x > y for x, y in zip(a, b))
        assert max(less, more) >= 2, (a, b)
    occupied = set()
    for point in points:
        cells = {point}
        for axis in range(3):
            for distance in range(1, size):
                cell = list(point)
                cell[axis] += distance
                cells.add(tuple(cell))
        assert len(cells) == 3 * size - 2
        assert occupied.isdisjoint(cells), point
        occupied.update(cells)
    return {'tripods': count, 'occupied_cells': len(occupied),
            'sha256': hashlib.sha256(path.read_bytes()).hexdigest()}


def main():
    baseline = simple_constructions(max(COUNTS))
    info = {}
    for size, count in COUNTS.items():
        witness = DIR / ('seed26.txt' if size == 26 else f'n{size}.txt')
        info[size] = {**verify(witness, size, count), 'sum_product_baseline': baseline[size]}
        if size > 26:
            assert count > baseline[size]
    print(json.dumps(info, indent=2))


if __name__ == '__main__':
    main()
