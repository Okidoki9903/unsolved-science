"""Verify the finite bounds by two integer tests, independent of both search programs."""
import argparse
from itertools import combinations
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
# (named previous lower bound, claimed witness size)
BOUNDS = {24:(126,127), 27:(148,150), 28:(156,159), 29:(161,167), 30:(169,174),
          32:(186,192), 33:(194,200), 34:(208,210), 35:(211,219)}


def verify(n, points, count):
    if (len(points) != count or any(len(p) != 3 or
            any(type(x) is not int or not 0 <= x < n for x in p) for p in points)):
        raise ValueError(f'wrong number, shape, or range of the centers for side {n}')
    for i,j in combinations(range(count),2):
        a,b = points[i], points[j]
        if max(sum(x<y for x,y in zip(a,b)),sum(x>y for x,y in zip(a,b))) < 2:
            raise ValueError(f'centers {i} and {j} at side {n} are incompatible')

    cells = set()
    for i, (x,y,z) in enumerate(points):
        arms = {(x+k,y,z) for k in range(n)}
        arms.update((x,y+k,z) for k in range(n))
        arms.update((x,y,z+k) for k in range(n))
        if not cells.isdisjoint(arms):
            raise ValueError(f'overlap at side {n}, center {i}')
        cells.update(arms)
    assert len(cells) == (3*n-2)*count
    return len(cells)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('witnesses', type=Path, nargs='?', default=HERE/'packings.json')
    args = parser.parse_args()
    data = json.loads(args.witnesses.read_text())
    if set(data) != {str(n) for n in BOUNDS}:
        raise ValueError('side list differs from the nine claimed bounds')
    for n,(baseline,num) in BOUNDS.items():
        cells = verify(n,data[str(n)],num)
        assert num > baseline
        print(f'n={n}: {num} centers, {num*(num-1)//2} pairs, {cells} occupied cells, previous {baseline}')


if __name__ == '__main__':
    main()
