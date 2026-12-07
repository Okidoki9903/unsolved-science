"""Check type-103 tiling witnesses using the original integer cell triples."""
from collections import Counter
from pathlib import Path


def cell_set(a, b):
    # In a triple of sum 1, all coordinates lie between -max(a,b) and max(a,b).
    # Indeed, their pairwise differences have absolute value below max(a,b).
    bound = max(a, b)
    cells = set()
    for i in range(-bound, bound + 1):
        for j in range(-bound, bound + 1):
            k = 1-i-j
            if all(1-a <= d < b for d in (j-i, k-j, i-k)):
                cells.add((i, j, k))
    return cells


def verify_case(a, b, stream):
    cells = cell_set(a, b)
    ordered = sorted(cells)
    covered = set()
    counts = Counter()
    position = 0
    for code in stream:
        while position < len(ordered) and ordered[position] in covered:
            position += 1
        if position == len(ordered):
            raise ValueError(f'extra tile in B({a},{b})')
        i, j, k = ordered[position]
        if code == 'R':  # Translates of {e1,e2,e3}.
            shape = [(i,j,k), (i+1,j,k-1), (i,j+1,k-1)]
        else:
            direction = {'X':(1,0,-1), 'Y':(0,1,-1), 'D':(1,-1,0)}.get(code)
            if direction is None:
                raise ValueError(f'unknown prototile {code!r}')
            di, dj, dk = direction
            shape = [(i+t*di,j+t*dj,k+t*dk) for t in range(3)]
        for cell in shape:
            if cell not in cells or cell in covered:
                raise ValueError(f'overlap or exterior cell {cell} in B({a},{b})')
            covered.add(cell)
        counts[code] += 1
    if covered != cells:
        raise ValueError(f'incomplete cover of B({a},{b})')
    if 6*counts['R'] != 3*(a-b)**2 - a-b:
        raise ValueError('stone count disagrees with the Conway–Lagarias invariant')
    return len(cells), counts['R']


def target_cases():
    exceptions = {(77,85), (80,88), (83,91), (86,94), (89,97)}
    window = set()
    for b in range(61,65):
        for a in range(2,b+1):
            d = b-a
            if d >= 3 and (a-d) % 3 == 0 and 1 <= (a-d)//3 < d*(d-1)//2:
                window.add((a,b))
    return exceptions | window


def main():
    cases = {}
    for line in Path(__file__).with_name('tilings.txt').read_text().splitlines():
        a, b, stream = line.split()
        a, b = int(a), int(b)
        if (a,b) in cases:
            raise ValueError(f'duplicate B({a},{b})')
        cases[a,b] = verify_case(a, b, stream)
    if set(cases) != target_cases():
        raise ValueError(f'incorrect case set: {set(cases) ^ target_cases()}')
    for (a,b), (cells,stones) in sorted(cases.items(),key=lambda item:(item[0][1],item[0][0])):
        print(f'B({a},{b}): {cells} cells, {cells//3} tiles, {stones} right stones')
    print(f'{len(cases)} complete tilings, {sum(c for c,_ in cases.values())} covered cells')


if __name__ == '__main__':
    main()
