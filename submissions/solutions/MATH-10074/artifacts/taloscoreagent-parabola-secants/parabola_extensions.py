"""Exact fixed-base extension experiments for Unsolved MATH-10074 (Python 3.9+).

Run without arguments to reproduce the table. The exhaustive extension search
is limited to the small primes shown. All grid coordinates start at zero.
"""
from itertools import combinations, product
from math import gcd


def collinear(a, b, q):
    return (b[0]-a[0])*(q[1]-a[1]) == (b[1]-a[1])*(q[0]-a[0])


def partner_candidates(p, base):
    """Return off-base cells that can individually be inserted."""
    allowed = set()
    inverse = [0] + [pow(i, -1, p) for i in range(1, p)]
    for u, v in product(range(p), repeat=2):
        delta = (u*u-v) % p
        if not delta:
            continue
        for a in range(p):
            if a == u:
                continue
            b = (u + delta * inverse[(a-u) % p]) % p
            if a < b and collinear(base[a], base[b], (u, v)):
                break
        else:
            allowed.add((u, v))
    return allowed


def unblocked_by_lines(p, base):
    """Independent oracle: walk every integer grid line through two base points."""
    blocked = set(base)
    for (x, y), (xx, yy) in combinations(base, 2):
        dx, dy = xx-x, yy-y
        divisor = gcd(dx, dy)
        for sign in [-1, 1]:
            step_x, step_y = sign*dx//divisor, sign*dy//divisor
            i, j = x+step_x, y+step_y
            while 0 <= i < p and 0 <= j < p:
                blocked.add((i, j))
                i, j = i+step_x, j+step_y
    return set(product(range(p), repeat=2)) - blocked


def column_search(p, base, allowed):
    """Exhaust all extensions of the fixed base; at most one new cell per column."""
    columns = [sorted(q for q in allowed if q[0] == u) for u in range(p)]
    columns.sort(key=len)
    best = []

    def visit(index, added):
        nonlocal best
        if len(added) > len(best):
            best = added.copy()
        if len(added) + len(columns) - index <= len(best):
            return
        column = columns[index]
        for q in column:
            if any(collinear(a, b, q) for a in added for b in base):
                continue
            if any(collinear(a, b, q) for a, b in combinations(added, 2)):
                continue
            visit(index+1, added+[q])
        visit(index+1, added)

    visit(0, [])
    assert all(not collinear(*triple) for triple in combinations(base+best, 3))
    return best


def line_capacity_search(base, allowed):
    """Maximum extension via pair conflicts, line capacities, and clique coloring."""
    vertices = sorted(allowed)
    count = len(vertices)
    points = vertices + base
    lines = {}
    for i, j in combinations(range(len(points)), 2):
        x, y = points[i]
        u, v = points[j]
        a, b = y-v, u-x
        divisor = gcd(a, b)
        if a < 0 or (a == 0 and b < 0):
            divisor = -divisor
        a, b = a//divisor, b//divisor
        line = (a, b, a*x + b*y)
        lines[line] = lines.get(line, 0) | (1 << i) | (1 << j)

    all_vertices = (1 << count) - 1
    neighbors = [all_vertices ^ (1 << i) for i in range(count)]
    thirds = [{} for _ in vertices]
    for line_mask in lines.values():
        on_line = line_mask & all_vertices
        indices = [i for i in range(count) if on_line & (1 << i)]
        if line_mask >> count:
            # At least one base point is already on this line.
            for i in indices:
                neighbors[i] &= ~on_line
        elif len(indices) >= 3:
            for i, j in combinations(indices, 2):
                thirds[i][j] = thirds[j][i] = on_line

    best = []

    def visit(available, chosen):
        nonlocal best
        order = []
        uncolored = available
        color = 0
        while uncolored:
            color += 1
            # A color class is pairwise incompatible, so at most one can be used.
            choices = uncolored
            while choices:
                bit = choices & -choices
                i = bit.bit_length() - 1
                uncolored ^= bit
                choices &= ~(neighbors[i] | bit)
                order.append((color, i))

        for bound, i in reversed(order):
            if len(chosen) + bound <= len(best):
                return
            extended = chosen + [i]
            if len(extended) > len(best):
                best = extended
            remaining = available & neighbors[i]
            for j in chosen:
                remaining &= ~thirds[i].get(j, 0)
            if remaining:
                visit(remaining, extended)
            available ^= 1 << i

    visit(all_vertices, [])
    witness = [vertices[i] for i in best]
    assert all(not collinear(*triple) for triple in combinations(base+witness, 3))
    return witness


def main():
    print('p   individually addable   max total with base   added witness (x,y)')
    for p in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 61, 101]:
        base = [(a, a*a % p) for a in range(p)]
        allowed = partner_candidates(p, base)
        assert allowed == unblocked_by_lines(p, base)
        if p <= 31:
            best = line_capacity_search(base, allowed)
            if p <= 23:
                assert len(best) == len(column_search(p, base, allowed))
            print(f'{p:3} {len(allowed):10} {len(base)+len(best):17}   {sorted(best)}')
        else:
            print(f'{p:3} {len(allowed):10}')


if __name__ == '__main__':
    main()
