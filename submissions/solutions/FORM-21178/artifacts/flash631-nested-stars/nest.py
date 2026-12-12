"""Construct nested three- and four-leaf stars. All modular work uses integers."""

from itertools import permutations

# A row is (inner centre, outer centre, three common leaves).
# The label q denotes the fixed point at order q + 1.


def three(q):
    t = q // 3
    return {1: (-t, t+1), t: (2, t-2), t+1: (t, 1)}


def five(q):
    t = q // 5
    return {
        1: (t, 1-t),
        t-1: (2*t, -t-1),
        2*t+1: (2*t, 1),
        t+1: (-t, 2*t+1),
        2*t: (-2, 2*t+2),
        t: (2*t-2, 2-t),
    }


def scale(rows, k):
    return {k*d: (k*x, k*y) for d, (x, y) in rows.items()}


def changes(q):
    if q % 45 == 0:
        return scale(five(45) | scale(three(9), 5), q // 45)
    if q % 15 == 0:
        pairs = [(-1, 2), (-1, 3), (-4, 7), (-6, -5),
                 (-4, -6), (-2, -7), (-3, -5)]
        return scale(dict(enumerate(pairs, start=1)), q // 15)
    if q % 9 == 0:
        return scale(three(9), q // 9)
    if q % 3 == 0:
        return three(q)
    if q % 5 == 0 and q > 5:
        return five(q)
    return {}


def base(q, full, extra):
    """One representative per orbit. Use q odd, q >= 5, q >= 7 for extra."""
    replacements = changes(q)
    half = (q + 1) // 2
    for d in range(1, half):
        x, y = replacements.get(d, (-d, 2*d))
        for sign in ((1, -1) if full else (1,)):
            e = sign * d % q
            h = q if extra and e in (1, 2, 4) else e * half % q
            yield 0, e, h, sign*x % q, sign*y % q
    if extra:
        yield 0, q, half, 1, 2
        yield q, 0, q-half, q-1, q-2


def six():
    for x, y in permutations(range(6), 2):
        if x == 5:
            z = (y - 2) % 5
        elif y == 5:
            z = (x - 1) % 5
        elif y == (x + 1) % 5:
            z = 5
        else:
            z = (2*x - y) % 5
        yield y, x, *(i for i in range(6) if i not in (x, y, z))


def nesting(v, h):
    """Yield a design of indices 3h,4h. Larger indices repeat occurrences."""
    if v < 5 or h < 1 or h*(v-1) % 2:
        raise ValueError("Need v >= 5, h >= 1 and h(v-1) even.")
    q = v if v % 2 else v - 1
    while h:
        if v == 6:
            yield from six()
        else:
            for row in base(q, h >= 2, q != v):
                for j in range(q):
                    yield tuple((p + j) % q if p != q else q for p in row)
        h -= min(2, h)
