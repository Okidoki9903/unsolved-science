"""Construct L-nestings of a diamond into a four-leaf star on range(v)."""

from ast import literal_eval
from collections import defaultdict
from itertools import permutations, product
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent


def read_lists(filename):
    text = (HERE / filename).read_text(encoding="utf-8")
    pattern = r"def (\w+) : List Row :=\s*(\[[^\]]+\])"
    return {name: literal_eval(rows) for name, rows in re.findall(pattern, text)}


def develop(n, q, row):
    def shift(x, z):
        if x >= n // q * q:
            return x
        return x // q * q + (x + z) % q

    for z in range(q):
        yield tuple(shift(x, z) for x in row)


def read_tables():
    full, cross = defaultdict(list), {}
    for line in (HERE / "even.txt").read_text(encoding="ascii").splitlines():
        n, q, *row = map(int, line.split())
        full[n].extend(develop(n, q, row))
    for name, rows in read_lists("Cyclic.lean").items():
        n = int(name[1:])
        table = [r for row in rows for r in develop(n, n, row)]
        if n % 2:
            full[n] = table
        else:
            cross[n // 2] = table
    small = read_lists("Small.lean")
    full[8] = small["eight"]
    return dict(full), cross, small["six"]


FULL, CROSS, SIX = read_tables()


def split_order(k, minimum):
    for t in range(max(5, (k + 5) // 6), k // 4 + 1):
        if t not in (8, 9) and t % 6 not in (1, 5):
            continue
        rem = k - 4 * t
        if rem == 0 or minimum <= rem <= t:
            return t, rem, 0
        if 2 * minimum <= rem <= 2 * t:
            return t, rem // 2, (rem + 1) // 2
    raise ValueError(k)


def coordinate(t, x, a, y):
    """Return x + a*y. Field digits are coefficients in ascending order."""
    if t == 8:  # z^3 = z + 1 over F2
        while a:
            if a & 1:
                x ^= y
            a >>= 1
            y <<= 1
            if y & 8:
                y ^= 11
        return x
    if t == 9:  # z^2 = -1 over F3
        b, c = divmod(a, 3)
        d, e = divmod(y, 3)
        return (x % 3 + c*e - b*d) % 3 + 3*((x // 3 + b*e + c*d) % 3)
    return (x + a*y) % t


def mapped(rows, labels):
    for row in rows:
        yield tuple(labels[x] for x in row)


def basic(v):
    if v == 5:
        for x, d in product(range(5), (1, 2)):
            yield x, (x+2*d)%5, (x-2*d)%5, (x+d)%5, (x-d)%5
        return
    if v in FULL:
        yield from FULL[v]
        return
    k, odd = divmod(v, 2)
    t, m, r = split_order(k, 3 if odd else 5)
    groups = []
    offset = 0
    for size in (t, t, t, t, m, r):
        groups.append(range(offset, offset + size))
        if size:
            labels = list(range(2*offset, 2*(offset+size)))
            if odd:
                labels.append(2*k)
            yield from mapped(basic(len(labels)), labels)
        offset += size
    for x, y in product(range(t), repeat=2):
        columns = [x, y] + [coordinate(t, x, a, y) for a in range(1, 5)]
        block = [g[j] for g, j in zip(groups, columns) if j < len(g)]
        labels = [2*z + bit for bit in (0, 1) for z in block]
        yield from mapped(CROSS[len(block)], labels)


def six_double():
    for i in range(5):
        pairs = [(5, i), ((i+1)%5, (i-1)%5), ((i+2)%5, (i-2)%5)]
        for j in range(3):
            for x, y in permutations(pairs[j]):
                step = 1 if x < y else -1
                yield x, *pairs[(j-step)%3], *pairs[(j+step)%3]


def nesting(v, h=1):
    """Return rows with indices (5h, 4h), retaining repeated occurrences."""
    if v < 5 or h < 1 or (v, h) == (6, 1):
        raise ValueError((v, h))
    if v != 6:
        for _ in range(h):
            yield from basic(v)
        return
    if h % 2:
        for row in SIX:
            yield from develop(6, 3, row)
        h -= 3
    for _ in range(h // 2):
        yield from six_double()
