"""Independent checks using unordered edges of the actual rows."""

from collections import Counter
from itertools import combinations, product
from math import comb

from nest import CROSS, FULL, coordinate, nesting


def check(v, rows, h=1, multipartite=False):
    pairs = {(i, j) for i, j in combinations(range(v), 2)
             if not multipartite or j - i != v // 2}
    counts = [Counter(), Counter()]
    distinct = [set(), set()]
    n = 0
    for x, a, b, c, d in rows:
        sites = {x, a, b, c, d}
        assert len(sites) == 5 and min(sites) >= 0 and max(sites) < v
        leaves = sites - {x}
        star = frozenset(tuple(sorted((x, y))) for y in leaves)
        diamond = frozenset(combinations(sorted(leaves), 2)) - {tuple(sorted((c, d)))}
        assert len(star) == 4 and len(diamond) == 5 and star.isdisjoint(diamond)
        for i, edges in enumerate((star, diamond)):
            counts[i].update(edges)
            distinct[i].add(edges)
        n += 1
    assert n == h * len(pairs)
    for i in range(2):
        assert counts[i] == {e: (4+i)*h for e in pairs}, (v, h, i)
    sizes = tuple(map(len, distinct))
    if multipartite or (h == 1 and v >= 7 and v != 8) or (v, h) == (6, 2):
        assert sizes == (n, n), (v, h, sizes)
    if (v, h) == (8, 1) and not multipartite:
        assert sizes == (26, 28)
    return n


def test():
    assert __debug__, "Run without optimization"
    odd = set(range(7, 40, 2)) | {43, 45}
    even = set(range(10, 40, 2)) | {42, 44, 46, 48, 52, 54, 58, 62}
    assert set(FULL) == odd | even | {8} and set(CROSS) == {4, 5, 6}
    for name, orders in (("odd", odd), ("even", even)):
        n = sum(check(v, FULL[v]) for v in sorted(orders))
        print(name, len(orders), "complete seeds,", n, "rows")
    for b, rows in CROSS.items():
        print("groups of two", b, check(2*b, rows, multipartite=True), "rows")
    for t in (5, 7, 8, 9, 11, 13, 25, 35):
        blocks = [(x, y, *(coordinate(t, x, a, y) for a in range(1, 5)))
                  for x, y in product(range(t), repeat=2)]
        for i, j in combinations(range(6), 2):
            assert {(r[i], r[j]) for r in blocks} == set(product(range(t), repeat=2))
    for v, h in ((5, 1), (6, 2), (6, 3), (6, 5), (8, 1), (8, 2), (41, 3)):
        print("v, h", v, h, check(v, nesting(v, h), h), "rows")
    orders = list(range(7, 131)) + [183, 195, 209, 264]
    n = sum(check(v, nesting(v)) for v in orders)
    assert n == sum(comb(v, 2) for v in orders)
    print("complete designs at (5,4)", len(orders), "orders,", n, "rows")
    bad = list(nesting(8))
    x, a, b, c, d = bad[0]
    bad[0] = x, c, b, a, d
    try:
        check(8, bad)
    except AssertionError as error:
        assert error.args == ((8, 1, 1),)
    else:
        raise AssertionError("failed to detect the changed diamond")
    print("changed-diamond control rejected")


if __name__ == "__main__":
    test()
