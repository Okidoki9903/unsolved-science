"""Verify the 106 and 107 point six-dimensional section tests using integers."""
from fractions import Fraction
from itertools import product

if not __debug__:
    raise SystemExit("Run without -O so that assertions are checked.")

WEIGHTS = {
    (44, 43, 19): (238, 14, 42, 2, 120, -8, 128, 100000),
    (45, 42, 19): (-1889, -225, 0, 0, 290, -22, 154, 100000),
    (43, 43, 20): (386, 24, 386, 24, 233, -17, 202, 100000),
    (44, 42, 20): (357, 13, 298, 22, 259, -19, 207, 100000),
    (44, 43, 20): (112, 2, 33, 1, 165, -12, 146, 100000),
    (45, 42, 20): (-1977, -237, 0, 0, 320, -26, 176, 100000),
    (43, 43, 21): (156, 5, 156, 5, 298, -22, 203, 100000),
    (44, 42, 21): (266, 6, 31, 0, 354, -27, 217, 100000),
    (45, 41, 21): (-85564, -10392, 17225, 1073, 3092, -258, 4627, 0),
    (44, 41, 22): (43575, 2863, 21690, 1491, 9503, -16, 8141, 0),
    (43, 42, 22): (48351, 3812, 13386, 837, 842, -22, 5126, 0),
    (43, 41, 23): (40307, 2209, 22088, 1491, 11706, 703, 9111, 0),
    (42, 42, 23): (23112, 1445, 37870, 2616, 13683, 901, 8684, 0),
    (42, 41, 24): (28735, 1377, 17225, 1073, 18321, 1204, 8578, 0),
}


def moments(x, y, z):
    n = x+y+z
    return 3*(x*x+y*y+z*z)-n*n, (3*x-n)*(3*y-n)*(3*z-n)


def anchors(n):
    ratios = {}
    for a in range(46):
        for b in range(a+1):
            c = n-a-b
            if n-87 <= c <= b:
                q, h = moments(a, b, c)
                ratios[a, b, c] = Fraction(-h, q)
    if n == 107:
        return {t for t, r in ratios.items() if r >= Fraction(n*n-729, 729-n)}
    special = {t for t in ratios if sum(t[:2]) >= 86 and t[:2] != (45, 41)}
    assert min(ratios[t] for t in special) > max(ratios[t] for t in ratios.keys()-special)
    return special


def allowed(t, exceptional=False):
    if sum(t) <= 41:
        return True
    if sum(t) > 45 or max(t) > 18:
        return False
    return (exceptional and sum(t) == 42) or min(t) <= 9 or max(t) <= 15


def rows(n, index):
    for x, y in product(range(20), repeat=2):
        r = x, y, n-x-y
        if not 0 <= r[2] <= 19 or not allowed(r):
            continue
        if index < 2 and x != min(r):
            continue
        if index == 0 and y > r[2]:
            continue
        yield r


def check(a, b, c):
    n = a+b+c
    q, h = moments(a, b, c)
    weights = WEIGHTS[a, b, c]
    assert weights[-1] >= 0 and (not weights[-1] or a+b >= 86 and b >= 42)
    count, low = 0, None
    for u, v, w in product(rows(a, 0), rows(b, 1), rows(c, 2)):
        for d in range(3):
            lines = [(u[i], v[(i+d) % 3], w[(i-d) % 3]) for i in range(3)]
            if not all(allowed(t, exceptional=(n == 106)) for t in lines):
                break
            sizes = list(map(sum, lines))
            q1, h1 = moments(*sizes)
            if min(sizes) < n-87 or h1*q < h*q1:
                break
        else:
            values = []
            for r in (u, v, w):
                s = sum(r)
                qr, hr = moments(*r)
                values.extend((121*qr-s*(243-s), 121*hr-s*(243-s*s)))
            mixed = sum(u[i]*v[j]*w[(-i-j) % 3] for i, j in product(range(3), repeat=2))
            values.append(121*(3*mixed-a*b*c)+a*b*c)
            flag = max(u) > 15 and max(v) > 15 and any(
                u[i]+v[j]+w[(-i-j) % 3] >= 42 for i, j in product((1, 2), repeat=2))
            values.append(121*flag-20)
            score = sum(x*y for x, y in zip(values, weights, strict=True))
            assert score > 0, (a, b, c, u, v, w, score)
            low = score if low is None else min(low, score)
            count += 1
    print(a, b, c, count, low)


if __name__ == "__main__":
    assert anchors(106) | anchors(107) == WEIGHTS.keys()
    for anchor in WEIGHTS:
        check(*anchor)
