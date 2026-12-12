"""Check the 280-point obstruction. Python 3.12 and NumPy, integer operations only."""
from collections import defaultdict
from itertools import product
from pathlib import Path

import numpy as np

if not __debug__:
    raise SystemExit("Run without -O so that assertions are checked.")


def moments(x, y, z):
    m = x + y + z
    return 3 * (x*x + y*y + z*z) - m*m, (3*x-m) * (3*y-m) * (3*z-m)


def H(x, y, z):
    return x <= 22 or (y <= 36 and z <= 40)


def allowed(x, y, z, mode="-"):
    x, y, z = sorted((x, y, z))
    n = x + y + z
    if n > 112 or (n >= 110 and not H(x, y, z)):
        return False
    if mode == "H":
        return H(x, y, z)
    if mode == "N":
        return y + z <= 87 and (y, z) != (42, 45)
    if mode == "S":
        return y + z <= 85 or (y, z) == (41, 45)
    return mode == "-"


def rows(n, mode="-"):
    for x, y in product(range(46), repeat=2):
        z = n-x-y
        if 0 <= z <= 45 and allowed(x, y, z, mode):
            yield x, y, z


legal = np.array([allowed(*r) for r in product(range(46), repeat=3)]).reshape(46, 46, 46)


def check(a, b, c, modes, coeff):
    q, h = moments(a, b, c)
    B = np.array([v for v in rows(b, modes[1]) if v[0] == min(v)], dtype=np.int64)
    D = np.array(list(rows(c)), dtype=np.int64)
    count, minimum = 0, None
    for u in rows(a, modes[0]):
        if u[0] > u[1] or u[1] > u[2]:
            continue
        # Pair every second row with every third row. Check the nine non-row lines.
        ok = np.ones((len(B), len(D)), dtype=bool)
        for i, j in product(range(3), repeat=2):
            ok &= legal[u[i], B[:, j, None], D[None, :, (-i-j) % 3]]
        j, k = np.nonzero(ok)
        if not len(j):
            continue
        v, w = B[j].T, D[k].T
        keep = np.ones(len(j), dtype=bool)
        for d in range(3):
            sizes = [u[i] + v[(i+d) % 3] + w[(i-d) % 3] for i in range(3)]
            q1, h1 = moments(*sizes)
            keep &= h1 * q >= h * q1
        if not keep.any():
            continue
        v, w = v[:, keep], w[:, keep]
        value = 0
        for i, (r, n) in enumerate(((u, a), (v, b), (w, c))):
            qr, hr = moments(*r)
            value += coeff[2*i] * (364*qr - n*(729-n))
            value += coeff[2*i+1] * (364*hr - n*(729-n*n))
        mixed = sum(u[i]*v[j]*w[(-i-j) % 3] for i, j in product(range(3), repeat=2))
        value += coeff[6] * (364*(3*mixed - a*b*c) + a*b*c)
        assert int(value.min()) > 0, (a, b, c, modes, u, int(value.min()))
        count += len(value)
        minimum = int(value.min()) if minimum is None else min(minimum, int(value.min()))
    return count, minimum


def verify():
    weights = defaultdict(dict)
    for line in Path(__file__).with_name("weights.txt").read_text().splitlines():
        a, b, c, modes, *z = line.split()
        t = int(a), int(b), int(c)
        assert len(z) == 7 and modes not in weights[t]
        weights[t][modes] = list(map(int, z))
        assert max(map(abs, weights[t][modes])) <= 100000
    cases = set()
    for a, b in product(range(113), repeat=2):
        c = 280-a-b
        if a >= b >= c >= 0:
            q, h = moments(a, b, c)
            if q > 0 and -h*(2187-280) >= q*(280**2-2187):
                cases.add((a, b, c))
    assert set(weights) == cases
    count = total = 0
    for t in sorted(cases):
        a, b, c = t
        # Only the four branch patterns justified in the accompanying proof.
        expected = {"--"}
        if a in (107, 108, 109):
            expected = {"H-", "N-"}
            if b >= 107 and a+b >= 216:
                expected = {"H-", "NH", "SS" if b >= 108 else "SN"}
        assert set(weights[t]) == expected, (t, expected)
        for modes, z in weights[t].items():
            n, low = check(a, b, c, modes, z)
            print(*t, modes, n, low)
            count += 1
            total += n
    print(len(cases), "anchors,", count, "branches,", total, "grids")
    assert (len(cases), count, total) == (29, 41, 29723579)


if __name__ == "__main__":
    verify()
