"""Compute the five- and seven-cycle reductions in dimensions 13–15."""

import argparse
import io
import subprocess
import tempfile
from contextlib import redirect_stdout
from itertools import combinations, pairwise, product

from reproduce import KNOWN, compile_program, encode


# Word orbits ordered by weight, with covers obtained by single-bit deletions.
def necklace(n):
    def norm(x):
        return min((x >> k) | ((x & ((1 << k) - 1)) << (n - k)) for k in range(n))

    words = sorted(set(map(norm, range(1 << n))), key=lambda x: (x.bit_count(), x))
    return [
        (
            words.index(norm((1 << n) - 1 - x)),
            sorted({words.index(norm(x ^ (1 << j))) for j in range(n) if x >> j & 1}),
        )
        for x in words
    ]


def emit(q):
    print(len(q))
    for d, p in q:
        print(d, len(p), *p)


def orbit(n, x):
    return frozenset(frozenset((v + i) % n for v in x) for i in range(n))


def ranks(n):
    return [
        list(dict.fromkeys(orbit(n, x) for x in combinations(range(n), j)))
        for j in range(n + 1)
    ]


def inc(a, b):
    return any(x <= y for x in a for y in b)


def dual(n, a):
    return orbit(n, set(range(n)) - next(iter(a)))


def put(n):
    ps = [a for level in ranks(n) for a in level]
    print(len(ps))
    for i, a in enumerate(ps):
        print(
            ps.index(dual(n, a)),
            sum(1 << j for j, b in enumerate(ps) if a != b and inc(b, a)),
        )
    r = ranks(7)
    # Three constraints on the weight-two rank and five on the rank-4 side.
    for b in r[2] + [dual(7, x) for x in r[3]]:
        print(sum(1 << j for j, a in enumerate(r[3]) if inc(b, a) or inc(a, b)))


def check_shapes():
    r = ranks(5)
    assert list(map(len, r)) == [1, 1, 2, 2, 1, 1]
    assert all(inc(x, y) for a, b in pairwise(r) for x in a for y in b)
    r = ranks(7)
    assert list(map(len, r)) == [1, 1, 3, 5, 5, 3, 1, 1]
    # Label each A_i by the unique rank-two point it misses.
    A = []
    for y in r[2]:
        (a,) = [x for x in r[3] if not inc(y, x)]
        A.append(a)
    assert len(set(A)) == 3
    C = [x for x in r[3] if x not in A]
    for a in A:
        assert {x for x in r[3] if inc(x, dual(7, a))} == {a, *C}
    for c in C:
        assert {x for x in r[3] if inc(x, dual(7, c))} == set(r[3]) - {c}


def upper(bits):
    # Explicit product order and a rank-reversing involution.
    r = [0, 1, 2, 2, 3, 3, 4, 5]

    def le(x, y):
        return all(
            (i & ~j == 0) if bits and t else (i == j or r[i] < r[j])
            for t, (i, j) in enumerate(zip(x, y))
        )

    P = list(product(range(8), repeat=2))
    print(len(P))
    for x in P:
        print(
            P.index(tuple(7 - i for i in x)),
            sum(1 << i for i, y in enumerate(P) if le(x, y)),
        )


# Independently generate the covers and candidate automorphisms for intervals5.
def norm(x):
    return min((x >> k) | ((x & ((1 << k) - 1)) << (5 - k)) for k in range(5))


def make(bits):
    words = sorted(set(map(norm, range(32))))
    P = list(product(words, range(8) if bits else words))
    print(len(P))
    for x in P:
        lower = set()
        for i, a in enumerate(x):
            for j in range(5):
                if a >> j & 1:
                    b = a ^ (1 << j)
                    if not (bits and i):
                        b = norm(b)
                    lower.add(P.index(x[:i] + (b,) + x[i + 1 :]))
        print(
            P.index((norm(31 ^ x[0]), 7 ^ x[1] if bits else norm(31 ^ x[1]))),
            len(lower),
            *sorted(lower),
        )
    perms = []
    for i in (0, 1):
        for a, b in [(1, 2), (2, 4)] if bits and i else [(3, 5), (7, 11)]:

            def swap(x, i=i, a=a, b=b):
                if bits and i:
                    return x ^ (a + b) if bool(x & a) != bool(x & b) else x
                return a + b - x if x in (a, b) else x

            perms.append([P.index(x[:i] + (swap(x[i]),) + x[i + 1 :]) for x in P])
    if not bits:
        perms.append([P.index(x[::-1]) for x in P])
    print(len(perms))
    for p in perms:
        print(*p)


def capture(fn, *args):
    buf = io.StringIO()
    with redirect_stdout(buf):
        fn(*args)
    return buf.getvalue()


def direct(n):
    # Count antichains of the product with no slicing or symmetry shortcuts.
    p, q = necklace(n), necklace(7)
    rows = []
    for i, (_, a) in enumerate(p):
        for j, (_, b) in enumerate(q):
            rows.append((0, [x * len(q) + j for x in a] + [i * len(q) + x for x in b]))
    return encode(str(n), rows)


FIVE = {
    13: (531708, 26258306096, 16578128790019768076, 10739500325388950923676864536112),
    15: (71716, 825398172, 37570480680918252, 2406720925119596750870875692),
}
SEVEN = {1: 3858, 2: 80720, 3: 1109626, 5: 22806308121, 7: 147335666330862797213794}


def run(wd, threads, full):
    def launch(name, data, *args):
        binary = compile_program(name, wd, ["-pthread"])
        out = subprocess.check_output([binary, *map(str, args)], input=data, text=True)
        print(name, out.strip(), flush=True)
        return out.splitlines()

    check_shapes()
    controls = [1, 2, 3, 5]
    rows = launch("count", "".join(map(direct, controls)), 20)
    assert [int(x.split()[2]) for x in rows] == [SEVEN[n] for n in controls]
    assert SEVEN[1] % 7 == KNOWN[8] % 7
    ns = controls + ([7] if full else [])
    exact = launch("seven", "".join(capture(emit, necklace(n)) for n in ns), threads)
    dense = launch("dense7", "".join(capture(put, n) for n in ns))
    assert len(exact) == len(dense) == 2 * len(ns)
    for i, n in enumerate(ns):
        assert int(exact[2 * i + 1].split()[1]) == SEVEN[n]
        assert int(dense[2 * i + 1].split()[2]) == SEVEN[n] % 7
    for n in [15, 13] if full else [15]:
        a, b = launch("pairs5", capture(upper, n == 13), threads)
        (c,) = launch("intervals5", capture(make, n == 13))
        v = a.split()[1:4:2] + b.split()[1:4:2]
        assert tuple(map(int, v)) == FIVE[n]
        assert c.split()[1::2] == v
    assert FIVE[13][1] % 5 == KNOWN[9] % 5
    assert FIVE[15][2] % 5 == 12 % 5
    for n, r, m, t, p, result in [
        (13, 34, 36, FIVE[13][-1], 5, 142),
        (14, 2, 12, SEVEN[7], 7, 74),
        (15, 1, 6, FIVE[15][-1], 5, 7),
    ]:
        assert [x for x in range(r, m * p, m) if x % p == t % p] == [result]
        print(
            f"D({n}) = {result} mod {m * p}",
            "(stored input)" if not full and n != 15 else "(recomputed)",
        )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--threads", type=int, default=4)
    parser.add_argument(
        "--full", action="store_true", help="Include D(14) and D(13), allow 12 GiB free"
    )
    args = parser.parse_args()
    if not 1 <= args.threads <= 32:
        parser.error("threads must be between 1 and 32")
    with tempfile.TemporaryDirectory() as wd:
        run(wd, args.threads, args.full)
