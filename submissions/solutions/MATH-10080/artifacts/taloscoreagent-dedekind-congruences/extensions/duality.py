"""Use two duality operations per index-two subgroup to lift a count modulo 4."""

import subprocess
from collections import defaultdict
from tempfile import TemporaryDirectory

from groups import Group, factor, generators, triangle
from reproduce import compile_program, encode


def actions(g):
    for i, h in enumerate([g.whole] + list(g.maximal(g.whole))):
        reps, seen = g.orbits(h)
        q = g.poset(h)
        for u in [0] + ([min(g.whole - h)] if i else []):
            perm = g.wordmap(u)
            D = [seen[perm[x] ^ ((1 << g.n) - 1)] for x in reps]
            assert all(D[D[j]] == j for j in range(len(D)))
            yield i, int(bool(u)), q, D, h


def conflicts(q, D):
    down = []
    for i, (_, pred) in enumerate(q):
        m = 1 << i
        for j in pred:
            assert j < i
            m |= down[j]
        down.append(m)
    pts = [i for i, d in enumerate(D) if not ((down[i] >> d) & 1)]
    out = []
    for i, x in enumerate(pts):
        row = []
        for j in range(i):
            y = pts[j]
            assert ((down[y] >> D[x]) & 1) == ((down[x] >> D[y]) & 1)
            if (down[x] >> y) & 1 or (down[y] >> D[x]) & 1:
                row.append(j)
        out.append((0, row))
    return out


def times_two(q, D):
    # Interleave the two copies so that adjacent points are visited together.
    out = []
    dual = []
    for i, (r, pred) in enumerate(q):
        for s in (0, 1):
            out.append((r + s, [2 * x + s for x in pred] + ([2 * i] if s else [])))
            dual.append(2 * D[i] + 1 - s)
    return out, dual


def details(n, chunks):
    g = Group(n, 2)
    if n == 9:
        chunks["count"].append(encode("base9", g.poset(g.whole)))
    elif n == 13:
        chunks["triangle"].append(encode("base13", triangle(g, g.whole)))
    else:
        chunks["transfer"].append(encode("base" + str(n), factor(g, g.whole, 3)))
    if n % 2:
        # The last bit is fixed by every permutation.
        for i, t, q, D, h in actions(Group(n - 1, 2)):
            chunks["graph"].append(encode(f"{n}-{i}-{t}", conflicts(q, D)))
    else:
        # Each fixed point of the order reversal precludes a self-dual ideal.
        remaining = []
        for i, t, q, D, h in actions(g):
            if any(j == d for j, d in enumerate(D)):
                continue
            assert i and not t and all(g.el[x][-2:] == (n - 2, n - 1) for x in h)
            remaining.append((i, t))
        assert len(remaining) == 1
        k = Group(n - 2, 2)
        assert len(g.whole) == 2 * len(k.whole)
        _, _, q, D, _ = next(actions(k))
        qq, dd = times_two(q, D)
        chunks["big"].append(encode(f"{n}-1-0", conflicts(qq, dd)))


def cover(n, a):
    size = 1 << n
    label = [-1] * (2 * size)
    reps = []
    moves = [(lo, step, (a >> c & 1) * size) for lo, step, c in generators(n, 2)]
    for start in range(size):
        if label[start] != -1:
            continue
        todo = [start]
        k = len(reps)
        reps.append(start)
        label[start] = k
        for z in todo:
            for lo, step, b in moves:
                mask = (1 << step) - 1
                flip = ((z >> lo) ^ (z >> (lo + step))) & mask
                y = z ^ (flip << lo) ^ (flip << (lo + step)) ^ b
                if label[y] < 0:
                    label[y] = k
                    todo.append(y)
                else:
                    assert label[y] == k
    q = []
    for i, x in enumerate(reps):
        y = x
        prev = set()
        while y:
            b = y & -y
            y -= b
            prev.add(label[x ^ b])
        q.append((x.bit_count(), sorted(prev)))
    D = [label[x ^ (size - 1)] for x in reps]
    T = [label[x ^ (2 * size - 1)] for x in reps] if a else []
    return q, D, T


def sixteen(chunks):
    # A character is constant on generators at one level of the binary tree.
    # Track its value as one additional bit during orbit traversal.
    for a in range(16):
        q, d, t = cover(16, a)
        assert any(i == x for i, x in enumerate(d))
        if a:
            assert any(i == x for i, x in enumerate(t))
        else:
            chunks["count"].append(encode("base16", q))


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    chunks = defaultdict(list)
    ns = [9, 10, 11, 13, 14]
    for n in ns:
        details(n, chunks)
    sixteen(chunks)
    rows = {}
    with TemporaryDirectory() as wd:
        bins = {s: compile_program(s, wd) for s in ["count", "triangle", "transfer"]}
        for method, items in chunks.items():
            cmd = (
                [
                    bins["count"],
                    "25" if method == "big" else "22",
                    "0",
                    "2000000000",
                    "graph",
                ]
                if method in ["graph", "big"]
                else [bins[method]]
            )
            result = subprocess.run(
                cmd, input="".join(items), text=True, stdout=subprocess.PIPE, check=True
            )
            for line in result.stdout.splitlines():
                key, _, value, *_ = line.split()
                assert key not in rows
                rows[key] = int(value)
    for n, r in zip(ns + [16], [2, 0, 1, 2, 2, 0]):
        base = rows[f"base{n}"]
        sd = rows.get(f"{n}-0-0", 0)
        delta = sum(v - sd for k, v in rows.items() if k.startswith(f"{n}-"))
        assert delta % 2 == 0 and (base + delta) % 4 == r
        print(f"D({n}) ≡ {base} + {delta} ≡ {r} (mod 4)")


if __name__ == "__main__":
    main()
