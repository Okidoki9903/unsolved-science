"""Two-stage mod 4 reduction for Dedekind numbers using the twin middle elements."""

import subprocess
import tempfile
from itertools import product

from duality import conflicts, cover, times_two
from reproduce import compile_program, encode

# The 4-bit quotient has ranks 0,1,2,2,3,4. Complement fixes both twins.
R = (0, 1, 2, 2, 3, 4)
P = ((), (0,), (1,), (1,), (2, 3), (4,))
D = (5, 4, 2, 3, 1, 0)


def blocks(k, a):
    def moves(x):
        for i, b in enumerate(x):
            yield x[:i] + (5 - b if b in (2, 3) else b,) + x[i + 1 :], a & 1
        step = 1
        while step < k:
            for i in range(0, k, step * 2):
                yield (
                    x[:i]
                    + x[i + step : i + 2 * step]
                    + x[i : i + step]
                    + x[i + 2 * step :],
                    int(bool(a & (step * 2))),
                )
            step *= 2

    labels = {}
    reps = []
    for x in sorted(product(range(6), repeat=k), key=lambda x: sum(R[t] for t in x)):
        if (x, 0) in labels:
            continue
        i = len(reps)
        reps.append(x)
        labels[x, 0] = i
        todo = [(x, 0)]
        for v, z in todo:
            for y, b in moves(v):
                key = y, z ^ b
                if key not in labels:
                    labels[key] = i
                    todo.append(key)
                assert labels[key] == i
    q = []
    d = []
    t = []
    for x in reps:
        preds = {
            labels[x[:j] + (b,) + x[j + 1 :], 0] for j, v in enumerate(x) for b in P[v]
        }
        q.append((sum(R[v] for v in x), sorted(preds)))
        dual = tuple(D[v] for v in x)
        d.append(labels[dual, 0])
        if a:
            t.append(labels[dual, 1])
    return q, d, t


def normal(leaves, a, block):
    # A second construction. A negative sign denotes both possible parities.
    nodes = []
    for v in leaves:
        if block:
            turn = 5 - v if v in (2, 3) else v
            parity = 0 if not a & 1 else -1 if v == turn else int(v > turn)
            nodes.append((min(v, turn), parity))
        else:
            nodes.append((v, 0))
    if block:
        a >>= 1
    while len(nodes) > 1:
        nxt = []
        for (l, i), (r, j) in zip(nodes[::2], nodes[1::2]):
            both = i < 0 or j < 0 or (l == r and a & 1)
            sign = -1 if both else i ^ j ^ (int(l > r) & a)
            nxt.append(((min(l, r), max(l, r)), sign))
        nodes = nxt
        a >>= 1
    return nodes[0]


def audit(k, a, block, q, d, t):
    # Derive the orbit edges from every labeled cover, independently of
    # the breadth-first construction, and test both reversals.
    if block:
        words = sorted(product(range(6), repeat=k), key=lambda x: sum(R[v] for v in x))

        def key(x):
            return normal(x, a, True)

        def dual(x):
            return tuple(D[v] for v in x)

        def lower(x):
            for i, v in enumerate(x):
                for u in P[v]:
                    yield x[:i] + (u,) + x[i + 1 :]
    else:
        words = range(1 << (4 * k))

        def key(x):
            return normal([(x >> j) & 1 for j in range(4 * k)], a, False)

        def dual(x):
            return (len(words) - 1) ^ x

        def lower(x):
            m = x
            while m:
                yield x ^ (m & -m)
                m &= m - 1

    types = {}
    labels = {}
    reps = []
    for x in words:
        tag = key(x)
        if tag not in types:
            types[tag] = len(types)
            reps.append(x)
        labels[x] = types[tag]
    assert len(types) == len(q)
    preds = [set() for _ in q]
    for x in words:
        i = labels[x]
        preds[i].update(labels[y] for y in lower(x))
        assert labels[dual(x)] == d[i]
    for i, x in enumerate(reps):
        assert sorted(preds[i]) == q[i][1]
        if a:
            shape, p = key(dual(x))
            assert types[shape, -1 if p < 0 else p ^ 1] == t[i]


def run(cmd, items):
    result = subprocess.run(
        cmd, input="".join(items), text=True, capture_output=True, check=True
    )
    out = {}
    for row in result.stdout.splitlines():
        name, _size, value, *_ = row.split()
        out[name] = int(value)
    assert len(out) == len(items)
    return out


def calc(k, bins):
    graphs = []
    for stage, fn, dim, chars in [
        ("A", cover, 4 * k, [a for a in range(k * 4) if a % 4]),
        ("B", blocks, k, range(1, 2 * k)),
    ]:
        for a in [0, *chars]:
            q, d, t = fn(dim, a)
            audit(k, a, stage == "B", q, d, t)
            for j, h in enumerate([d, t] if a else [d]):
                assert all(h[h[i]] == i for i in range(len(q)))
                if k >= 2:
                    assert any(i == v for i, v in enumerate(h))
                graphs.append(encode(f"{stage}-{a}-{j}", conflicts(q, h)))
    count = bins["count"]
    s = run([count, "22", "0", "500000000", "graph"], graphs)
    delta = []
    for stage in ["A", "B"]:
        sd = s[stage + "-0-0"]
        delta.append(sum(v - sd for name, v in s.items() if name.startswith(stage)))
    q, d, _ = blocks(k, 0)
    src = (
        str(len(q))
        + "\n"
        + "".join(" ".join(map(str, [v, len(p), *p])) + "\n" for (_, p), v in zip(q, d))
    )
    out = subprocess.check_output([bins["chains"]], input=src, text=True)
    ideals, pairs, centers, correction, triples, twin = map(int, out.split())
    pair, dd = times_two(q, d)
    assert run([count], [encode("pair", pair)])["pair"] == pairs
    assert centers == s["B-0-0"]
    assert run([bins["transfer"]], [encode("triple", q)])["triple"] == triples
    assert (
        run(
            [count, "23", "0", "500000000", "graph"],
            [encode("last", conflicts(pair, dd))],
        )["last"]
        == correction
    )
    assert (ideals, pairs, centers, *delta) == {
        1: (6, 21, 3, 10, 2),
        2: (32, 462, 10, 122, 126),
        4: (3742576, 1982242635801, 249995, 879496029896, 79412383772),
    }[k]
    print(
        f"D({4 * k + 1}) ≡ {pairs} + {delta[0]} + {delta[1]} ≡ {(pairs + sum(delta)) % 4} (mod 4)",
        flush=True,
    )
    if k >= 2:
        assert (triples, correction) == {
            2: (4224, 200),
            4: (261262857478539788, 304486415264),
        }[k]
        print(
            f"D({4 * k + 2}) ≡ {triples} + {correction} ≡ {(triples + correction) % 4} (mod 4)",
            flush=True,
        )

        # A final four-bit block becomes one more independent triangle.
        # Its twin exchange gives exactly one fixed-point-free twist.
        for a in range(4):
            _, plain, twisted = cover(4, a)
            for h in [plain, twisted] if a else [plain]:
                assert any(i == v for i, v in enumerate(h))
        _, plain, twisted = blocks(1, 1)
        assert any(i == v for i, v in enumerate(plain))
        assert all(i != v for i, v in enumerate(twisted))
        base = run([bins["transfer"], "5"], [encode("five", q)])["five"]
        other = subprocess.check_output([bins["five"]], input=src, text=True)
        assert (base, twin) == tuple(map(int, other.split()))
        assert (base, twin) == {
            2: (151008, 800),
            4: (190489960256639858201157380, 3048989228121862),
        }[k]
        print(
            f"D({4 * k + 4}) ≡ {base} + {twin} ≡ {(base + twin) % 4} (mod 4)",
            flush=True,
        )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    with tempfile.TemporaryDirectory() as wd:
        bins = {s: compile_program(s, wd) for s in ["count", "five", "chains"]}
        bins["transfer"] = compile_program("transfer", wd, ["-DWIDE_CHAINS"])
        for k in [1, 2, 4]:
            calc(k, bins)
