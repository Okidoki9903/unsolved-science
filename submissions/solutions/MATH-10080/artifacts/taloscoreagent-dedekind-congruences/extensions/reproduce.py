"""Verify the stabilizer sums, optionally recomputing the integer counts."""

import argparse
import os
import shlex
import subprocess
import tempfile
from collections import defaultdict
from math import lcm
from pathlib import Path

from groups import factor, jobs, reorder, square, triangle

HERE = Path(__file__).resolve().parent
TARGETS = [
    (8, 2, 4),
    (9, 2, 4),
    (9, 3, 2),
    (10, 2, 4),
    (10, 3, 2),
    (10, 5, 1),
    (11, 2, 2),
    (11, 3, 1),
    (11, 11, 0),
    (12, 2, 2),
    (12, 3, 1),
]
KNOWN = {8: 56130437228687557907788, 9: 286386577668298411128469151667598498812366}
PUBLISHED = {10: (106, 210), 11: (117, 210), 12: (12, 30)}


def product3(n):
    out = []
    for i in range(3**n):
        coords = [(i // 3**j) % 3 for j in range(n)]
        out.append((sum(coords), [i - 3**j for j, v in enumerate(coords) if v]))
    return out


def split_center(g, h):
    # The quotient has all five pair weights, with the all-ones point doubled.
    reps, seen = g.orbits(h)
    q = g.poset(h)

    def weights(x):
        return sum(((x >> (2 * j)) & 3).bit_count() * 3**j for j in range(5))

    w = [weights(x) for x in reps]
    assert all(weights(x) == w[seen[x]] for x in range(1024))
    assert sorted(w) == sorted(list(range(243)) + [121])
    ref = product3(5)
    for i, (r, pred) in enumerate(q):
        assert r == ref[w[i]][0]
        assert set(pred) == {j for j, a in enumerate(w) if a in ref[w[i]][1]}
    return product3(4)


def plan(key, g, h):
    p = g.p
    size = len(g.orbits(h)[0])
    if key == "10.2.4.194":
        return "split", split_center(g, h)
    if p == 2 and size >= 167 or p == 3 and size == 256:
        chain = factor(g, h, p + 1)
        if chain:
            return "chain" + str(p + 1), chain
    if p == 2 and size >= 168:
        t = triangle(g, h)
        if t:
            return "triangle", t
        if key in {"10.2.4.23", "10.2.4.34", "9.2.4.4"}:
            s = square(g, h)
            assert s is not None
            return "square", s
    order = "size"
    if key in {"10.2.4.15", "10.2.4.27", "10.2.4.30", "10.2.4.37"}:
        order = "lex"
    if key == "10.2.4.35":
        order = (0, 1, 2, 3, 6, 8, 7, 9, 4, 5)
    if key == "10.2.4.16" or p in (3, 11):
        order = "rev"
    if p == 5 and size == 208:
        order = "rev"
    return "delete", reorder(g, h, order)


def encode(key, q):
    rows = [f"{key} {len(q)}"]
    for i, (_, pred) in enumerate(q):
        assert all(0 <= j < i for j in pred)
        rows.append(" ".join(map(str, [len(pred), *pred])))
    return "\n".join(rows) + "\n"


def compile_program(name, wd, flags=()):
    out = Path(wd, name)
    subprocess.run(
        [
            *shlex.split(os.environ.get("CXX", "c++")),
            "-std=c++17",
            "-O3",
            *flags,
            str(HERE / (name + ".cpp")),
            "-o",
            str(out),
        ],
        check=True,
    )
    return out


def recompute(group_jobs, wd):
    results = {}
    bins = {s: compile_program(s, wd) for s in ["count", "transfer", "triangle"]}
    chunks = defaultdict(list)
    for key, m, over, g, h in group_jobs:
        method, q = plan(key, g, h)
        if method == "split":
            chunks["chain3"].append(encode("split", q))
            chunks["chain3"].append(encode("base", q))
        else:
            if method == "delete" and len(q) > 170:
                method = "large"
            chunks[method].append(encode(key, q))
    commands = {
        "delete": [bins["count"], "21", "0", "500000000"],
        "large": [bins["count"], "25", "0", "4000000000"],
        "chain3": [bins["transfer"], "3"],
        "chain4": [bins["transfer"], "4"],
        "triangle": [bins["triangle"]],
        "square": [bins["triangle"], "square"],
    }
    for method, items in chunks.items():
        print(f"Recomputing {len(items)} counts with {method}", flush=True)
        proc = subprocess.run(
            commands[method],
            input="".join(items),
            text=True,
            stdout=subprocess.PIPE,
            check=True,
        )
        for line in proc.stdout.splitlines():
            key, size, val, *_ = line.split()
            if not val.isdigit():
                raise ValueError(line)
            assert key not in results
            results[key] = int(val)
            print(key, val, flush=True)
    if "split" in results:
        results["10.2.4.194"] = results.pop("base") + 2 * results.pop("split")
    assert set(results) == {row[0] for row in group_jobs}
    return results


def verify(rows, values):
    exact = {}
    mods = defaultdict(list)
    totals = defaultdict(int)
    for key, m, over, g, h in rows:
        n, p, d, i = map(int, key.split("."))
        assert len(h) * p**d == len(g.el)
        v = values[key] - sum(t * exact[k] for k, t in over.items())
        assert v >= 0 and (m * v) % p**d == 0, (key, v)
        exact[key] = v
        totals[n, p] += m * v
    for n, p, d in TARGETS:
        if (n, p) not in totals:
            continue
        mod = p ** (d + 1)
        v = totals[n, p] % mod
        if n in KNOWN:
            assert v == KNOWN[n] % mod
        mods[n].append((v, mod))
        print(f"D({n}) ≡ {v} (mod {mod})")
    for n, pair in PUBLISHED.items():
        if n not in mods:
            continue
        x, m = pair
        for y, t in mods[n]:
            x = next(j for j in range(x, x + t * m, m) if j % t == y)
            m = lcm(m, t)
            x %= m
        print(f"Combined D({n}) ≡ {x} (mod {m})")


def main():
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled")
    parser = argparse.ArgumentParser()
    parser.add_argument("--recount", action="store_true")
    parser.add_argument("--n", type=int, choices=range(8, 13))
    parser.add_argument("--prime", type=int, choices=[2, 3, 5, 11])
    args = parser.parse_args()
    rows = []
    for n, p, d in TARGETS:
        if args.n and args.n != n or args.prime and args.prime != p:
            continue
        rows.extend(jobs(n, p, d))
    if not rows:
        parser.error("no matching calculations")
    if args.recount:
        with tempfile.TemporaryDirectory() as wd:
            values = recompute(rows, wd)
    else:
        values = {}
    file = HERE / "counts.txt"
    expected = dict(
        (k, int(v)) for k, v in (row.split() for row in file.read_text().splitlines())
    )
    if not args.n and not args.prime:
        assert set(expected) == {r[0] for r in rows}
    assert len(expected) == len(file.read_text().splitlines())
    if args.recount:
        assert all(expected[k] == v for k, v in values.items())
    else:
        values = expected
    verify(rows, values)


if __name__ == "__main__":
    main()
