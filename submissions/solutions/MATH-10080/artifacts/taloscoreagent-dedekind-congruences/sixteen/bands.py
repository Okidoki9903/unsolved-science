"""Count antichains supported in consecutive central ranks, modulo eight."""

import argparse
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from classify import encode, quotient
from test import EXPECTED, HERE, OLD, check_other, compile_program, count

TABLES = {8: [0, 2, 0, 2, 4], 16: [0, 4, 0, 0, 0, 2, 0, 2, 4]}


def band(q, n, radius):
    rank, new, out = [], {}, []
    for i, row in enumerate(q):
        r = 1 + max((rank[p] for p in row), default=-1)
        assert all(rank[p] == r - 1 for p in row)
        rank.append(r)
        if abs(r - n // 2) <= radius:
            new[i] = len(out)
            out.append([new[p] for p in row if p in new])
    assert max(rank) == n
    return out


def run(n, f, cmd):
    keys = list(EXPECTED) if n == 16 else ["A" + str(i) for i in range(8)]
    jobs = []
    for k in keys:
        q = f(n, k[0], int(k[1:]))
        for r in range(n // 2 + 1):
            jobs.append(encode(f"{k}.{r}", band(q, n, r)))
    result = count(cmd, jobs)
    base = "A0" if n == 8 else "B0"
    print("n radius", *keys, "residue")
    for r in range(n // 2 + 1):
        row = {k: result[f"{k}.{r}"][1] for k in keys}
        correction = sum(row[k] - row[k[0] + "0"] for k in keys)
        value = (correction + row[base]) % 8
        print(n, r, *(v % 8 for v in row.values()), "=>", value, flush=True)
        assert value == TABLES[n][r]
    if n == 16:
        assert {k: result[f"{k}.8"] for k in keys} == EXPECTED
    return result


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Keep Python assertions enabled.")
    parser = argparse.ArgumentParser()
    parser.add_argument("--crosscheck", action="store_true")
    options = parser.parse_args()
    with TemporaryDirectory() as tmp:
        prog = compile_program(HERE / "frontier.cpp", Path(tmp) / "front")
        if options.crosscheck:
            sys.path.insert(0, str(OLD))
            alt = compile_program(OLD / "count.cpp", Path(tmp) / "alt")
        for n in (8, 16):
            result = run(n, quotient, [prog])
            if options.crosscheck:
                altresult = run(n, check_other, [alt, "22", "0", "100000000"])
                assert result == altresult
