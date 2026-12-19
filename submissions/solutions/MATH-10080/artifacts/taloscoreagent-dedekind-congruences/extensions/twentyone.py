"""Parity of D(21) by two counts of self-dual ideals."""

import argparse
import subprocess
from itertools import combinations_with_replacement as pairs
from tempfile import TemporaryDirectory

from reproduce import compile_program


def below(x, y):
    def le(a, b):
        return a[0] <= b[0] and a[1] <= b[1]

    return le(x[0], y[0]) and le(x[1], y[1]) or le(x[0], y[1]) and le(x[1], y[0])


def data(s):
    p = list(pairs(pairs(range(s), 2), 2))
    p.sort(key=lambda x: sum(map(sum, x)))
    rows = [str(len(p))]
    for i, x in enumerate(p):
        d = tuple(sorted((s - 1 - v, s - 1 - u) for u, v in x))
        pred = [j for j, y in enumerate(p) if x != y and below(y, x)]
        assert all(j < i for j in pred)
        rows.append(" ".join(map(str, [p.index(d), len(pred), *pred])))
    return "\n".join(rows) + "\n"


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--exact", action="store_true")
    parser.add_argument("--threads", type=int, default=4, choices=range(1, 33))
    args = parser.parse_args()
    with TemporaryDirectory() as wd:
        packed = compile_program("packed", wd, ["-pthread"])
        exact = compile_program("exact21", wd, ["-pthread"])
        for s in range(1, 6):
            out = subprocess.check_output(
                [packed, str(args.threads)], input=data(s), text=True
            )
            print(out.strip(), flush=True)
            w = out.split()
            assert int(w[6]) == [1, 2, 8, 474, 122622][s - 1]
            if s >= 4:
                assert int(w[4]) % 2 == 1
            if s < 5 or args.exact:
                raw = subprocess.check_output(
                    [exact, str(s), str(args.threads)], text=True
                )
                print(raw.strip(), flush=True)
                t = raw.split()
                assert t[0] == t[2] == w[2] and t[4] == w[6]
                assert int(t[6]) % 2 == int(w[9])
                assert (
                    int(t[6])
                    == [3, 200, 1489250, 21449789655106, 3109178326299156074629990][
                        s - 1
                    ]
                )
    print("D(21) is even.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    main()
