"""Verify D(16) mod 8, optionally using two independent counting paths."""

import argparse
import os
import shlex
import subprocess
import sys
from itertools import combinations_with_replacement, product
from pathlib import Path
from tempfile import TemporaryDirectory

from classify import encode, quotient

HERE = Path(__file__).resolve().parent
OLD = HERE.parent / "extensions"
D8 = 56130437228687557907788
EXPECTED = {
    "A0": (231, 2936938014488),
    "A1": (232, 5272533680512),
    "A2": (252, 72204917901576),
    "A6": (237, 8582127043544),
    "A10": (246, 22080542533380),
    "A14": (234, 5062891776664),
    "B0": (120, 3742576),
    "B1": (121, 5835280),
    "B2": (175, 3224714152),
    "B4": (225, 1026342350320),
    "B6": (165, 707553416),
}


def check_other(n, stage, character):
    # The older construction explicitly visits the generators on pairs
    # (word, parity), independently of the sorting in classify.py.
    from duality import cover
    from lift import blocks

    q = (cover(n, character) if stage == "A" else blocks(n // 4, character))[0]
    if (n, stage, character) == (16, "B", 4):
        # The top swap is forbidden here, so sort into the two factors to
        # reduce the antichain counter's intermediate memory requirements.
        # Reconstruct the known product explicitly from its two factors.
        r = blocks(2, 0)[0]
        assert len(r) ** 2 == len(q)
        halves = sorted(combinations_with_replacement(range(5), 2), key=sum)
        assert [sum(t) for t in halves] == [rank for rank, _ in r]
        words = sorted(product(halves, repeat=2), key=lambda t: (sum(t[0]) + sum(t[1]), t))
        ids = [halves.index(x) * len(r) + halves.index(y) for x, y in words]
        result = [
            [p * len(r) + j for p in a] + [i * len(r) + p for p in b]
            for i, (_, a) in enumerate(r)
            for j, (_, b) in enumerate(r)
        ]
        for i, (rank, pred) in enumerate(q):
            assert rank == sum(words[i][0]) + sum(words[i][1])
            assert {ids[p] for p in pred} == set(result[ids[i]])
        return result
    return [pred for _, pred in q]


def check_omitted():
    # Each kernel partition refines the full partition. Equal point counts
    # therefore certify that the partitions are the same.
    from duality import cover
    from lift import blocks

    for a in range(3, 16, 2):
        assert len(cover(16, a)[0]) == EXPECTED["A0"][0]
    for a in (3, 5, 7):
        assert len(blocks(4, a)[0]) == EXPECTED["B0"][0]


def count(cmd, jobs):
    proc = subprocess.run(cmd, input="".join(jobs), text=True, capture_output=True, check=True)
    result = {}
    for row in proc.stdout.splitlines():
        k, size, value, *_ = row.split()
        assert k not in result
        result[k] = int(size), int(value)
    assert len(result) == len(jobs)
    return result


def compile_program(src, out):
    subprocess.run(
        [*shlex.split(os.environ.get("CXX", "c++")), "-std=c++17", "-O3", src, "-o", out],
        check=True,
    )
    return out


def run(n, bin1, bin2):
    # For n=8 run stage A only, keeping every index-two subgroup. Stage B
    # would have a tree of height 2 and could not discard four-point orbits.
    if n == 8:
        cases = [("A", i) for i in range(8)]
    else:
        cases = [(k[0], int(k[1:])) for k in EXPECTED]

    def inputs(f):
        return [encode(f"{s}{a}", f(n, s, a)) for s, a in cases]

    values = count([bin1], inputs(quotient))
    if bin2:
        alt = count([bin2, "22", "0", "100000000"], inputs(check_other))
        assert values == alt, (values, alt)
    for k, (points, v) in values.items():
        print(f"{n:2d} {k:>3s} {points:3d} {v:16,d} {v % 8}")
    if n == 16:
        assert EXPECTED == values
    delta = {
        s: sum(v - values[s + "0"][1] for k, (_, v) in values.items() if k[0] == s)
        for s in ("A", "B")
    }
    base = values["A0" if n == 8 else "B0"][1]
    residue = (base + sum(delta.values())) % 8
    print(f"D({n}) ≡ {base:,} + {delta['A']:,} + {delta['B']:,} ≡ {residue} mod 8", flush=True)
    assert residue == (D8 % 8 if n == 8 else 4)


def main():
    if not __debug__:
        raise SystemExit("Keep Python assertions enabled.")
    parser = argparse.ArgumentParser()
    parser.add_argument("--crosscheck", action="store_true", help="also use ../extensions")
    args = parser.parse_args()
    with TemporaryDirectory() as d:
        tmp = Path(d)
        primary = compile_program(HERE / "frontier.cpp", tmp / "frontier")
        second = None
        if args.crosscheck:
            sys.path.insert(0, str(OLD))
            check_omitted()
            second = compile_program(OLD / "count.cpp", tmp / "antichains")
        for n in [8, 16]:
            run(n, primary, second)


if __name__ == "__main__":
    main()
