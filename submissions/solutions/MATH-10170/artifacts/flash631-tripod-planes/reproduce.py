"""Replay the two submitted witnesses from the bundled parent coordinates."""

import argparse
from hashlib import sha256
from pathlib import Path
from random import Random

from plane_search import search, self_test, witness_bytes
from verify import parse_witness, verify

HERE = Path(__file__).resolve().parent
PARENTS = {
    32: (186, "39fe42236b22a9cbb4a52f07905313bd532363b412553127601de73c6b0bb233"),
    34: (202, "ff9b9f2a971efb686399f17e5c07ffac45c8f180a3882eddb429279686ee1840"),
}
STARTS = {
    31: (177, "7c3bda6aab7cf712a95fb0b590b472ef0694171127a4f3541305478a8a50e8c6"),
    34: (203, "e65ef48fa03c1d9938fa7c89cc93f9db21e7aa269be6a7805ca048a56294afee"),
}
FINALS = {
    31: (184, 8, "a2214350aa6d213b628f2303332906e30c185f183959dc8c0f7b5027eebbf3e5"),
    34: (208, 2, "fdee09cda436b896190a2fbe4e4d3934ef8ba19703fbb399ea7e770710132e27"),
}


def checked_points(data, n, count, digest):
    if sha256(data).hexdigest() != digest:
        raise ValueError(f"Digest mismatch for order {n}, count {count}")
    rows = parse_witness(data)
    if not verify(n, rows, count)["verified"]:
        raise ValueError(f"Invalid packing for order {n}, count {count}")
    return {tuple(row) for row in rows}


def parent(n):
    count, digest = PARENTS[n]
    return checked_points((HERE / f"parent_n{n}_f{count}.txt").read_bytes(), n, count, digest)


def replace(points, removed, added=()):
    for point in removed:
        points.remove(point)
    for point in added:
        if point in points:
            raise ValueError(f"Already occupied: {point}")
        points.add(point)
    return points


def merge(points, axis, lower):
    compressed = {
        tuple(value - (i == axis and value > lower) for i, value in enumerate(point))
        for point in points
    }
    if len(compressed) != len(points):
        raise ValueError("Compression produced duplicate centers")
    return compressed


def start31():
    points = parent(32)
    replace(points, [(10, 18, 4), (9, 23, 5), (10, 31, 6)])
    points = merge(points, 0, 9)
    replace(points, [(15, 27, 5), (18, 28, 26), (21, 28, 30), (22, 28, 31)])
    points = merge(points, 1, 27)
    replace(points, [(12, 10, 30), (25, 28, 30), (30, 27, 29)])
    points = merge(points, 2, 29)
    return replace(points,
                   [(22, 25, 28), (25, 25, 29)],
                   [(18, 25, 28), (25, 25, 30), (22, 25, 29)])


def start34():
    return replace(parent(34),
                   [(18, 30, 25), (19, 31, 25), (26, 32, 21), (27, 32, 25)],
                   [(16, 30, 25), (26, 31, 21), (19, 33, 25), (26, 32, 29), (18, 32, 25)])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true", help="compare plane optimization with brute force")
    args = parser.parse_args()
    if args.self_test:
        print(f"Exact plane checks against brute force: {self_test()}")
        return
    for n, build_start in [(31, start31), (34, start34)]:
        initial_bytes = witness_bytes(build_start())
        start_count, start_digest = STARTS[n]
        initial = checked_points(initial_bytes, n, start_count, start_digest)
        count, restarts, digest = FINALS[n]
        best, _, _, _ = search(initial, n, Random(10170 + n), restarts, 60, 8)
        raw = witness_bytes(best)
        checked_points(raw, n, count, digest)
        name = f"n{n}_f{count}.txt"
        if raw != (HERE / name).read_bytes():
            raise ValueError(f"Replay does not match {name}")
        print(f"Reproduced {name} byte for byte, SHA-256 {digest}")


if __name__ == "__main__":
    main()
