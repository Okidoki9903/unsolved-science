"""Replay the four submitted witnesses from the bundled parent coordinates."""

import argparse
from hashlib import sha256
from pathlib import Path
from random import Random

from plane_search import search, self_test, witness_bytes
from verify import parse_witness, verify

HERE = Path(__file__).resolve().parent
PARENTS = {
    20: (95, "2434a53bd143715c52b1b0ceeb065bf44cb99ed21c398faa7c52035181d878f3"),
    23: (121, "5e3ca8b2b20a37715cd1c66eac9c49958e6d381142fd3480ae3dc4c010981bd9"),
    32: (186, "39fe42236b22a9cbb4a52f07905313bd532363b412553127601de73c6b0bb233"),
    34: (202, "ff9b9f2a971efb686399f17e5c07ffac45c8f180a3882eddb429279686ee1840"),
}
STARTS = {
    19: (86, "3aca918c89a3c5aa37ec30a80bbbe0a5b965be8ab77d9cc405a45693bd07d800"),
    22: (110, "6fe2af9a7764e07f21bd1f72a77720e4cc6e078f76ce937e185b63a6388a9aa7"),
    31: (177, "7c3bda6aab7cf712a95fb0b590b472ef0694171127a4f3541305478a8a50e8c6"),
    34: (203, "e65ef48fa03c1d9938fa7c89cc93f9db21e7aa269be6a7805ca048a56294afee"),
}
FINALS = {
    # Count, seed, restarts, sweeps per restart, kick limit, and witness digest.
    19: (88, 89344, 6, 40, 8, "2774dc245bf9fb27173b10ea1dab3510ee87e5e7b1013f45202dafb6f79a4fbd"),
    22: (111, 62370, 3, 25, 6, "0be6010b5bc1610f50fbaabaf6c53220978db4eb43612250249803bb5c256655"),
    31: (184, 10201, 8, 60, 8, "a2214350aa6d213b628f2303332906e30c185f183959dc8c0f7b5027eebbf3e5"),
    34: (208, 10204, 2, 60, 8, "fdee09cda436b896190a2fbe4e4d3934ef8ba19703fbb399ea7e770710132e27"),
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


def start19():
    points = parent(20)
    replace(points, [(0, 9, 17), (1, 9, 18), (2, 9, 19), (3, 4, 1), (3, 10, 2),
                     (4, 15, 7), (13, 10, 18), (14, 15, 18), (17, 19, 18)])
    for axis, lower in enumerate((3, 9, 18)):
        points = merge(points, axis, lower)
    return points


def start22():
    cuts = (2, 13, 9)
    return {
        tuple(value - (value > cut) for value, cut in zip(point, cuts))
        for point in parent(23)
        if all(value != cut for value, cut in zip(point, cuts))
    }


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
    for n, build_start in [(19, start19), (22, start22), (31, start31), (34, start34)]:
        initial_bytes = witness_bytes(build_start())
        start_count, start_digest = STARTS[n]
        initial = checked_points(initial_bytes, n, start_count, start_digest)
        count, seed, restarts, sweeps, kick, digest = FINALS[n]
        best, _, _, _ = search(initial, n, Random(seed), restarts, sweeps, kick)
        raw = witness_bytes(best)
        checked_points(raw, n, count, digest)
        name = f"n{n}_f{count}.txt"
        if raw != (HERE / name).read_bytes():
            raise ValueError(f"Replay does not match {name}")
        print(f"Reproduced {name} byte for byte, SHA-256 {digest}")


if __name__ == "__main__":
    main()
