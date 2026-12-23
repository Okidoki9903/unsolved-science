"""Replay the exact arbitrary single-line replacement certificate."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from verify import adjacency_count, exact_faces


COORDINATE_HASH = "ca8dea71e1b2bffe1cf1332285b1c64b3394bc59ba5829213894d6411200e37d"
SEED_HASH = "4356a9190a293e67c95dbef609d0cb5bf0e536b22b20b786cb11923a5539fa70"
EXPECTED = (499, 246792, 246792)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "seed", nargs="?", type=Path, default=Path(__file__).resolve().with_name("seed-lines.txt")
    )
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    source = args.seed.read_bytes()
    digest = sha256(source).hexdigest()
    if digest == COORDINATE_HASH:
        rows = [line.split() for line in source.decode("ascii").splitlines()]
    elif digest == SEED_HASH:
        rows = json.loads(source)["lines"]
    else:
        raise SystemExit("the seed does not match the included triples or the pinned public JSON")
    original = [tuple(map(int, row)) for row in rows]
    if len(original) != 40 or any(b == 0 for a, b, c in original):
        raise SystemExit("unexpected input chart")
    lines = [(Fraction(-a, b), Fraction(-c, b)) for a, b, c in original]
    if adjacency_count(lines) != 499 or len(exact_faces(lines)) != 499:
        raise SystemExit("exact seed counts disagree")
    root = Path(__file__).resolve().parent
    with TemporaryDirectory() as temporary_path:
        temporary = Path(temporary_path)
        exe = temporary / "full_replacement"
        table = temporary / "lines.txt"
        table.write_text("".join(f"{m} {b}\n" for m, b in lines))
        subprocess.run(
            [
                "g++", "-std=c++17", "-O3", "-Wall", "-Wextra", "-Werror",
                str(root / "full_replacement.cpp"), "-lgmpxx", "-lgmp", "-o", str(exe),
            ],
            check=True,
        )
        jobs = min(max(args.jobs, 1), len(lines))
        cuts = [len(lines) * j // jobs for j in range(jobs + 1)]

        def run(block):
            lo, hi = block
            return subprocess.check_output(
                [str(exe), str(table), "499", str(lo), str(hi)], text=True
            )

        with ThreadPoolExecutor(max_workers=jobs) as pool:
            logs = pool.map(run, zip(cuts, cuts[1:]))
            rows = []
            for log in logs:
                parts = log.splitlines()
                if len(parts) % 2:
                    raise SystemExit("incomplete or improved log")
                for row, result in zip(parts[::2], parts[1::2]):
                    match = re.fullmatch(
                        r"  exact best (\d+) critical slopes (\d+) coalescing groups (\d+)",
                        result,
                    )
                    if match is None or tuple(map(int, match.groups())) != EXPECTED:
                        raise SystemExit(f"unexpected replacement result: {row} {result}")
                    rows.append(int(row.split()[1]))
                    print(row)
                    print(result)
            if rows != list(range(len(lines))):
                raise SystemExit("replacement scan did not cover all deleted lines")
    print("PASS: all 40 arbitrary single-line replacements have exact maximum 499")


if __name__ == "__main__":
    main()
