"""Replay the census, archived source audit, exact probability and figure from one command."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory
import clamping
import count_archive
import fetch
import figure
import independent
import probability
import raw_repetition
import repetitions
import validate_seed


def with_output(args, target):
    with target.open("w") as stream:
        subprocess.run(list(map(str, args)), check=True, stdout=stream)


def run(source, dest):
    src = Path(__file__).resolve().parent
    dest.mkdir(parents=True, exist_ok=True)
    if fetch.checksum(source) != fetch.SHA:
        raise ValueError("Original Experiment 3 ZIP hash mismatch")
    compiler = os.environ.get("CXX") or shutil.which("c++")
    if not compiler:
        raise RuntimeError("A C++17 compiler is required")
    with TemporaryDirectory() as tmp:
        b = Path(tmp)
        for name in ["census", "seed_replay"]:
            subprocess.run(
                [
                    compiler,
                    "-std=c++17",
                    "-O3",
                    str(src / (name + ".cpp")),
                    "-o",
                    str(b / name),
                ],
                check=True,
            )
        with_output([b / "census", dest], dest / "census-totals.csv")
        with_output([b / "seed_replay", "--first"], dest / "first-cohort-seeds.csv")

        def seeds(k):
            with_output([b / "seed_replay", k, dest], dest / f"seed-cycle-{k}.csv")

        with ThreadPoolExecutor(max_workers=2) as executor:
            a = executor.submit(seeds, 2)
            b3 = executor.submit(seeds, 3)
            probability.main(dest)
            clamping.main(dest)
            independent.main(dest)
            count_archive.main(source, dest)
            repetitions.main(source, dest)
            raw_repetition.main(source, dest)
            a.result()
            b3.result()
        validate_seed.main(source, dest)
        figure.main(dest)


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("zip", type=Path)
    cli.add_argument("dest", type=Path)
    args = cli.parse_args()
    run(args.zip, args.dest)
