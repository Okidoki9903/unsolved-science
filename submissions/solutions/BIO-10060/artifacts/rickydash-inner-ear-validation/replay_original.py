"""Run the historical R functions and native permutation code on both archived landmark sets."""

import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import urllib.request

import numpy as np

from fetch import ARCHIVES
from shapes import read_data


def run(data, output):
    base = Path(__file__).resolve().parent
    r = shutil.which("R")
    rscript = shutil.which("Rscript")
    if not r or not rscript:
        raise SystemExit(
            "Install R, MASS, Rcpp and RcppArmadillo for the optional historical replay"
        )
    output.mkdir(parents=True, exist_ok=True)
    source = output / "historical-sources"
    manifest = json.loads((base / "historical-sources.json").read_text())
    for item in manifest:
        path = source / item["path"]
        path.parent.mkdir(parents=True, exist_ok=True)
        if (
            path.exists()
            and hashlib.sha256(path.read_bytes()).hexdigest() == item["sha256"]
        ):
            continue
        with urllib.request.urlopen(item["url"], timeout=60) as response:
            blob = response.read()
        if hashlib.sha256(blob).hexdigest() != item["sha256"]:
            raise ValueError(item["url"])
        path.write_bytes(blob)
    native = source / "Morpho" / "src"

    def capture(command):
        return subprocess.check_output(command, text=True).strip()

    includes = capture(
        [
            rscript,
            "-e",
            'cat(paste0("-I",shQuote(system.file("include",package="Rcpp"))),paste0("-I",shQuote(system.file("include",package="RcppArmadillo"))))',
        ]
    )
    libraries = " ".join(
        capture([r, "CMD", "config", key])
        for key in ["LAPACK_LIBS", "BLAS_LIBS", "FLIBS"]
    )
    subprocess.run(
        [r, "CMD", "SHLIB", "CVAdists.cpp"],
        cwd=native,
        env=dict(os.environ, PKG_CPPFLAGS=includes, PKG_LIBS=libraries),
        check=True,
    )
    for year, (_, _, _, sha) in ARCHIVES.items():
        archive = data / f"palci-{year}.zip"
        assert hashlib.sha256(archive.read_bytes()).hexdigest() == sha
        ids, coordinates, ecology, _, _ = read_data(archive, year)
        np.savetxt(
            output / f"coords-{year}.txt", coordinates.reshape(-1, 3), fmt="%.17g"
        )
        with (output / f"labels-{year}.csv").open("w", newline="") as f:
            writer = csv.writer(f, lineterminator="\n")
            writer.writerow(["ID", "ecology"])
            writer.writerows((k, ecology[k]["ecology"]) for k in ids)
    subprocess.run(
        [rscript, base / "replay_original.R", source.resolve(), output.resolve()],
        check=True,
    )
    for year in ARCHIVES:
        new = output / f"historical-{year}.csv"
        old = base / "validation" / new.name
        with new.open() as f, old.open() as g:
            if list(csv.DictReader(f)) != list(csv.DictReader(g)):
                raise ValueError(f"Historical classifications changed for {year}")
    print("All 322 case-level decisions match the two reference replays")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("data_directory", type=Path)
    p.add_argument("output_directory", type=Path)
    a = p.parse_args()
    run(a.data_directory, a.output_directory)
