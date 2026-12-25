"""Recompute the BNCI calibration comparison from all 18 original MAT recordings."""

import argparse
import os
from pathlib import Path
import subprocess
import sys


def main(scratch, data):
    scratch = scratch.resolve()
    package = Path(__file__).resolve().parent
    manifest = package / "data_manifest.json"
    data = data.resolve() if data else scratch / "data"
    features = scratch / "features"
    results = scratch / "results"
    audit = scratch / "data_audit.json"
    scratch.mkdir(parents=True, exist_ok=True)
    env = dict(
        os.environ,
        OPENBLAS_NUM_THREADS="1",
        VECLIB_MAXIMUM_THREADS="1",
        OMP_NUM_THREADS="1",
        MPLBACKEND="Agg",
        MPLCONFIGDIR=str(scratch / "matplotlib"),
    )

    def run(script, *args):
        subprocess.run(
            [sys.executable, str(package / script), *map(str, args)],
            env=env,
            check=True,
        )

    run(
        "download.py",
        "--data",
        data,
        "--manifest",
        scratch / "download.json",
        "--expected",
        manifest,
    )
    run(
        "extract.py",
        "--data",
        data,
        "--manifest",
        manifest,
        "--cache",
        features,
        "--audit",
        audit,
    )
    run("analyze.py", "--features", features, "--audit", audit, "--out", results)
    run(
        "secondary_contrasts.py",
        "--scores",
        results / "scores_by_participant.csv",
        "--out",
        results / "secondary_contrasts.json",
    )
    run(
        "verify_preprocessing.py",
        "--data",
        data,
        "--receipt",
        results / "preprocessing_verification.json",
    )
    run(
        "verify.py",
        "--data",
        data,
        "--features",
        features,
        "--manifest",
        manifest,
        "--results",
        results,
        "--receipt",
        results / "verification.json",
    )
    print("Verified aggregate results in", results)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scratch", type=Path)
    parser.add_argument(
        "--data",
        type=Path,
        help="Directory for the original recordings; matching cached files are reused.",
    )
    args = parser.parse_args()
    main(args.scratch, args.data)
