"""Verify both original supplements and reproduce lifespan estimates from raw records."""

import argparse
from hashlib import file_digest
import json
from pathlib import Path
import shutil
import subprocess
import sys
from urllib.request import urlopen

HERE = Path(__file__).resolve().parent
BASE = "https://pmc-oa-opendata.s3.amazonaws.com/PMC3865717.1/"
SOURCES = [
    (
        "NIHMS468358-supplement-3.zip",
        "30eb8e7b9a19f172288cb0c1713a0e5ec20b40b95a6e0fa57cf8218d1415d018",
    ),
    (
        "NIHMS468358-supplement-2.xls",
        "05b639dfac9a8f21513139e2306c3fe8c5c5d671e5e1768b1474900ee6d910d6",
    ),
]


def source(cache, name, expected):
    path = cache / name
    if not path.exists():
        tmp = path.with_suffix(path.suffix + ".part")
        try:
            with urlopen(BASE + name, timeout=90) as response, tmp.open("wb") as output:
                shutil.copyfileobj(response, output)
            with tmp.open("rb") as readback:
                if file_digest(readback, "sha256").hexdigest() != expected:
                    raise ValueError(f"Source digest differs for {name}")
            tmp.replace(path)
        finally:
            tmp.unlink(missing_ok=True)
    with path.open("rb") as stream:
        if file_digest(stream, "sha256").hexdigest() != expected:
            raise ValueError(f"Cached source digest differs for {name}")
    return path


def metrics(out):
    a = json.loads((out / "results.json").read_text())
    p = json.loads((out / "peers.json").read_text())
    return dict(
        source_worms=a["source_animals"],
        observed_ordinary_deaths=a["primary_deaths"],
        plates=a["primary_plates"],
        within_plate_variance_share=a["ordinary_deaths"]["within_plate"],
        between_plates_within_scanner_share=a["ordinary_deaths"][
            "between_plates_within_scanner"
        ],
        between_scanners_share=a["ordinary_deaths"]["between_scanners"],
        scanner_bootstrap_lower=a["within_plate_scanner_bootstrap_95"][0],
        scanner_bootstrap_upper=a["within_plate_scanner_bootstrap_95"][1],
        sixteen_day_KM_within_share=a["restricted_survival"][2]["within_plate"],
        scanner_peer_rmse_days=a["predictions"]["rmse_scanner"],
        plate_peer_rmse_days=a["predictions"]["rmse_plate"],
        calibrated_mix_rmse_days=p["rmse_mixed"],
        scanners_with_lower_mixed_error=p["improved_scanners"],
        within_to_total_df_corrected=p["within_to_total_sample_variance_ratio"],
    )


def run(cache, out):
    cache.mkdir(parents=True, exist_ok=True)
    out.mkdir(parents=True, exist_ok=True)
    archive, table = [source(cache, name, sha) for name, sha in SOURCES]
    result, peers = out / "results.json", out / "peers.json"
    for script, args in [
        ("analyze.py", [archive, result]),
        ("peers.py", [archive, peers]),
        ("verify.py", [archive, table, result, peers, out / "verification.json"]),
        ("plot.py", [result, peers, out / "lifespan-variation.png"]),
    ]:
        subprocess.run([sys.executable, HERE / script, *args], check=True)
    actual = metrics(out)
    expected = json.loads((HERE / "benchmark.json").read_text())
    if actual.keys() != expected.keys() or any(
        abs(actual[k] - v) > 1e-8 for k, v in expected.items()
    ):
        raise ValueError("Measured benchmark differs")
    (out / "benchmark.json").write_text(json.dumps(actual, indent=2) + "\n")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("cache", type=Path)
    p.add_argument("out", type=Path)
    a = p.parse_args()
    run(a.cache.resolve(), a.out.resolve())
