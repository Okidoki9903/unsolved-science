"""Rebuild the equine cartilage analysis from the authors' original archive."""

import argparse
from hashlib import file_digest
import json
from pathlib import Path
import shutil
import subprocess
import sys
from urllib.request import urlopen
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
NAME = "Equine_qMRI_and_reference_data.zip"
URL = "https://zenodo.org/api/records/3893218/files/" + NAME + "/content"
ARCHIVE_HASH = "cc0fc6a7331ba21caeb510477294cfed5deb23ce1308d53e768fd6fbbf3df413"
MAT_HASH = "f3f7ef4cd1860df31af4388cb519d0bd8d5c11510eee5e4f9639f554a1d5168f"


def copy_checked(stream, dest, expected):
    tmp = dest.with_suffix(dest.suffix + ".part")
    try:
        with tmp.open("wb") as output:
            shutil.copyfileobj(stream, output, 1024 * 1024)
        with tmp.open("rb") as readback:
            if file_digest(readback, "sha256").hexdigest() != expected:
                raise ValueError(f"Unexpected contents of {dest.name}")
        tmp.replace(dest)
    finally:
        tmp.unlink(missing_ok=True)


def measure(result):
    main = result["leave_pony_out"]["Eeq"]
    spatial = result["spatial_specificity"]["Eeq"]
    field = "animal_balanced_RMSE_MPa"
    lo, hi = result["comparisons"]["Eeq"]["cw100_vs_region_group_t2"][
        "conditional_animal_bootstrap_95pct_MSE_difference_MPa2"
    ]
    return {
        "animals": result["eligibility"]["Eeq"]["animals"],
        "explant_regions": result["eligibility"]["Eeq"]["ROIs"],
        "baseline_equilibrium_rmse_MPa": main["region_group"][field],
        "with_T2_equilibrium_rmse_MPa": main["region_group_t2"][field],
        "with_CW_equilibrium_rmse_MPa": main["region_group_cw100"][field],
        "T2_minus_CW_MSE_bootstrap_lower_MPa2": lo,
        "T2_minus_CW_MSE_bootstrap_upper_MPa2": hi,
        "CW_correct_region_interior_rmse_MPa": spatial["0"]["models"][
            "region_group_cw100"
        ][field],
        "CW_next_region_interior_rmse_MPa": spatial["1"]["models"][
            "region_group_cw100"
        ][field],
        "negative_CW_predictions": main["region_group_cw100"]["negative_predictions"],
        "negative_T2_predictions": main["region_group_t2"]["negative_predictions"],
        "animal_bundle_null_tail_assignments": result["animal_bundle_null"][
            "at_least_observed"
        ],
    }


def main(cache, out):
    cache.mkdir(parents=True, exist_ok=True)
    archive = cache / NAME
    if not archive.exists():
        with urlopen(URL, timeout=120) as response:
            copy_checked(response, archive, ARCHIVE_HASH)
    else:
        with archive.open("rb") as stream:
            if file_digest(stream, "sha256").hexdigest() != ARCHIVE_HASH:
                raise ValueError("Original archive hash differs")
    mat = cache / "Pony_AllData.mat"
    with (
        ZipFile(archive) as z,
        z.open("Equine_qMRI_and_reference_data/Pony_AllData.mat") as stream,
    ):
        copy_checked(stream, mat, MAT_HASH)
    for sub in ("data", "results", "figures"):
        (out / sub).mkdir(parents=True, exist_ok=True)
    shutil.copyfile(HERE / "protocol.json", out / "protocol.json")
    shutil.copyfile(
        HERE / "protocol_freeze.json", out / "results" / "protocol_freeze.json"
    )
    for script, args in [
        ("extract.py", [mat, "--out", out / "data"]),
        ("analysis.py", ["--root", out]),
        ("audit.py", ["--root", out, "--source-mat", mat]),
    ]:
        subprocess.run([sys.executable, HERE / script, *args], check=True)
    actual = measure(json.loads((out / "results/summary.json").read_text()))
    expected = json.loads((HERE / "benchmark.json").read_text())
    if actual.keys() != expected.keys() or any(
        abs(actual[k] - v) > 1e-8 for k, v in expected.items()
    ):
        raise ValueError(
            "The measurement comparison differs from the reference results"
        )
    (out / "benchmark.json").write_text(json.dumps(actual, indent=2) + "\n")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("cache", type=Path)
    p.add_argument("out", type=Path)
    a = p.parse_args()
    main(a.cache.resolve(), a.out.resolve())
