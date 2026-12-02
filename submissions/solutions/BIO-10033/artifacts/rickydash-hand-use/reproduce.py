"""Retrieve hash-verified public sources and reproduce aggregate-only hand predictions."""

import argparse
from hashlib import file_digest
import json
from pathlib import Path
import shutil
import subprocess
import sys
from urllib.request import Request, urlopen


HERE = Path(__file__).resolve().parent


def fetch(cache, rec):
    path = cache / rec["file"]

    def matches(p):
        with p.open("rb") as f:
            return file_digest(f, "sha256").hexdigest() == rec["sha256"]

    if not path.is_file():
        tmp = path.with_suffix(path.suffix + ".part")
        req = Request(
            rec["url"],
            headers={"User-Agent": "Mozilla/5.0 (research data reproducibility)"},
        )
        with urlopen(req, timeout=120) as stream, tmp.open("wb") as f:
            shutil.copyfileobj(stream, f)
        if not matches(tmp):
            raise ValueError(f"Unexpected source hash for {path.name}")
        tmp.replace(path)
    elif not matches(path):
        raise ValueError(f"Unexpected cached bytes for {path.name}")


def main(cache, out):
    cache.mkdir(parents=True, exist_ok=True)
    out.mkdir(parents=True, exist_ok=True)
    for src in json.loads((HERE / "sources.json").read_text())["inputs"]:
        fetch(cache, src)
    for script in ("hand", "archive_comparison", "check"):
        subprocess.run([sys.executable, HERE / f"{script}.py", cache, out], check=True)
    subprocess.run([sys.executable, HERE / "figure.py", out], check=True)
    details = json.loads((out / "results.json").read_text())
    earlier = json.loads((out / "archive_comparison.json").read_text())
    p = details["primary"]
    c = details["common_late_prediction"]
    actual = {
        "primary_children": p["children"],
        "primary_rmse_baseline": p["pooled"]["training_mean"]["rmse"],
        "primary_rmse_early_hand": p["pooled"]["linear"]["rmse"],
        "primary_rmse_gain": p["gain"],
        "gain_interval_low": p["bootstrap95"]["gain"][0],
        "gain_interval_high": p["bootstrap95"]["gain"][1],
        "common_children": c["children"],
        "late_task_rmse_gain": c["rmse_difference"],
        "earlier_table_rows": earlier["children_in_table"],
        "fit_on_earlier_table_rmse": earlier["errors"]["primary_cohort_fit"]["rmse"],
    }
    expected = json.loads((HERE / "benchmark.json").read_text())
    if actual.keys() != expected.keys() or any(
        abs(actual[k] - expected[k]) > 1e-10 for k in expected
    ):
        raise ValueError("Aggregate benchmark differs")
    (out / "benchmark.json").write_text(json.dumps(actual, indent=2) + "\n")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("cache", type=Path)
    p.add_argument("out", type=Path)
    a = p.parse_args()
    main(a.cache.resolve(), a.out.resolve())
