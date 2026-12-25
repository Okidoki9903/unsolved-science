"""Download three pinned primary sources and recompute surface-geometry checks."""

import argparse
from hashlib import file_digest
import json
from pathlib import Path
import shutil
import subprocess
import sys
from urllib.request import urlopen


HERE = Path(__file__).resolve().parent


def main(cache, out):
    cache.mkdir(parents=True, exist_ok=True)
    out.mkdir(parents=True, exist_ok=True)
    for row in json.loads((HERE / "sources.json").read_text())["datasets"]:
        path = cache / row["file"]
        if not path.exists():
            tmp = path.with_suffix(path.suffix + ".part")
            with urlopen(row["url"], timeout=60) as stream, tmp.open("wb") as target:
                shutil.copyfileobj(stream, target)
            with tmp.open("rb") as f:
                if file_digest(f, "sha256").hexdigest() != row["sha256"]:
                    raise ValueError(f"Source changed: {path.name}")
            tmp.replace(path)
        with path.open("rb") as f:
            if file_digest(f, "sha256").hexdigest() != row["sha256"]:
                raise ValueError(f"Source changed: {path.name}")
    for name in ("geometry", "check"):
        subprocess.run([sys.executable, HERE / f"{name}.py", cache, out], check=True)
    subprocess.run([sys.executable, HERE / "figure.py", out], check=True)
    d = json.loads((out / "results.json").read_text())
    p = d["primary"]
    b = d["bootstrap"]["100"]
    f = d["finite_pm1"]["equal_station_rmse"]
    actual = dict(
        traces=d["source_traces"],
        distinct_photos=d["distinct_photos"],
        adjusted_power=p["pooled"],
        block_interval_lower=b["slope95"][0],
        block_interval_upper=b["slope95"][1],
        equal_station_area_rmse=p["heldout"]["area"],
        equal_station_linear_rmse=p["heldout"]["linear_size"],
        equal_station_free_rmse=p["heldout"]["free"],
        fixed_finite_centered_hexagon_pm1_rmse=f["lattice_center_1"],
    )
    expected = json.loads((HERE / "benchmark.json").read_text())
    if actual.keys() != expected.keys() or any(
        abs(actual[k] - expected[k]) > 1e-7 for k in expected
    ):
        raise ValueError("Aggregate benchmark changed")
    (out / "benchmark.json").write_text(json.dumps(actual, indent=2) + "\n")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("cache", type=Path)
    p.add_argument("out", type=Path)
    a = p.parse_args()
    main(a.cache.resolve(), a.out.resolve())
