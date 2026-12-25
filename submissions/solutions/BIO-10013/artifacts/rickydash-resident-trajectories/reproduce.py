"""Reproduce selected yeast Golgi measurements from the source archives."""

import argparse
from hashlib import file_digest
import json
from pathlib import Path
import shutil
import subprocess
import sys
from urllib.request import Request, urlopen

import pymupdf


PACKAGE = Path(__file__).resolve().parent


def verify_file(path, source):
    with path.open("rb") as stream:
        digest = file_digest(stream, "sha256").hexdigest()
    if path.stat().st_size != source["bytes"] or digest != source["sha256"]:
        raise ValueError(f"Source bytes differ from the archived version: {path.name}")


def fetch(source, cache):
    path = cache / source["file"]
    if not path.exists():
        request = Request(
            source["url"],
            headers={"User-Agent": "Mozilla/5.0 (scientific data replay)"},
        )
        temporary = path.with_suffix(path.suffix + ".part")
        with urlopen(request, timeout=180) as response, temporary.open("wb") as output:
            shutil.copyfileobj(response, output)
        verify_file(temporary, source)
        temporary.replace(path)
    verify_file(path, source)
    return path


def main(cache, out):
    cache.mkdir(parents=True, exist_ok=True)
    data = out / "data"
    data.mkdir(parents=True, exist_ok=True)
    sources = json.loads((PACKAGE / "sources.json").read_text())["sources"]
    shutil.copyfile(PACKAGE / "sources.json", out / "sources.json")
    for source in sources:
        if "url" in source:
            path = fetch(source, cache)
            if source["role"] in {"trace_workbook", "channel_metadata"}:
                shutil.copyfile(path, data / path.name)
        else:
            with pymupdf.open(cache / "kurokawa2019.pdf") as doc:
                xref = doc[6].get_images(full=True)[0][0]
                image = doc.extract_image(xref)["image"]
            path = data / source["file"]
            path.write_bytes(image)
            verify_file(path, source)
    results = out / "results"
    for script, args in [
        ("analyze_traces", ["--data-dir", data, "--out-dir", results / "traces"]),
        (
            "audit_images",
            [
                "--data-dir",
                data,
                "--image-dir",
                cache,
                "--out-dir",
                results / "image_audit",
            ],
        ),
        (
            "extract_context",
            [
                "--data-dir",
                data,
                "--source-dir",
                cache,
                "--out-dir",
                results / "context",
            ],
        ),
        ("verify", ["--package", out, "--image-dir", cache]),
    ]:
        subprocess.run(
            [sys.executable, PACKAGE / "scripts" / f"{script}.py", *args], check=True
        )

    traces = json.loads((results / "traces/summary.json").read_text())
    primary = [r for r in traces["conditions"] if r["threshold"] == 0.25]
    cargo = json.loads((results / "context/published_cargo_endpoint.json").read_text())
    counts = json.loads(
        (results / "context/published_transition_counts.json").read_text()
    )
    actual = {
        "time_points": traces["total_raw_points"],
        "primary_tracks": primary[0]["tracks"],
        "median_peak_lag_seconds": primary[0]["peak_lag_Sec7_minus_Vrg4_s"]["median"],
        "raw_complete_at_quarter_peak": next(
            r["completed"] for r in primary if r["smoothing"] == "none"
        ),
        "smoothed_complete_at_quarter_peak": next(
            r["completed"] for r in primary if r["smoothing"] == "median3"
        ),
        "cargo_endpoint_relative_signal": cargo["mean_relative_Axl2_signal"],
        "published_four_cell_events": counts["observed_transitions"],
    }
    expected = json.loads((PACKAGE / "benchmark.json").read_text())
    if actual.keys() != expected.keys() or any(
        abs(actual[k] - expected[k]) > 1e-8 for k in expected
    ):
        raise ValueError("Reconstructed values diverged from the reference")
    (out / "benchmark.json").write_text(json.dumps(actual, indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    main(args.cache.resolve(), args.out.resolve())
