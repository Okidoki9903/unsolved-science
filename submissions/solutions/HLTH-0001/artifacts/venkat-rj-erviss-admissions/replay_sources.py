"""Rebuild all three filtered panels from the original, hash-verified ECDC publications."""

import argparse
import csv
from concurrent.futures import ThreadPoolExecutor
from datetime import date, timedelta
import hashlib
import io
import json
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PATHOGENS = ("SARS-CoV-2", "Influenza", "RSV")
REGIONAL_TOTALS = {"EU/EEA", "EU/EEA total", "EU/EEA countries", "Total"}


def extract(release, cache):
    saved = cache / (release["sha256"] + ".json")
    if saved.exists():
        return json.loads(saved.read_text())
    original = subprocess.check_output([
        "curl", "--compressed", "--fail", "--silent", "--show-error", "--location",
        "--max-time", "100", "--retry", "3", release["url"],
    ])
    if hashlib.sha256(original).hexdigest() != release["sha256"]:
        raise ValueError(f"Release hash mismatch for {release['issue']}")
    cutoff = (date.fromisoformat(release["issue"]) - timedelta(weeks=19)).strftime("%G-W%V")
    panels = {name: {} for name in PATHOGENS}
    for row in csv.DictReader(io.StringIO(original.decode("utf-8-sig"))):
        pathogen = row["pathogen"]
        if pathogen not in panels or row["pathogentype"] != pathogen:
            continue
        if row["age"].lower() != "total" or row["indicator"].lower() != "hospitaladmissions":
            continue
        country, week = row["countryname"], row["yearweek"]
        if country in REGIONAL_TOTALS or week < cutoff or not row["value"].strip():
            continue
        value = float(row["value"])
        if value < 0 or not value.is_integer():
            raise ValueError((country, week, value))
        counts = panels[pathogen].setdefault(country, {})
        if week in counts and counts[week] != value:
            raise ValueError((country, week, counts[week], value))
        counts[week] = int(value)
    with tempfile.NamedTemporaryFile(mode="w", dir=cache, delete=False) as output:
        json.dump(panels, output, separators=(",", ":"))
    Path(output.name).replace(saved)
    return panels


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, default=HERE / ".erviss-source-cache")
    parser.add_argument("--workers", type=int, default=4)
    args = parser.parse_args()
    args.cache.mkdir(parents=True, exist_ok=True)
    records = [json.loads(line) for line in (HERE / "release-manifest.jsonl").read_text().splitlines()]
    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        panels = list(pool.map(lambda release: extract(release, args.cache), records))
    for name in ("vintages.jsonl", "confirmation-vintages.jsonl"):
        with tempfile.NamedTemporaryFile(mode="w", dir=HERE, delete=False) as output:
            for record, data in zip(records, panels):
                selected = data["SARS-CoV-2"] if name == "vintages.jsonl" else {
                    p: data[p] for p in ("Influenza", "RSV")
                }
                output.write(json.dumps({**record, "data": selected}, separators=(",", ":")) + "\n")
        Path(output.name).replace(HERE / name)


if __name__ == "__main__":
    main()
