"""Compare the directions of worker and cargo traffic during 20 real nest moves."""

import argparse
from collections import Counter, defaultdict
import csv
import hashlib
import json
import math
from pathlib import Path
from urllib.request import Request, urlopen

import numpy as np
import xlrd


URL = "https://journals.plos.org/plosone/article/file?id=10.1371%2Fjournal.pone.0112981.s001&type=supplementary"
DIGEST = "b403c8af63bcf39f49afc1a37a39800675deaf9415e8d38858ef36cb16f0c49e"


def workbook(path):
    if not path.exists():
        with urlopen(
            Request(URL, headers={"User-Agent": "Data-reproduction/1.0"}), timeout=45
        ) as source:
            raw = source.read()
        if hashlib.sha256(raw).hexdigest() != DIGEST:
            raise ValueError("Unexpected download from the publisher")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)
    if hashlib.sha256(path.read_bytes()).hexdigest() != DIGEST:
        raise ValueError("Original Table S1 checksum mismatch")
    return xlrd.open_workbook(path).sheet_by_index(0)


def valid(x):
    return isinstance(x, (int, float)) and math.isfinite(x) and x >= 0


def read_rows(sheet):
    labels = sheet.row_values(0)
    counts = Counter(input_rows=sheet.nrows - 1)
    groups = defaultdict(list)
    for i in range(1, sheet.nrows):
        # The worksheet has a later duplicate colony column among derived fields.
        raw = dict(zip(labels[:17], sheet.row_values(i, 0, 17)))
        duration = raw["time interval, min"]
        if not valid(duration) or duration == 0:
            counts["missing_or_nonpositive_duration"] += 1
            continue
        series = {}
        for label in ("charcoal", "dark wk", "seeds", "brood"):
            pair = [raw[f"{label} to {side} nest"] for side in ("new", "old")]
            if all(valid(x) and x == int(x) for x in pair):
                series[label] = np.array(pair, dtype=float)
        if not {"charcoal", "dark wk"} <= series.keys():
            counts["incomplete_primary_counts"] += 1
            continue
        colony = raw["colony"]
        assert valid(colony) and colony == int(colony)
        groups[int(colony)].append((duration, series))
        counts["eligible_rows"] += 1
    return groups, dict(counts)


def compare(rows, mode):
    a = np.zeros(2)
    b = np.zeros(2)
    n = 0
    removed_charcoal = np.zeros(2)
    reference = {"seeds": "seeds", "brood": "brood"}.get(mode, "dark wk")
    for duration, series in rows:
        cargo = series["charcoal"]
        if (mode == "two_minutes" and duration != 2) or reference not in series:
            removed_charcoal += cargo
            continue
        traffic = series[reference]
        if mode == "matched_worker":
            if traffic.sum() == 0:
                removed_charcoal += cargo
                continue
            # Weight the adjacent worker direction fraction by the number of
            # charcoal trips in this record, preserving each colony's cargo schedule.
            traffic = cargo.sum() * traffic / traffic.sum()
        weight = 1 / duration if mode == "per_minute" else 1
        a += cargo * weight
        b += traffic * weight
        n += 1
    result = dict(
        retained_rows=n,
        charcoal_new=a[0],
        charcoal_old=a[1],
        reference_new=b[0],
        reference_old=b[1],
        excluded_charcoal_new=removed_charcoal[0],
        excluded_charcoal_old=removed_charcoal[1],
    )
    if a.sum() and b.sum():
        result.update(
            charcoal_fraction=a[0] / a.sum(),
            reference_fraction=b[0] / b.sum(),
            difference=a[0] / a.sum() - b[0] / b.sum(),
        )
    return result


def summarize(groups, mode):
    rows = [
        dict(mode=mode, colony=i, **compare(group, mode))
        for i, group in sorted(groups.items())
    ]
    valid_rows = [r for r in rows if "difference" in r]
    contrasts = np.array([r["difference"] for r in valid_rows])
    rng = np.random.default_rng(10082)
    boot = rng.choice(contrasts, size=(10000, len(contrasts)), replace=True).mean(
        axis=1
    )
    loo = [(sum(contrasts) - c) / (len(contrasts) - 1) for c in contrasts]
    summary = dict(
        retained_rows_including_zero_denominator_colonies=sum(
            r["retained_rows"] for r in rows
        ),
        eligible_colonies=len(contrasts),
        excluded_zero_denominator_colonies=[
            r["colony"] for r in rows if "difference" not in r
        ],
        mean_charcoal_toward_new=float(
            np.mean([r["charcoal_fraction"] for r in valid_rows])
        ),
        mean_reference_toward_new=float(
            np.mean([r["reference_fraction"] for r in valid_rows])
        ),
        paired_difference=float(contrasts.mean()),
        positive_colonies=int(np.sum(contrasts > 0)),
        cluster_bootstrap_95=np.quantile(boot, [0.025, 0.975]).tolist(),
        leave_one_colony_out_range=[float(min(loo)), float(max(loo))],
        excluded_charcoal_trips=int(
            sum(r["excluded_charcoal_new"] + r["excluded_charcoal_old"] for r in rows)
        ),
    )
    return summary, rows


def main(source, output):
    groups, counts = read_rows(workbook(source))
    results = dict(source_sha256=DIGEST, records=counts, modes={})
    all_rows = []
    for mode in (
        "worker",
        "two_minutes",
        "per_minute",
        "matched_worker",
        "seeds",
        "brood",
    ):
        result, rows = summarize(groups, mode)
        results["modes"][mode] = result
        all_rows.extend(rows)
    output.mkdir(parents=True, exist_ok=True)
    with (output / "colonies.csv").open("w", newline="") as fd:
        w = csv.DictWriter(fd, fieldnames=all_rows[0].keys(), lineterminator="\n")
        w.writeheader()
        w.writerows(all_rows)
    (output / "results.json").write_text(
        json.dumps(results, indent=2, allow_nan=False) + "\n"
    )
    for mode, r in results["modes"].items():
        print(
            mode,
            r["eligible_colonies"],
            r["paired_difference"],
            r["cluster_bootstrap_95"],
        )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source", type=Path, help="Source XLS; downloaded if absent")
    p.add_argument("output", type=Path)
    args = p.parse_args()
    main(args.source, args.output)
