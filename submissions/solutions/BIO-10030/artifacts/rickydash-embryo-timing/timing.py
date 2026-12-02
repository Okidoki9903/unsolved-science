"""Cross-validated forecasts of separate intervals of embryonic development."""

import argparse
from collections import Counter
import csv
import hashlib
import json
import math
from pathlib import Path
from urllib.request import urlopen
import warnings

import numpy as np
from openpyxl import load_workbook


SOURCE = "https://static-content.springer.com/esm/art%3A10.15252%2Fmsb.20209895/MediaObjects/44320_2021_BFMSB20209895_MOESM{}_ESM.xlsx"
SPECIES = {
    "fly": (3, "03891857e15f3755f7c8141227595014acc2bd5161bd4d9c2efdc562963d3fed", 14, 30,
            ("13th Cleavage", "End of Cell Elongation", "Beginning of Pole Cell Migration", "End of Germband Retraction")),
    "frog": (4, "5589ef31f204196a44492035ad7fda65e33c69ac2567a3310f7962ab48f5c639", 12, 29,
             ("3rd Cleavage", "8th Cleavage", "9th Cleavage", "Late Gastrulation")),
}
MODELS = ("constant", "proportional", "temperature", "temperature_and_pace")


def read_species(name, cache):
    ev, digest, lo, hi, landmarks = SPECIES[name]
    path = cache / f"EV{ev}.xlsx"
    if not path.exists():
        with urlopen(SOURCE.format(ev + 3), timeout=45) as response:
            data = response.read()
        if hashlib.sha256(data).hexdigest() != digest:
            raise ValueError("Publisher's attachment differs from the recorded workbook.")
        path.write_bytes(data)
    if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
        raise ValueError(f"Checksum mismatch in {path}")
    book = load_workbook(path, read_only=True, data_only=True)
    counts = Counter()
    records = []
    for sheet in book.worksheets:
        if sheet.title == "Legend":
            continue
        with warnings.catch_warnings():
            # This read-only view uses numeric cell caches. An Excel display extension is irrelevant.
            warnings.filterwarnings("ignore", message="Unknown extension is not supported")
            rows = list(sheet.values)
        temp_row = next(r for r in rows if r[0] == "Temp")
        kelvin, temp = temp_row[1:3]
        assert math.isclose(kelvin, temp + 273.15, abs_tol=1e-6)
        assert math.isclose(float(sheet.title.split("R")[0]), temp)
        header = next(r for r in rows if str(r[1]).strip(" :").lower() == "score name")
        indices = [header.index(mark) for mark in landmarks]
        batches_before = len(records)
        counts["all_sheets"] += 1
        counts["all_timestamp_rows"] += sum(r[1] == "T-Stamp" for r in rows)
        if not lo <= math.floor(temp + 0.5) <= hi:
            counts["out_of_range_sheets"] += 1
            continue
        for i, row in enumerate(rows):
            if row[1] != "T-Stamp":
                continue
            counts["timestamp_rows_in_range"] += 1
            times = [row[j] for j in indices]
            if not all(isinstance(x, (int, float)) and math.isfinite(x) for x in times):
                counts["missing_landmark"] += 1
                continue
            if not all(x < y for x, y in zip(times, times[1:])):
                counts["unordered_landmark"] += 1
                continue
            early = times[1] - times[0]
            later = times[3] - times[2]
            # Cross-check using the workbook's separate accumulated-time representation where present.
            cumulative = [rows[i + 1][j] for j in indices]
            assert rows[i + 1][1] == "Accumulated"
            if all(isinstance(x, (int, float)) for x in cumulative):
                assert math.isclose(cumulative[1] - cumulative[0], early, abs_tol=1e-6)
                assert math.isclose(cumulative[3] - cumulative[2], later, abs_tol=1e-6)
                counts["accumulated_cross_checks"] += 1
            records.append(dict(batch=sheet.title, temp=float(temp), embryo=str(row[0]),
                                early=float(early), later=float(later)))
        if len(records) == batches_before:
            counts["in_range_sheets_without_complete_embryos"] += 1
    book.close()
    assert len({(r["batch"], r["embryo"]) for r in records}) == len(records)
    counts["complete_embryos"] = len(records)
    return records, dict(counts)


def design(model, rows):
    early = np.array([math.log(r["early"]) for r in rows])
    # Fixed centering and units keep the quadratic well scaled across temperatures.
    t = np.array([1000 * (293.15 / (r["temp"] + 273.15) - 1) for r in rows])
    cols = [np.ones(len(rows))]
    if model.startswith("temperature"):
        cols.extend((t, t*t))
    if model == "temperature_and_pace":
        cols.append(early)
    offset = early if model == "proportional" else np.zeros(len(rows))
    return np.column_stack(cols), offset


def score(records):
    temp = np.array([r["temp"] for r in records])
    later = np.array([r["later"] for r in records])
    batches = Counter(r["batch"] for r in records)
    weights = np.array([1 / batches[r["batch"]] for r in records])
    for model in MODELS:
        x, offset = design(model, records)
        y = np.log(later) - offset
        for held_temp in sorted(set(temp)):
            held = temp == held_temp
            train = ~held
            a = x[train] * np.sqrt(weights[train, None])
            b = y[train] * np.sqrt(weights[train])
            beta, _, rank, _ = np.linalg.lstsq(a, b, rcond=None)
            if rank != x.shape[1]:
                raise ValueError(f"Rank deficiency in {model} at {held_temp}")
            estimate = np.exp(np.sum(x[held] * beta, axis=1) + offset[held])
            for i, prediction in zip(np.flatnonzero(held), estimate):
                records[i][model] = float(prediction)

    rows = []
    for batch, count in batches.items():
        members = [r for r in records if r["batch"] == batch]
        truth = np.array([p["later"] for p in members])
        row = {"batch": batch, "temp": members[0]["temp"], "embryos": count}
        for m in MODELS:
            est = np.array([p[m] for p in members])
            row[m] = float(np.abs(est - truth).mean())
        # Every possible donor (including the embryo itself) is equally likely in a random permutation.
        individual = np.array([r["temperature_and_pace"] for r in members])
        row["within_batch_permuted"] = float(np.abs(individual[:, None] - truth[None, :]).mean())
        rows.append(row)
    return rows


def summarize(rows):
    temps = sorted({r["temp"] for r in rows})
    fields = [*MODELS, "within_batch_permuted"]
    def means(subset):
        return {m: float(np.mean([r[m] for r in subset])) for m in fields}
    contrasts = {}
    # Resample all batches from each sampled temperature, retaining equal-batch weighting.
    for other in ("temperature", "within_batch_permuted"):
        diffs = [[r["temperature_and_pace"] - r[other] for r in rows if r["temp"] == t] for t in temps]
        sums, counts = np.array([sum(v) for v in diffs]), np.array([len(v) for v in diffs])
        ix = np.random.default_rng(20261202).integers(len(temps), size=(10000, len(temps)))
        draws = sums[ix].sum(axis=1) / counts[ix].sum(axis=1)
        contrasts["pace_minus_" + other] = {
            "mean_MAE_change_min": float(sums.sum()/counts.sum()),
            "conditional_temp_bootstrap_95": np.quantile(draws, [0.025, 0.975]).tolist(),
            "batches_improved": sum(r["temperature_and_pace"] < r[other] - 1e-10 for r in rows)}
    return {"embryos": sum(r["embryos"] for r in rows), "batches": len(rows),
            "distinct_temperatures": len(temps), "temperature_range_C": [temps[0], temps[-1]],
            "batches_with_multiple_embryos": sum(r["embryos"] > 1 for r in rows),
            "batch_balanced_MAE_min": means(rows),
            "interior_only_MAE_min": means([r for r in rows if temps[0] < r["temp"] < temps[-1]]),
            "paired": contrasts}


def write_csv(path, rows):
    with path.open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=rows[0].keys(), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def main(cache, out):
    cache.mkdir(parents=True, exist_ok=True)
    out.mkdir(parents=True, exist_ok=True)
    summaries, predictions, batches = {}, [], []
    for name in SPECIES:
        records, counts = read_species(name, cache)
        rows = score(records)
        summaries[name] = {**summarize(rows), "workbook_counts": counts}
        predictions.extend({"species": name, **r} for r in records)
        batches.extend({"species": name, **r} for r in rows)
    write_csv(out / "predictions.csv", predictions)
    write_csv(out / "batches.csv", batches)
    (out / "results.json").write_text(json.dumps(summaries, indent=2, allow_nan=False) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    main(args.cache, args.out)
