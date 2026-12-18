"""Independent check from the original phenotype table and separate plant map.

For each held pair, enumerate intersections of all remaining training pairs.
Integrate the resulting step function over endpoint blocks to obtain losses.
No imports from the main analysis.
"""
import argparse
from collections import Counter, defaultdict
import csv
import hashlib
from itertools import product
import json
from math import isclose
from pathlib import Path
from statistics import mean

START, STOP = 46, 130  # exclusive end


def read(path):
    with path.open(newline="") as file:
        return list(csv.DictReader(file))


def source_plants(directory):
    records = json.loads(Path(__file__).with_name("sources.json").read_text())
    for item in records:
        assert hashlib.sha256((directory / item["name"]).read_bytes()).hexdigest() == item["sha256"]
    ids = {}
    for p in read(directory / "willow_genotype_R.csv"):
        key = int(p["location"])
        assert key not in ids
        ids[key] = (p["sex"], p["genotype"], int(p["row"]))
    dates = {}
    for p in read(directory / "willowPhenWide.csv"):
        key = int(p["id"])
        assert key not in dates and key in ids
        dates[key] = None if p["start_openflw"] == "NA" else (int(p["start_openflw"]), int(p["end_openflw"]))
        assert (dates[key] is None) == (p["end_openflw"] == "NA")
    assert dates.keys() == ids.keys()
    return ids, dates


def common(a, b):
    if not a or not b:
        return None
    left, right = max(a[0], b[0], START), min(a[1], b[1], STOP - 1)
    return (left, right) if left <= right else None


def integrate(females, males, actual):
    denominator = sum(females.values()) * sum(males.values())
    events = Counter({START: 0, STOP: 0})
    for (f, nf), (m, nm) in product(females.items(), males.items()):
        span = common(f, m)
        if span:
            events[span[0]] += nf * nm
            events[span[1] + 1] -= nf * nm
    if actual:
        events[actual[0]] += 0
        events[actual[1] + 1] += 0
    changes = sorted(events)
    active = loss = expected = 0
    for left, right in zip(changes, changes[1:]):
        active += events[left]
        width = right - left
        y = int(actual is not None and actual[0] <= left <= actual[1])
        loss += width * (active - y * denominator) ** 2
        expected += width * active
    total = actual[1] - actual[0] + 1 if actual else 0
    return loss / ((STOP - START) * denominator ** 2), abs(expected / denominator - total)


def rebuild(meta, dates, mode):
    n_observed = Counter(meta[i][1] for i, bounds in dates.items() if bounds)
    pool = [i for i in meta if mode == "all_records" or (dates[i] and n_observed[meta[i][1]] > 1)]
    sexes = {s: [i for i in pool if meta[i][0] == s] for s in ("f", "m")}
    for f, m in product(sexes["f"], sexes["m"]):
        rows = {meta[f][2], meta[m][2]} if mode == "other_rows" else set()
        train = [i for i in pool if i not in (f, m) and meta[i][2] not in rows]
        foreground = {meta[f][1], meta[m][1]}
        g = [i for i in train if meta[i][1] in foreground]
        if len({meta[i][0] for i in g}) != 2:
            continue
        span = common(dates[f], dates[m])
        hits = [d for d in set(dates[f] or ()) if d in (dates[m] or ()) and START <= d < STOP]
        score = {"observed_days": span[1] - span[0] + 1 if span else 0,
                 "shared_endpoint": int(bool(hits)), "shared_endpoint_days": len(hits)}
        for name, group in (("genotype", g), ("sex", train)):
            fs, ms = [Counter(dates[i] for i in group if meta[i][0] == s) for s in ("f", "m")]
            score[name + "_brier"], score[name + "_days_mae"] = integrate(fs, ms, span)
        yield (mode, f, m), score


def compare(expected, actual, label):
    for key, value in expected.items():
        if not isclose(float(actual[key]), value, rel_tol=1e-10, abs_tol=1e-12):
            raise ValueError(f"{label}: {key}: expected {value}, got {actual[key]}")


def average(records):
    result = {k: mean(x[k] for x in records) for k in records[0]}
    result["brier_gain"] = result["sex_brier"] - result["genotype_brier"]
    return result


def check(directory, results):
    meta, dates = source_plants(directory)
    tab = read(results / "pair_scores.csv")
    targets = {(r["mode"], int(r["female"]), int(r["male"])): r for r in tab}
    groups = read(results / "genotype_scores.csv")
    combination_rows = {(r["mode"], r["f_genotype"], r["m_genotype"]): r for r in groups}
    assert len(tab) == len(targets) and len(groups) == len(combination_rows)
    report = json.loads((results / "metrics.json").read_text())
    assert report["plants"] == len(meta) and report["window"] == [START, STOP - 1]
    assert Counter(meta[i][1] for i in dates if dates[i]) == report["recorded_by_genotype"]
    for mode in ("observed", "other_rows", "all_records"):
        blocks = defaultdict(list)
        for key, score in rebuild(meta, dates, mode):
            entry = targets.pop(key)
            f, m = meta[key[1]][1], meta[key[2]][1]
            assert (f, m) == (entry["f_genotype"], entry["m_genotype"])
            compare(score, entry, key)
            blocks[f, m].append(score)
        estimates = []
        for (f, m), block in blocks.items():
            comparison = average(block)
            entry = combination_rows.pop((mode, f, m))
            assert int(entry["pairs"]) == len(block)
            compare(comparison, entry, (mode, f, m))
            estimates.append(comparison)
        mode_result = report["modes"][mode]
        rows = [r for group in blocks.values() for r in group]
        assert len(rows) == mode_result["pairs"] and len(estimates) == mode_result["combinations"]
        assert sum(x["shared_endpoint"] for x in rows) == mode_result["pairs_with_shared_endpoint"]
        assert sum(x["brier_gain"] > 0 for x in estimates) == mode_result["combinations_with_lower_genotype_brier"]
        compare(average(rows), mode_result["equal_plant_pairs"], mode)
        compare(average(estimates), mode_result["equal_genotype_pairs"], mode)
    assert not targets and not combination_rows
    print(f"Verified {len(meta)} source plant IDs, {len(tab)} pair scores, {len(groups)} genotype-combination scores and all three panels.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input-dir", type=Path, required=True)
    parser.add_argument("--result-dir", type=Path, required=True)
    args = parser.parse_args()
    check(args.input_dir, args.result_dir)
