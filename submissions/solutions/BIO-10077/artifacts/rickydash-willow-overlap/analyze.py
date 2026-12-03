"""Withhold female–male ramet pairs and forecast overlap of recorded flower windows."""
import argparse
from collections import Counter, defaultdict
import csv
from dataclasses import dataclass
from functools import lru_cache
from itertools import product
import json
from pathlib import Path
from statistics import fmean

import numpy as np

from sources import inputs

DAYS = range(46, 130)
MODES = ("observed", "other_rows", "all_records")
MEASURES = ("genotype_brier", "sex_brier", "genotype_days_mae", "sex_days_mae",
            "observed_days", "shared_endpoint", "shared_endpoint_days")


@dataclass(frozen=True)
class Plant:
    id: int
    row: int
    sex: str
    genotype: str
    start: int | None
    end: int | None

    def contains(self, day):
        return self.start is not None and self.start <= day <= self.end


def plants(directory):
    with (directory / "willow_for_analysis_with_size_2021_corrected.csv").open(newline="") as file:
        rows = list(csv.DictReader(file))
    output = []
    for row in rows:
        endpoints = [None if row[k] == "NA" else int(row[k]) for k in ("start_openflw", "end_openflw")]
        start, end = endpoints
        if (start is None) != (end is None) or (start is not None and start > end):
            raise ValueError(f"Unusable open-flower interval at plant {row['id']}")
        output.append(Plant(int(row["id"]), int(row["row"]), row["sex"], row["genotype"], start, end))
    if len({p.id for p in output}) != len(output):
        raise ValueError("Repeated plant ID")
    return sorted(output, key=lambda p: p.id)


@lru_cache(maxsize=2048)
def calendar(training):
    return np.mean([[p.contains(day) for day in DAYS] for p in training], axis=0)


def prediction(females, males):
    return calendar(females) * calendar(males)


def panel_scores(data, mode):
    available = Counter(p.genotype for p in data if p.start is not None)
    if mode == "all_records":
        panel = data
    else:
        panel = [p for p in data if p.start is not None and available[p.genotype] >= 2]
    females = [p for p in panel if p.sex == "f"]
    males = [p for p in panel if p.sex == "m"]
    scores = []
    for f, m in product(females, males):
        rows = {f.row, m.row} if mode == "other_rows" else set()
        f_train = tuple(p for p in females if p != f and p.row not in rows)
        m_train = tuple(p for p in males if p != m and p.row not in rows)
        fg = tuple(p for p in f_train if p.genotype == f.genotype)
        mg = tuple(p for p in m_train if p.genotype == m.genotype)
        if not fg or not mg:
            continue
        observed = np.array([f.contains(day) and m.contains(day) for day in DAYS], dtype=int)
        days = int(observed.sum())
        shared = {f.start, f.end}.intersection({m.start, m.end}, DAYS)
        record = {"mode": mode, "female": f.id, "male": m.id, "f_genotype": f.genotype,
                  "m_genotype": m.genotype, "observed_days": days,
                  "shared_endpoint": int(bool(shared)), "shared_endpoint_days": len(shared)}
        for name, forecast in (("genotype", prediction(fg, mg)), ("sex", prediction(f_train, m_train))):
            record[name + "_brier"] = float(np.mean((forecast - observed) ** 2))
            record[name + "_days_mae"] = abs(float(forecast.sum()) - days)
        scores.append(record)
    return scores


def aggregates(rows):
    stats = {k: fmean(r[k] for r in rows) for k in MEASURES}
    stats["brier_gain"] = stats["sex_brier"] - stats["genotype_brier"]
    return stats


def write_csv(path, records):
    with path.open("w", newline="") as file:
        writer = csv.DictWriter(file, fieldnames=list(records[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(records)


def evaluate(data, out_dir):
    out_dir.mkdir(parents=True, exist_ok=True)
    all_pairs, all_groups = [], []
    counts = Counter(p.genotype for p in data if p.start is not None)
    summary = {"window": [DAYS.start, DAYS.stop - 1], "plants": len(data),
               "recorded_by_genotype": dict(sorted(counts.items())), "modes": {}}
    for mode in MODES:
        pairs = panel_scores(data, mode)
        grouped = defaultdict(list)
        for pair in pairs:
            grouped[pair["f_genotype"], pair["m_genotype"]].append(pair)
        groups = [{"mode": mode, "f_genotype": f, "m_genotype": m, "pairs": len(group),
                   **aggregates(group)} for (f, m), group in sorted(grouped.items())]
        summary["modes"][mode] = {"pairs": len(pairs), "combinations": len(groups),
                                  "combinations_with_lower_genotype_brier": sum(g["brier_gain"] > 0 for g in groups),
                                  "pairs_with_shared_endpoint": sum(p["shared_endpoint"] for p in pairs),
                                  "equal_genotype_pairs": aggregates(groups), "equal_plant_pairs": aggregates(pairs)}
        all_pairs.extend(pairs)
        all_groups.extend(groups)
    write_csv(out_dir / "pair_scores.csv", all_pairs)
    write_csv(out_dir / "genotype_scores.csv", all_groups)
    (out_dir / "metrics.json").write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input-dir", type=Path, required=True)
    parser.add_argument("--out-dir", type=Path, required=True)
    parser.add_argument("--download", action="store_true")
    options = parser.parse_args()
    inputs(options.input_dir, options.download)
    evaluate(plants(options.input_dir), options.out_dir)
