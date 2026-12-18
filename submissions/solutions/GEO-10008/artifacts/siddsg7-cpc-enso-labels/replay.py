"""Reconstruct and compare the NOAA CPC ENSO historical episode labels."""
import argparse
import csv
import json
import re
from collections import Counter
from html.parser import HTMLParser
from itertools import combinations, groupby
from pathlib import Path

SERIES = ("oni5", "roni5", "oni6", "roni6")
SEASONS = "DJF JFM FMA MAM AMJ MJJ JJA JAS ASO SON OND NDJ".split()
KEYS = [(year, season) for year in range(1950, 2026) for season in SEASONS]
ROOT = Path(__file__).resolve().parent


class TableRows(HTMLParser):
    def __init__(self):
        super().__init__()
        self.rows = []
        self.row = None
        self.cell = None

    def handle_starttag(self, tag, attrs):
        if tag == "tr":
            self.row = []
        if tag in {"td", "th"} and self.row is not None:
            self.cell = ["", "N"]
        if self.cell is None:
            return
        attrs = dict(attrs)
        classes = attrs.get("class", "").split()
        style = attrs.get("style", "").lower().replace(" ", "")
        if "roni-cold" in classes or "color:blue" in style:
            self.cell[1] = "C"
        if "roni-warm" in classes or "color:red" in style:
            self.cell[1] = "W"

    def handle_data(self, data):
        if self.cell is not None:
            self.cell[0] += data

    def handle_endtag(self, tag):
        if tag in {"td", "th"} and self.cell is not None:
            self.row.append((self.cell[0].strip(), self.cell[1]))
            self.cell = None
        if tag == "tr" and self.row is not None:
            self.rows.append(self.row)
            self.row = None


def parse_html(source):
    parser = TableRows()
    parser.feed(source.read_text(encoding="utf-8", errors="replace"))
    output = {}
    for row in parser.rows:
        if not row or not re.fullmatch(r"\d{4}", row[0][0]):
            continue
        year = int(row[0][0])
        if not 1950 <= year <= 2025:
            continue
        assert len(row) == 13, (source, year, len(row))
        for season, (value, label) in zip(SEASONS, row[1:], strict=True):
            assert re.fullmatch(r"[+-]?\d\.\d", value), (source, year, season, value)
            key = year, season
            assert key not in output, (source, key)
            output[key] = (int(value.replace(".", "")), label)
    assert set(output) == set(KEYS), source
    return output


def project(html, destination):
    tables = [parse_html(html / f"{name}.html") for name in SERIES]
    with destination.open("w", newline="", encoding="utf-8") as stream:
        writer = csv.writer(stream, lineterminator="\n")
        columns = [f"{name}_{field}" for name in SERIES for field in ("tenths_c", "label")]
        writer.writerow(["year", "season", *columns])
        for key in KEYS:
            writer.writerow([*key, *(value for table in tables for value in table[key])])


def rule(values, cutoff):
    candidates = ("W" if value >= cutoff else "C" if value <= -cutoff else "N" for value in values)
    result = []
    for label, group in groupby(candidates):
        count = sum(1 for _ in group)
        result.extend([label if count >= 5 else "N"] * count)
    return result


def replay(projection):
    with projection.open(newline="", encoding="utf-8") as stream:
        rows = list(csv.DictReader(stream))
    keys = [(int(row["year"]), row["season"]) for row in rows]
    assert keys == KEYS
    values = {name: [int(row[f"{name}_tenths_c"]) for row in rows] for name in SERIES}
    labels = {name: [row[f"{name}_label"] for row in rows] for name in SERIES}
    assert all(set(label) <= {"N", "W", "C"} for label in labels.values())

    def mismatch(first, second):
        return sum(a != b for a, b in zip(first, second, strict=True))

    summary = {}
    for name in SERIES:
        summary[name] = {
            "episode_class_counts": dict(Counter(labels[name])),
            "inclusive_rule_mismatches": mismatch(labels[name], rule(values[name], 5)),
            "strict_rule_mismatches": mismatch(labels[name], rule(values[name], 6)),
        }
    assert all(item["inclusive_rule_mismatches"] == 0 for item in summary.values())

    comparisons = {}
    for left, right in combinations(SERIES, 2):
        comparisons[f"{left}_vs_{right}"] = {
            "different": mismatch(labels[left], labels[right]),
            "class_transitions": dict(Counter(
                f"{a}_to_{b}" for a, b in zip(labels[left], labels[right], strict=True)
            )),
        }

    definition_disagreements = [
        {key for key, a, b in zip(keys, labels[o], labels[r], strict=True) if a != b}
        for o, r in (("oni5", "roni5"), ("oni6", "roni6"))
    ]
    only_v5, only_v6 = definition_disagreements
    return {
        "seasons_per_series": len(keys),
        "summary": summary,
        "pairwise_comparisons": comparisons,
        "oni_roni_label_disagreements_by_version": {
            "both": len(only_v5 & only_v6),
            "only_v5": len(only_v5 - only_v6),
            "only_v6": len(only_v6 - only_v5),
        },
        "2024_jja_to_2025_amj_episode_labels": {
            name: "".join(labels[name][keys.index((2024, "JJA")):keys.index((2025, "AMJ")) + 1])
            for name in SERIES
        },
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project-from-html", type=Path)
    parser.add_argument("--projection", type=Path, default=ROOT / "cpc_projection.csv")
    args = parser.parse_args()
    if args.project_from_html:
        project(args.project_from_html, args.projection)
    print(json.dumps(replay(args.projection), sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
