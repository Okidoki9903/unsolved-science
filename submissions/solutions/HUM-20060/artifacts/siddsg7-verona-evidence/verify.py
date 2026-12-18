#!/usr/bin/env python3
"""Summarize the manually verified Latin print states and Vatican folio units."""
import csv
from collections import Counter
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def read_tsv(name):
    with (HERE / name).open(encoding="utf-8", newline="") as file:
        return list(csv.DictReader(file, delimiter="\t"))


def main():
    rows = read_tsv("turner-anchors.tsv")
    units = read_tsv("folio-units.tsv")
    assert len({row["id"] for row in rows}) == len(rows)
    assert all(row["verona_status"] in {"read", "mixed", "supplied"} for row in rows)
    assert all(bool(row["upright_core"]) == (row["verona_status"] != "supplied")
               for row in rows)
    assert [int(row["sequence"]) for row in units] == list(range(1, len(units) + 1))
    anchors = {row["id"]: row for row in rows}
    assert [anchors[key]["verona_status"] for key in ("a12", "b11")] == ["supplied", "read"]
    assert [anchors[key]["verona_status"] for key in ("b03", "b17")] == ["read", "supplied"]
    totals = {}
    for group in ("apostle_name", "other_anchors"):
        counts = Counter(row["verona_status"] for row in rows if row["group"] == group)
        totals[group] = dict(sorted(counts.items()))
    assert totals["apostle_name"] == {"mixed": 3, "read": 3, "supplied": 7}
    print(json.dumps({"anchor_counts": totals, "mapped_folio_units": len(units)}, indent=2))


if __name__ == "__main__":
    main()
