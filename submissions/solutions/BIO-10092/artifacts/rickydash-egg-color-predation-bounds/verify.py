"""Recount field records and exhaust the attainable missing-data bounds."""

import argparse
import csv
from decimal import Decimal
from fractions import Fraction as Q
import hashlib
import itertools
import json
from pathlib import Path
import re
import subprocess


def check_transcription(pdf, raw):
    if (
        hashlib.sha256(pdf.read_bytes()).hexdigest()
        != "281e720a929b40012caf52d0d4b9cb5097d7713e6a1a634dbf5246df2020a36b"
    ):
        raise ValueError("Unexpected article facsimile")
    text = subprocess.check_output(["pdftotext", "-layout", str(pdf), "-"], text=True)
    table = text.split("Table 3. Numbers of clutches placed")[1].split(
        "Note: Clutches destroyed"
    )[0]
    counts = []
    for line in table.splitlines():
        line = re.sub(r"^\s*[1-4], (?:forest|fallow)\s+", "", line).strip()
        if not re.fullmatch(r"\d+\s+\d+(?:\s+\d+)?", line):
            continue
        row = [int(x) for x in line.split()]
        counts.append(row if len(row) == 3 else [*row, 0])
    assert counts == [[s["plot"], s["retained"], s["predated"]] for s in raw["plots"]]
    table = text.split("Table 4. Clutch losses attributed")[1].split(
        "Total no. predated clutches"
    )[0]
    labels = [
        "Birds",
        "Rodents",
        "Mammals",
        "Indeterminate, eggs present",
        "Indeterminate, eggs removed",
    ]
    causes = ["bird", "rodent", "other_mammal", "unknown_present", "unknown_removed"]
    for text_label, key in zip(labels, causes, strict=True):
        found = re.search(
            r"^" + re.escape(text_label) + r"\s+([0-9 ]+)$", table, re.MULTILINE
        )
        assert found, text_label
        total, *cells = [int(i) for i in found[1].split()]
        assert cells[:4] == raw["colors_by_predator"][key]
        assert cells[4:] == raw["habitats_by_predator"][key]
        assert total == sum(cells[:4]) == sum(cells[4:])


def check_witnesses(raw, path):
    stored = json.loads(path.read_text())
    colors = stored["colors"]
    for retained, plots in stored["plots_by_white_retained"].items():
        assert len(plots) == 24
        white = 0
        for p, (block, observed) in enumerate(zip(plots, raw["plots"], strict=True)):
            assert len(block) == 4 and all(len(row) == 7 for row in block)
            assert all(
                all(isinstance(x, int) and 0 <= x <= 4 for x in row) and sum(row) == 4
                for row in block
            )
            assert sum(row[0] for row in block) == 16 - observed["retained"]
            assert sum(sum(row[2:]) for row in block) == observed["predated"]
            white += sum(
                sum(r[1:])
                for c, r in zip(colors, block, strict=True)
                if c in ("white", "spotted_white")
            )
        assert white == int(retained)
        for j, cause in enumerate(stored["outcomes"][2:], 2):
            color_total = [sum(block[c][j] for block in plots) for c in range(4)]
            habitat_total = [
                sum(row[j] for block in plots[i : i + 12] for row in block)
                for i in (0, 12)
            ]
            assert color_total == raw["colors_by_predator"][cause]
            assert habitat_total == raw["habitats_by_predator"][cause]


def all_bounds(raw, result):
    possibilities = {0}
    for p in raw["plots"]:
        n = p["retained"]
        possibilities = {
            prev + b for prev in possibilities for b in range(9) if 0 <= n - b <= 8
        }
    assert (min(possibilities), max(possibilities)) == tuple(
        result["min_max_retained_white"]
    )
    # Allow every color split of the agricultural losses and every possible bird attribution.
    bounds = {}

    def observe(key, value):
        if key in bounds:
            lo, hi = bounds[key]
            bounds[key] = (min(lo, value), max(hi, value))
        else:
            bounds[key] = (value, value)

    for w in possibilities:
        b = 346 - w
        observe("observed_all_attacks_per_assigned", Q(55 - 39, 192))
        observe("observed_all_attacks_per_retained", Q(55, w) - Q(39, b))
        for white_unknown, brown_unknown in itertools.product(range(22), range(15)):
            observe(
                "potential_bird_attacks_per_assigned",
                Q((24 + white_unknown) - (9 + brown_unknown), 192),
            )
            observe(
                "potential_bird_attacks_per_retained",
                Q(24 + white_unknown, w) - Q(9 + brown_unknown, b),
            )
        for additional_white, additional_brown in itertools.product(
            range(193 - w), range(193 - b)
        ):
            observe(
                "complete_exposure_if_missing_fates_arbitrary",
                Q(55 + additional_white - 39 - additional_brown, 192),
            )
    for k, (lo, hi) in bounds.items():
        assert (lo, hi) == tuple(Q(x["fraction"]) for x in result[k]), k


def check_nests(csv_path, out):
    nests = {}
    for row in csv.DictReader(csv_path.open(encoding="utf-8-sig")):
        nest = nests.setdefault(
            row["nest"],
            {
                "day": int(row["days"]),
                "event": int(row["predated"]),
                "visual": int(row["visualPredatorCensor"]) == 0,
            },
        )
        nest[row["zone"]] = Q(Decimal(row["eggWJND"]))
    ratios = [(r["L"] + r["R"]) / (2 * r["a"]) for r in nests.values()]
    assert sum(x > 1 for x in ratios) == out["with_cover_better_than_average_control"]
    assert (
        sum(r["a"] < min(r["L"], r["R"]) for r in nests.values())
        == out["with_cover_better_than_both_controls"]
    )
    assert (
        abs(
            float(sorted(ratios)[len(ratios) // 2])
            - out["median_background_to_cover_ratio"]
        )
        < 1e-10
    )
    for name, flag in (
        ("all_predation", "event"),
        ("visual_predator_subset", "visual"),
    ):
        for gap in (0, 2):
            pairs = wins = 0
            for a, b in itertools.combinations(nests.values(), 2):
                first, last = sorted([a, b], key=lambda v: v["day"])
                if not first[flag] or last["day"] - first["day"] <= gap:
                    continue
                # Comparing the ratio by cross-multiplication avoids floats and logs.
                x = (first["L"] + first["R"]) * last["a"]
                y = (last["L"] + last["R"]) * first["a"]
                pairs += 1
                wins += 2 * (y > x) + (x == y)
            comp = out[f"{name}_gap_over_{gap}_days"]
            assert pairs == comp["comparable_pairs"] and wins == round(
                2 * comp["concordant_plus_half_ties"]
            )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("counts", type=Path)
    p.add_argument("plover_csv", type=Path)
    p.add_argument("results", type=Path)
    p.add_argument(
        "--pdf",
        type=Path,
        help="Verify both transcribed tables against the source PDF using Poppler.",
    )
    a = p.parse_args()
    raw = json.loads(a.counts.read_text())
    if a.pdf:
        check_transcription(a.pdf, raw)
    check_witnesses(raw, a.results / "witnesses.json")
    all_bounds(raw, json.loads((a.results / "partridge.json").read_text()))
    check_nests(a.plover_csv, json.loads((a.results / "plover.json").read_text()))
    print(
        "Both integer endpoint witnesses, five sharp bounds, and four independently recounted nest-survival comparisons passed."
    )
