"""Replay internal dimension consistency in the KU copy of Rashid's Table 1."""
import argparse
import hashlib
import json
import re
from collections import defaultdict
from fractions import Fraction as Q
from itertools import groupby
from pathlib import Path

SOURCE_HASH = "08cbab89b356a52b830f2eb7387a253f882ce156719895b62600117748145d0f"
ROW = re.compile(
    r"(?:Ledoux (\d+) )?([xy]\d):([xy]\d) = (\S+) ([CI], (?:AH|Ht|Ha|H)) +"
    r"(?:(\d+:\d+) +)?(C, (?:AH|Ha|H))(?: +([VAP](?:, [VAP])*))?"
)
MARKS = {
    26: {"page": 28, "x_range": (415, 582), "axis_rows": {"x1": 470, "x2": 496, "x3": 483}},
    33: {"page": 32, "x_range": (400, 511), "axis_rows": {"x1": 471, "x4": 502}},
}
THRESHOLDS = (150, 185, 220)
SQRT2_LO = Q(1414213562373095, 10**15)
SQRT2_HI = Q(1414213562373096, 10**15)
SQRT5_LO = Q(2236067977499789, 10**15)
SQRT5_HI = Q(2236067977499790, 10**15)


def parse_table(pdf):
    rows = []
    for page_number in (7, 8):
        plate = None
        ordinal = 0
        for line in pdf.pages[page_number - 1].extract_text().splitlines():
            line = line.strip()
            if not re.search(r"[xy]\d:[xy]\d =", line):
                continue
            match = ROW.fullmatch(line)
            assert match is not None, (page_number, line)
            printed_plate, a, b, source, before, converted, after, texts = match.groups()
            if printed_plate:
                plate = int(printed_plate)
            ordinal += 1
            val = Q((converted or source).replace(":", "/"))
            rows.append({
                "page": page_number, "row": ordinal, "plate": plate,
                "dimension": a + ":" + b, "source_expression": source,
                "converted": converted, "ratio": val, "initial_class": before,
                "final_class": after, "classical_texts": texts,
            })
    assert len(rows) == 62 and sum(row["converted"] is not None for row in rows) == 31
    return rows


def implied_ratio(tree, a, b, implied=Q(1), parent=None):
    if a == b:
        return implied
    for neighbor, ratio in tree[a]:
        if neighbor == parent:
            continue
        found = implied_ratio(tree, neighbor, b, implied * ratio, a)
        if found is not None:
            return found
    return None


def closure(rows, attach_page_break_row):
    graphs = defaultdict(lambda: defaultdict(list))
    independent_cycles = []
    for row in rows:
        plate = row["plate"]
        if plate is None:
            assert (row["page"], row["row"]) == (8, 1)
            if not attach_page_break_row:
                continue
            plate = 22
        first, second = row["dimension"].split(":")
        tree = graphs[plate]
        val = row["ratio"]
        implied = implied_ratio(tree, first, second)
        if implied is None:
            tree[first].append((second, val))
            tree[second].append((first, 1 / val))
        else:
            independent_cycles.append({
                "plate": plate, "dimensional_pair": row["dimension"],
                "printed_ratio": str(val), "implied_ratio": str(implied),
                "closure_factor": str(implied / val),
            })
    return independent_cycles


def measured_widths(pdf):
    results = {}
    for plate, marks in MARKS.items():
        objects = pdf.pages[marks["page"] - 1].images
        assert len(objects) == 1
        image = objects[0].image.convert("L")
        lower, upper = marks["x_range"]
        result = {}
        for dimension, y in marks["axis_rows"].items():
            widths = []
            for threshold in THRESHOLDS:
                spans = (
                    list(xs) for dark, xs in groupby(
                        range(lower, upper + 1),
                        key=lambda x: image.getpixel((x, y)) < threshold,
                    ) if dark
                )
                span = max(spans, key=len, default=())
                if len(span) >= 15:
                    widths.append([threshold, span[0], span[-1], len(span)])
            assert widths
            # Allow two extra pixels of endpoint uncertainty on each side.
            padded = (min(x[3] for x in widths) - 4, max(x[3] for x in widths) + 4)
            result[dimension] = {"row": y, "spans": widths, "padded_width_range": padded}
        results[plate] = result
    return results


def raster_range(widths, plate, a, b):
    low_a, high_a = widths[plate][a]["padded_width_range"]
    low_b, high_b = widths[plate][b]["padded_width_range"]
    return Q(low_a, high_b), Q(high_a, low_b)


def analyze(pdf):
    rows = parse_table(pdf)
    by_location = {(row["page"], row["row"]): row for row in rows}
    cycles = closure(rows, False)
    assert cycles == closure(rows, True) == [{
        "plate": 26, "dimensional_pair": "x3:x2",
        "printed_ratio": "6/23", "implied_ratio": "5/14", "closure_factor": "115/84",
    }]
    assert SQRT2_LO**2 < 2 < SQRT2_HI**2
    assert SQRT5_LO**2 < 5 < SQRT5_HI**2

    for key in [(7, 7), (8, 21)]:
        row = by_location[key]
        assert row["source_expression"] == "1:√5" and row["ratio"] == Q(4, 5)
    assert 1 / SQRT5_LO < Q(1, 2) < Q(4, 5)

    for loc, value in [(10, "1:(1+2√2)/√2"), (11, "√2:1"), (12, "1:(1+2√2)")]:
        assert by_location[8, loc]["source_expression"] == value
    exact_lower = (4 - SQRT2_HI) / 7
    exact_upper = (4 - SQRT2_LO) / 7
    closed = Q(7, 5) * Q(6, 23)
    assert closed < exact_lower <= exact_upper < Q(1, 2)
    ratio = Q(115, 84)
    assert Q(1110383, 10**6)**3 < ratio < Q(1110384, 10**6)**3

    widths = measured_widths(pdf)
    raster26 = raster_range(widths, 26, "x1", "x2")
    raster33 = raster_range(widths, 33, "x1", "x4")
    assert raster26[0] < closed < exact_lower < exact_upper < raster26[1] < Q(1, 2)
    assert raster33[0] < 1 / SQRT5_HI < 1 / SQRT5_LO < raster33[1] < Q(4, 5)
    other26 = {pair: raster_range(widths, 26, *pair.split(":")) for pair in ("x1:x3", "x3:x2")}
    assert other26["x1:x3"][0] < Q(7, 5) < other26["x1:x3"][1]
    assert other26["x3:x2"][0] < Q(6, 23) < other26["x3:x2"][1]

    def show_row(loc):
        row = by_location[loc]
        return {**row, "ratio": str(row["ratio"])}

    return {
        "source_sha256": SOURCE_HASH,
        "rows": len(rows),
        "conversion_rows": sum(row["converted"] is not None for row in rows),
        "independent_dimension_cycles": cycles,
        "plate26_forced_ratio_if_two_printed_conversions_preserved": str(closed),
        "plate26_minimum_common_multiplicative_error_cubed": str(ratio),
        "plate26_minimum_common_multiplicative_error_enclosure": ["1.110383", "1.110384"],
        "plate26_x1_over_x2_from_schematic": [str(value) for value in raster26],
        "plate26_other_pairs_from_schematic": {
            pair: [str(value) for value in bounds] for pair, bounds in other26.items()
        },
        "plate33_x1_over_x4_from_schematic": [str(value) for value in raster33],
        "schematic_widths_by_plate": widths,
        "grayscale_thresholds": THRESHOLDS,
        "selected_source_rows": [show_row(loc) for loc in [(7, 7), (8, 10), (8, 11), (8, 12), (8, 21)]],
    }


def main():
    from pypdf import PdfReader

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source_pdf", type=Path)
    args = parser.parse_args()
    assert hashlib.sha256(args.source_pdf.read_bytes()).hexdigest() == SOURCE_HASH
    print(json.dumps(analyze(PdfReader(args.source_pdf)), indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
