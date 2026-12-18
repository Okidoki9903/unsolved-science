"""Recover chart coordinates and audit glucose-disagreement bounds in twelve visits."""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction
import hashlib
from itertools import combinations
import json
from pathlib import Path
import re
from statistics import mean
import sys

import numpy as np
import pymupdf

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "openhumans"))
from audit import edges_within, nearest_assignment


DIGEST = "062a1c4138212e51304e4bf706c27c6e0e426b85d5f00818b1a97e7ca641c9fa"
DEVICES = ("Navigator", "Seven Plus", "Guardian")
GRID = 13_344                     # vector abscissa steps in 48 labeled hours
DURATION = 48 * 3600
LABELS = (50, 70, 120, 180, 250)
PANEL_PAIRS = tuple(combinations(DEVICES, 2))


def axes(page, paths):
    times, glucose = set(), set()
    for path in paths:
        rgb, rect = path["color"], path["rect"]
        if not rgb or max(rgb) > 0.22 or len(path["items"]) != 1:
            continue
        if rect.width == 0 and 2.59 < rect.height < 2.72 and rect.y0 > 300:
            times.add(rect.x0)
        if rect.height == 0 and 2.59 < rect.width < 2.72 and rect.x1 < 52:
            glucose.add(rect.y0)
    hours, levels = sorted(times), sorted(glucose, reverse=True)
    words = page.get_text("words")
    assert [int(w[4]) for w in words[:5]] == list(LABELS)
    assert len(hours) == 49 and len(levels) == 5
    assert all(w[1] < y < w[3] for w, y in zip(words[:5], levels))
    clock_labels = [w[4] for w in words if re.fullmatch(r"\d{1,2}:00", w[4])]
    assert clock_labels[:17] == [f"{(18+3*i)%24}:00" for i in range(17)]
    assert max(abs(np.array(hours) - np.linspace(hours[0], hours[-1], 49))) < 0.002
    slope, offset = np.polyfit(LABELS, levels, 1)
    assert max(abs((levels - offset) / slope - LABELS)) < 0.13
    return hours[0], hours[-1], slope, offset


def marked_device(path):
    rgb, rect, items = path["color"], path["rect"], path["items"]
    if not rgb:
        return None
    if max(rgb) < 0.22 and [i[0] for i in items] == ["c"] * 4 and 1.85 < rect.width < 2:
        return "Navigator"
    if len(items) != 1:
        return None
    if rgb[2] > 0.5 and rgb[0] < 0.3 and rect.height == 0 and 2.84 < rect.width < 2.92:
        return "Seven Plus"
    if rgb[1] > 0.5 and rgb[0] < 0.2 and items[0][0] == "re" and 1.48 < rect.width < 1.56:
        return "Guardian"
    return None


def read_panel(page):
    paths = page.get_drawings()
    x0, x48, slope, offset = axes(page, paths)
    marks = {device: [] for device in DEVICES}
    for path in paths:
        name = marked_device(path)
        if name:
            r = path["rect"]
            marks[name].append(((r.x0 + r.x1) / 2, (r.y0 + r.y1) / 2))

    streams, fractions, qc = {}, {}, {}
    text = page.get_text()
    for name, coords in marks.items():
        legend = re.search(re.escape(name) + r"\s*\(N\s*=\s*(\d+).*?(\d+)±(\d+)\s+mg/dl,"
                           r"\s*\[\s*(\d+),\s*(\d+)\]", text)
        assert legend, (name, text[:800])
        printed, printed_mean, _, low, high = map(int, legend.groups())
        # Each last symbol is the swatch next to this device's printed legend.
        key_x, key_y = coords.pop()
        assert any(0 < label.x0 - key_x < 12 and label.y0 - 1 <= key_y <= label.y1 + 1
                   for label in page.search_for(name))
        raw = defaultdict(list)
        x_errors, y_errors = [], []
        for x, y in coords:
            cell = (x-x0) * GRID / (x48-x0)
            value = (y-offset) / slope
            tick = round(cell)
            x_errors.append(abs(cell-tick))
            y_errors.append(abs(value-round(value)))
            raw[tick].append(float(value))
        assert max(x_errors) < 0.025 and max(y_errors) < 0.15
        assert min(raw) >= -24 and max(raw) <= GRID + 24
        integers, unrounded = {}, {}
        duplicated = conflicts = 0
        for tick, values in sorted(raw.items()):
            rounded = {round(v) for v in values}
            if len(rounded) > 1:
                conflicts += len(values)
                continue
            integers[tick] = rounded.pop()
            unrounded[tick] = mean(values)
            duplicated += len(values) - 1
        streams[name], fractions[name] = integers, unrounded
        qc[name] = {
            "plotted_marks": len(coords), "legend_n": printed,
            "nominal_window_marks": sum(len(values) for tick, values in raw.items() if 0 <= tick <= GRID),
            "identical_duplicates": duplicated, "conflicting_records": conflicts,
            "legend_range_mg_dl": [low, high], "plot_range_mg_dl": [min(integers.values()), max(integers.values())],
            "legend_mean_mg_dl": printed_mean, "plot_mean_mg_dl": round(mean(integers.values()), 4),
            "max_grid_residual_cells": round(max(x_errors), 5),
            "max_glucose_rounding_mg_dl": round(max(y_errors), 5),
        }
    subject = re.search(r"CGM glucose & BG \(Subject #(\d+)", text).group(1)
    return subject, streams, fractions, qc


def chart_digest(streams):
    canonical = [[name, sorted(streams[name].items())] for name in DEVICES]
    return hashlib.sha256(json.dumps(canonical, separators=(",", ":")).encode()).hexdigest()


def costs(left, right):
    return (sum(abs(x-y) for x, y in zip(left, right)),
            sum(abs(x-y) for x, y in zip(sorted(left), sorted(right))))


def compare(streams, unrounded, radius, clock_window):
    result = {}
    for a, b in PANEL_PAIRS:
        x, y = streams[a], streams[b]
        if clock_window:
            x = {t: g for t, g in x.items() if 0 <= t <= GRID}
            y = {t: g for t, g in y.items() if 0 <= t <= GRID}
        edges = edges_within(x, y, radius)
        # When every candidate is ordered and compatible, the maximum set is unique.
        if all(t < v and u < w for (t, u), (v, w) in zip(edges, edges[1:])):
            selected, ways = edges, 1
        else:
            selected, ways = nearest_assignment(edges)
        left = [x[t] for t, _ in selected]
        right = [y[u] for _, u in selected]
        observed, minimum = costs(left, right)
        obs_float, min_float = costs([unrounded[a][t] for t, _ in selected],
                                     [unrounded[b][u] for _, u in selected])
        result[a + " / " + b] = {
            "n": len(selected), "candidate_edges": len(edges), "timing_optima": ways,
            "time_gap_sum_cells": sum(abs(t-u) for t, u in selected),
            "original_sum_mg_dl": observed, "minimum_sum_mg_dl": minimum,
            "unrounded_original_sum_mg_dl": round(obs_float, 5),
            "unrounded_minimum_sum_mg_dl": round(min_float, 5),
        }
    return result


def summary(cells):
    valid = [v for v in cells if v["n"]]
    if not valid:
        return {"nonempty_cells": 0, "pairs": 0}
    count = sum(v["n"] for v in valid)
    def avg(k):
        return mean(Fraction(v[k], v["n"]) for v in valid)
    observed, minimum = avg("original_sum_mg_dl"), avg("minimum_sum_mg_dl")
    floating = [mean(v[key]/v["n"] for v in valid) for key in
                ("unrounded_original_sum_mg_dl", "unrounded_minimum_sum_mg_dl")]
    return {"nonempty_cells": len(valid), "pairs": count,
            "original_mad_mg_dl": round(float(observed), 6),
            "minimum_mad_mg_dl": round(float(minimum), 6),
            "fraction_retained": round(float(minimum/observed), 8) if observed else None,
            "unrounded_fraction_retained": round(floating[1]/floating[0], 8) if floating[0] else None}


def main(pdf):
    if hashlib.sha256(pdf.read_bytes()).hexdigest() != DIGEST:
        raise ValueError("Source PDF differs from the pinned authors' release")
    subjects, panels, source = [], [], {}
    with pymupdf.open(pdf) as doc:
        for i, page in enumerate(doc.pages(10, 22), start=1):
            subject, streams, unrounded, counts = read_panel(page)
            subjects.append(subject)
            panels.append((streams, unrounded))
            source[str(i)] = {"anonymous_participant": subjects.index(subject) + 1,
                              "coordinate_sha256": chart_digest(streams), "streams": counts}
    assert len(Counter(subjects)) == 6 and set(Counter(subjects).values()) == {2}
    scenarios = {str(s) + "s": (s*GRID//DURATION, False) for s in (60, 120, 150, 300)}
    scenarios.update({"120s_minus_one_cell": (8, False), "120s_plus_one_cell": (10, False),
                      "120s_clock_window": (9, True)})
    results = {}
    for name, (radius, window) in scenarios.items():
        cells = {str(i): compare(*p, radius, window) for i, p in enumerate(panels, 1)}
        keys = tuple(cells["1"])
        complete = [visit for visit, rows in cells.items() if all(v["n"] for v in rows.values())]
        results[name] = {"max_separation_cells": radius, "complete_visits": complete,
                         "equal_complete_visits": summary([c for v in complete for c in cells[v].values()]),
                         "all_observed_cells": summary([c for row in cells.values() for c in row.values()]),
                         "by_device_pair": {k: summary([v[k] for v in cells.values()]) for k in keys},
                         "by_figure": cells}
    return {"pdf_sha256": DIGEST, "duration_seconds": DURATION, "grid_cells": GRID,
            "primary": "120s, equal complete visits", "source": source, "results": results}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pdf", type=Path)
    print(json.dumps(main(parser.parse_args().pdf), indent=2, sort_keys=True))
