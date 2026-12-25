#!/usr/bin/env python3
"""Read mode-marker centers from the three embedded arXiv PDF rasters."""
import argparse
import csv
from hashlib import sha256
import json
from pathlib import Path

import numpy as np
from pypdf import PdfReader

PDF_SHA256 = "60d3aea51cc94666955a79dc5b0b2384493f92d940464db3d2dc57c7028952b4"
PAGES = {2: 6, 9: 13, 15: 23}
COLORS = {
    0: (0, 0, 0),
    1: (255, 127, 14),
    2: (44, 160, 44),
    3: (214, 39, 40),
    4: (148, 103, 189),
    5: (140, 86, 75),
    6: (227, 119, 194),
    8: (188, 189, 34),
}


def runs(line):
    starts = np.flatnonzero(line & ~np.r_[False, line[:-1]])
    ends = np.flatnonzero(line & ~np.r_[line[1:], False])
    return (starts + ends) / 2


def calibration(rgb, fig):
    black = (rgb == 0).all(axis=2)
    left, right = (2088, 3552) if fig == 2 else (1744, 2966)
    y_ticks = runs(black[110:1700, right - 15]) + 110
    assert len(y_ticks) == 13
    y_map = dict(zip(range(14, 1, -1), y_ticks))
    x_ticks = runs(black[1703 if fig == 2 else 1705, left + 15:right - 15]) + left + 15
    if fig == 2:
        assert len(x_ticks) == 5
        x_labels = [-2, -1, 0, 1, 2]
    else:
        assert len(x_ticks) == 3
        x_labels = [-1, 1, 2]
    scale, zero = np.polyfit(x_labels, x_ticks, 1)
    assert max(abs(scale * np.array(x_labels) + zero - x_ticks)) < 0.6
    return left, right, y_map, scale, zero


def extract(rgb, modes, fig, wide=False):
    left, right, rows, scale, zero = calibration(rgb, fig)
    residuals = {}
    for mode in modes:
        wave = mode["wave"]
        m, order = int(mode["m"]), int(mode["l_minus_m"])
        y = round(rows[m])
        x_start = left + 36
        if fig == 2 and m <= 6:
            x_start = 2500
        elif fig != 2 and m >= 10:
            x_start = 2140
        # Dot markers are read in strips clear of horizontal whiskers.
        # Cross markers use their arms outside the central strip.
        lo, hi = (10, 20) if order in (1, 3, 5) else (4, 10)
        if wide:
            lo, hi = (12, 22) if order in (1, 3, 5) else (5, 12)
        x_end = right - 34
        upper = rgb[y - hi:y - lo + 1, x_start:x_end]
        lower = rgb[y + lo:y + hi + 1, x_start:x_end]
        mask = (np.concatenate([upper, lower]) == COLORS[order]).all(axis=2)
        pixels = np.flatnonzero(mask.any(axis=0))
        if mask.sum() < 18:
            continue
        width = int(pixels[-1] - pixels[0] + 1)
        if width > 62:
            raise ValueError(f"Figure {fig}, {wave} has ambiguous width {width}")
        center = (pixels[0] + pixels[-1]) / 2 + x_start
        residuals[wave] = (center - zero) / scale
    return residuals


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pdf", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    assert sha256(args.pdf.read_bytes()).hexdigest() == PDF_SHA256
    reader = PdfReader(args.pdf)
    with Path(__file__).with_name("modes.csv").open() as file:
        modes = list(csv.DictReader(file))
    values = {}
    for fig, page in PAGES.items():
        rgb = np.asarray(reader.pages[page - 1].images[0].image.convert("RGB"))
        values[fig] = extract(rgb, modes, fig)
        wider = extract(rgb, modes, fig, wide=True)
        assert set(values[fig]) == set(wider), (fig, set(values[fig]) ^ set(wider))
        assert max(abs(values[fig][key] - wider[key]) for key in wider) < 0.015

    result = []
    for row in modes:
        result.append({
            "wave": row["wave"], "m": int(row["m"]), "l_minus_m": int(row["l_minus_m"]),
            "mode": row["mode"], "fitted": bool(int(row["fitted"])),
            **{f"fig{fig}": round(values[fig][row["wave"]], 4)
               if row["wave"] in values[fig] else None for fig in PAGES}
        })
    rendered = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(rendered)
    else:
        print(rendered, end="")


if __name__ == "__main__":
    main()
