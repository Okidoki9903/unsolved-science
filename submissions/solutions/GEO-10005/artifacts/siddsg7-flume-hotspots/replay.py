"""Compare the embedded Kinoshita-flume maps of Fernández et al. (2019)."""
import argparse
import csv
import hashlib
import json
from collections import Counter
from fractions import Fraction
from itertools import groupby
from pathlib import Path

ROOT = Path(__file__).resolve().parent
RUNS = ("0.19", "0.27", "0.38", "0.46", "0.54", "0.72", "0.79")
BINS = 25
THRESHOLDS = (16, 18, 20, 22, 24)
OBJECTS = {
    9: (45, 48, 51, 54, 57, 60, 63),
    14: (45, 48, 51, 54, 57, 60, 63),
    15: (45, 48, 51, 54, 57, 60, 65),
}
SHA256 = {
    9: "35343327ff0ebeeb1319155853b60d46aa80f3f064c2c4cab863c66a44b1f3e4",
    14: "fbcf5c76c9331021bf45b9ac4b4b3546d442efb9bf4a3477be6e1723370c8250",
    15: "93b76a051337a9891a71e3d095a950e29f1fde7467f8e460617f665c3da66663",
}


def project(source_dir, output):
    import numpy as np
    from pypdf import PdfReader

    def load(fig):
        path = source_dir / f"fig{fig}.pdf"
        assert hashlib.sha256(path.read_bytes()).hexdigest() == SHA256[fig], path
        page = PdfReader(path).pages[0]
        images = {image.name: image.image.convert("RGBA") for image in page.images}
        bars = [image for image in images.values() if image.size == (42, 590)]
        assert len(bars) == 2 and bars[0].tobytes() == bars[1].tobytes()
        palette = [
            rgb for rgb, _ in groupby(bars[0].getpixel((21, y))[:3] for y in range(589, -1, -1))
        ]
        assert len(palette) == (3 if fig == 9 else BINS)
        return images, palette

    def decode(image, palette):
        assert image.size == (1296, 1944)
        lookup = np.full(1 << 24, -1, dtype=np.int8)
        histogram = image.getcolors()
        assert histogram is not None
        for _, (r, g, b, alpha) in histogram:
            if alpha == 0:
                continue
            assert alpha == 255
            distances = [(r - x)**2 + (g - y)**2 + (b - z)**2 for x, y, z in palette]
            minimum = min(distances)
            assert minimum <= 3 and distances.count(minimum) == 1
            lookup[(r << 16) + (g << 8) + b] = distances.index(minimum)
        rgba = np.asarray(image, dtype=np.uint32)
        inside = rgba[:, :, 3] == 255
        pixels = rgba[inside]
        keys = (pixels[:, 0] << 16) + (pixels[:, 1] << 8) + pixels[:, 2]
        values = lookup[keys]
        assert np.all(values >= 0)
        return inside, values

    tables = {fig: load(fig) for fig in OBJECTS}
    with output.open("w", newline="", encoding="utf-8") as stream:
        writer = csv.writer(stream, lineterminator="\n")
        writer.writerow(("cover_condition", "figure9_class", "figure14_bin", "figure15_bin", "pixels"))
        for index, run in enumerate(RUNS):
            layers = {}
            masks = {}
            for fig, (images, palette) in tables.items():
                key = f"x{OBJECTS[fig][index]}.png"
                masks[fig], layers[fig] = decode(images[key], palette)
            assert np.array_equal(masks[14], masks[15]) and np.array_equal(masks[14], masks[9]), run
            codes = (BINS**2 * layers[9].astype(np.int32)
                     + BINS * layers[14].astype(np.int32) + layers[15])
            for code, count in enumerate(np.bincount(codes, minlength=3 * BINS**2)):
                if count:
                    cls, pair = divmod(code, BINS**2)
                    cover_bin, strike_bin = divmod(pair, BINS)
                    writer.writerow((run, cls, cover_bin, strike_bin, int(count)))


def hotspot(table, threshold):
    count_x = sum(v for (_, x, _), v in table.items() if x >= threshold)
    count_y = sum(v for (_, _, y), v in table.items() if y >= threshold)
    both = sum(v for (_, x, y), v in table.items() if x >= threshold and y >= threshold)
    return {"figure14": count_x, "figure15": count_y, "both": both,
            "jaccard": str(Fraction(both, count_x + count_y - both))}


def equal_budget(table, threshold):
    """Exact attainable overlap bounds over arbitrary ties in Figure 14."""
    budget = sum(v for (_, _, y), v in table.items() if y >= threshold)
    remaining = budget
    minimum = maximum = 0
    for x in range(BINS - 1, -1, -1):
        in_bin = sum(v for (_, bx, _), v in table.items() if bx == x)
        target = sum(v for (_, bx, y), v in table.items() if bx == x and y >= threshold)
        selected = min(remaining, in_bin)
        minimum += max(0, selected - (in_bin - target))
        maximum += min(selected, target)
        remaining -= selected
        if not remaining:
            return {"budget": budget, "figure14_cutoff_bin": x,
                    "min_recalled_pixels": minimum, "max_recalled_pixels": maximum}
    raise AssertionError("target cannot exceed channel pixel count")


def replay(input_file):
    counts = {run: Counter() for run in RUNS}
    with input_file.open(newline="", encoding="utf-8") as stream:
        for run, cls, x, y, count in list(csv.reader(stream))[1:]:
            key = tuple(map(int, (cls, x, y)))
            assert key not in counts[run] and 0 <= key[0] <= 2
            assert all(0 <= bin_id < BINS for bin_id in key[1:]) and int(count) > 0
            counts[run][key] = int(count)

    result = {}
    for run, table in counts.items():
        result[run] = {
            "channel_pixels": sum(table.values()),
            "hotspots_by_minimum_color_bin": {str(t): hotspot(table, t) for t in THRESHOLDS},
            "equal_budget_by_minimum_color_bin": {
                str(t): equal_budget(table, t) for t in THRESHOLDS
            },
            "positive_figure15_pixels_by_figure9_class": [
                sum(v for (cls, _, y), v in table.items() if cls == klass and y > 0)
                for klass in range(3)
            ],
            "figure15_bin_20_hotspots_by_figure9_class": [
                sum(v for (cls, _, y), v in table.items() if cls == klass and y >= 20)
                for klass in range(3)
            ],
        }
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project-from-pdf", type=Path, metavar="DIRECTORY")
    parser.add_argument("--projection", type=Path, default=ROOT / "map_counts.csv")
    args = parser.parse_args()
    if args.project_from_pdf:
        project(args.project_from_pdf, args.projection)
    print(json.dumps(replay(args.projection), indent=2))


if __name__ == "__main__":
    main()
