"""Reconstruct Figure 2 and audit the JuMBO 24 motion fits with Python 3."""

import argparse
import hashlib
import json
import math
import re
import tarfile
from io import BytesIO


RA_SCALE = 15_000 * math.cos(math.radians(5 + 23 / 60 + 39.73 / 3600))
DEC_SCALE = (669.12 - 318.96) / 100  # PDF points per mas
RA_PDF_SCALE = (669.12 - 441.60) / 0.004  # PDF points per second of time
VELOCITY_SCALE = 4.74047 * 388 / 1000
PLOT_FILES = {
    "RAJuMBO24.pdf": "fcbd6ed4a4b4acebfd4cf4c851e757764bba44fff83523c39c648c1772c3e9fb",
    "DECJuMBO24.pdf": "581cf9162f97520a23b8392b73a712173fef310d1d7e57963fc5eeb7b6ac1a89",
}
# PDF points (time x, center y, top y, bottom y), ordered by epoch.
RA = (
    (188.64, 447.12, 481.44, 413.04), (280.32, 396, 452.88, 339.12),
    (319.44, 469.92, 566.64, 373.20), (415.92, 435.84, 526.80, 344.88),
    (469.68, 486.96, 543.84, 430.08), (474.24, 486.96, 521.28, 452.88),
)
DEC = (
    (188.64, 389.04, 431.04, 347.04), (280.32, 389.04, 466.08, 312),
    (319.44, 399.60, 483.60, 315.60), (415.92, 501.12, 560.64, 441.60),
    (469.68, 399.60, 431.04, 368.16), (474.24, 424.08, 448.56, 399.60),
)
# Year, RA seconds, positive magnitude of declination arcseconds, and errors.
TABLE = (
    (2012.762, 19.5061, 39.730, 0.0006, 0.012, 6.1),
    (2018.359, 19.5065, 39.727, 0.0017, 0.024, 10),
    (2022.501, 19.5059, 39.698, 0.0016, 0.017, 6.1),
    (2024.806, 19.5068, 39.727, 0.0010, 0.009, 10),
    (2025.000, 19.5068, 39.720, 0.0006, 0.007, 10),
)


def verify_source(archive):
    """Recover vector marks and bars from the pinned arXiv v1 source."""
    from pypdf import PdfReader

    number = r"(\d+(?:\.\d+)?)"
    with tarfile.open(archive, "r:*") as source:
        for (name, digest), expected in zip(PLOT_FILES.items(), (RA, DEC)):
            pdf = source.extractfile(name).read()
            assert hashlib.sha256(pdf).hexdigest() == digest
            stream = PdfReader(BytesIO(pdf)).pages[0].get_contents().get_data()
            stream = " ".join(stream.decode("ascii").split())
            marks = re.findall(rf"{number} {number} m S (?:/Cs1 cs 0 0 0 sc )?\d", stream)
            centers = set(map(lambda xy: (float(xy[0]), float(xy[1])), marks))
            bars = {}
            for x, y, x_end, y_end in re.findall(f"{number} {number} m {number} {number} l", stream):
                key = float(x), float(y)
                if key in centers and x == x_end:
                    bars.setdefault(key, set()).add(float(y_end))
            extracted = tuple((x, y, max(ends), min(ends))
                              for (x, y), ends in sorted(bars.items()) if len(ends) == 2)
            assert extracted == expected, (name, extracted)


def reconstruct():
    rows = []
    for (x, y, top, bottom), (dx, dy, dtop, dbottom) in zip(RA, DEC):
        assert x == dx
        rows.append((
            2010 + (x - 124.32) * 15 / (474.24 - 124.32),
            19.506 + (y - 441.60) / RA_PDF_SCALE,
            39.65 + (669.12 - dy) / DEC_SCALE / 1000,
            (top - bottom) / (2 * RA_PDF_SCALE),
            (dtop - dbottom) / (2 * DEC_SCALE * 1000),
        ))
    for plot, table in zip(rows[:1] + rows[2:], TABLE):
        for actual, expected, tolerance in zip(
            plot, table, (0.007, 0.000004, 0.00004, 0.000002, 0.00003)
        ):
            assert abs(actual - expected) <= tolerance
    return rows


def fit(rows, axis, floor, separate_bands=False):
    scale = RA_SCALE if axis == 1 else -1000
    origin = 19.506 if axis == 1 else 39.73
    weights = [1 / ((row[axis + 2] * scale) ** 2 + floor ** 2) for row in rows]
    times = [row[0] - 2020 for row in rows]
    positions = [(row[axis] - origin) * scale for row in rows]
    bands = [row[5] if separate_bands else 0 for row in rows]
    means = {}
    for band in sorted(set(bands)):
        indices = [i for i, label in enumerate(bands) if label == band]
        weight = sum(weights[i] for i in indices)
        means[band] = tuple(sum(weights[i] * v[i] for i in indices) / weight
                            for v in (times, positions)) + (weight,)
    dt = [t - means[b][0] for t, b in zip(times, bands)]
    dy = [y - means[b][1] for y, b in zip(positions, bands)]
    denominator = sum(w * t * t for w, t in zip(weights, dt))
    influence = [w * t / denominator for w, t in zip(weights, dt)]
    motion = sum(h * y for h, y in zip(influence, positions))
    assert math.isclose(sum(influence), 0, abs_tol=1e-14)
    assert math.isclose(sum(h * t for h, t in zip(influence, times)), 1)
    result = {
        "motion": motion, "standard_error": denominator ** -0.5,
        "chi_squared": sum(w * (y - motion * t) ** 2 for w, y, t in zip(weights, dy, dt)),
        "slope_influence_per_year": influence,
        "maximum_bias_per_mas_of_projected_separation": sum(map(abs, influence)) / 2,
    }
    if separate_bands:
        low, high = means[6.1], means[10]
        dt_band = high[0] - low[0]
        result["high_minus_low_at_same_epoch"] = high[1] - low[1] - motion * dt_band
        result["band_offset_standard_error"] = math.sqrt(1 / low[2] + 1 / high[2]
                                                         + dt_band ** 2 / denominator)
    return result


def joint_speed_limit(center, errors):
    """Maximize speed over the joint 95% Gaussian error ellipse."""
    axes = [math.sqrt(-2 * math.log(0.05)) * s for s in errors]
    lower = max(a * a for a in axes)
    upper = lower + math.hypot(*(a * c for a, c in zip(axes, center)))
    for _ in range(64):
        middle = (lower + upper) / 2
        projected = [a * c / (middle - a * a) for a, c in zip(axes, center)]
        if math.hypot(*projected) > 1:
            lower = middle
        else:
            upper = middle
    assert math.isclose(math.hypot(*projected), 1, abs_tol=1e-12)
    return VELOCITY_SCALE * math.hypot(*(c + a * z for c, a, z in zip(center, axes, projected)))


def summarize(rows, floor, separate_bands=False):
    east, north = (fit(rows, axis, floor, separate_bands) for axis in (1, 2))
    relative = [east["motion"] - 1.07, north["motion"] + 0.84]
    relative_errors = [math.hypot(east["standard_error"], 0.09),
                       math.hypot(north["standard_error"], 0.16)]
    return {"east": east, "north": north, "motion_relative_to_ONC": relative,
            "relative_standard_errors": relative_errors,
            "maximum_ONC_speed_inside_joint_95pct_ellipse_km_s":
                joint_speed_limit(relative, relative_errors)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--arxiv-source", help="verify vectors from a local 2504.15519v1 source archive")
    args = parser.parse_args()
    if args.arxiv_source:
        verify_source(args.arxiv_source)
    plot = reconstruct()
    extra = plot[1]
    results = {
        "digitized_figure_rows": plot,
        "dashed_line_east_north_mas_per_year": [
            (492.24 - 434.64) / (18 * RA_PDF_SCALE) * RA_SCALE,
            (428.88 - 387.12) / (18 * DEC_SCALE),
        ],
        "three_2024_table_rows_10mas_floor": summarize(TABLE[:3], 10),
    }
    for floor in (0, 10):
        results[f"six_figure_rows_floor_{floor}"] = summarize(plot, floor)
        results[f"five_table_rows_floor_{floor}"] = summarize(TABLE, floor)
        results[f"five_table_rows_band_offsets_floor_{floor}"] = summarize(TABLE, floor, True)
        for band in (6.1, 10):
            augmented = TABLE[:1] + (extra + (band,),) + TABLE[1:]
            results[f"six_rows_extra_assumed_{band}GHz_floor_{floor}"] = summarize(augmented, floor, True)
    print(json.dumps(results, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
