"""Read Figure 4c paths and fit the deposited curves to the measured horizontal scale."""

from pathlib import Path
import numpy as np
import pymupdf
from scipy.optimize import minimize_scalar


# Labels in reading order on the published page. The ink curve has no workbook column.
CURVES = (
    "CKGM F 6426",
    "NHMUK PICC651A",
    "Loligo vulgaris sclera",
    "Loligo vulgaris RPL",
    "FOBU17591",
    "NHMD 199838",
    "Petromyzon marinus",
    "fossil squid ink",
    "Cu foil standard",
)
ARROWS = (
    "CKGM F 6426",
    "NHMUK PICC651A",
    "Loligo vulgaris sclera",
    "Loligo vulgaris RPL",
)


def points(path):
    """Evaluate each printed cubic Bézier segment and retain all straight segment endpoints."""
    result = [np.array(path["items"][0][1])]
    for item in path["items"]:
        if item[0] == "l":
            result.append(np.array(item[2]))
        elif item[0] == "c":
            p0, p1, p2, p3 = map(np.array, item[1:])
            t = np.linspace(0, 1, 33)[1:, None]
            result.extend(
                (1 - t) ** 3 * p0
                + 3 * t * (1 - t) ** 2 * p1
                + 3 * t**2 * (1 - t) * p2
                + t**3 * p3
            )
        else:
            raise ValueError(f"Unexpected curve command {item[0]}")
    result = np.asarray(result)
    assert np.min(np.diff(result[:, 0])) > -0.02
    return result


def panel(pdf, edition):
    with pymupdf.open(pdf) as doc:
        page = doc[5]
        drawing = page.get_drawings()
        text = page.get_text("text")
    # The two released PDFs render the same page at different output scales.
    factor = 1 if edition == "author" else 0.941
    ticks = []
    triangles = []
    spectra = []
    reference = None
    for d in drawing:
        rect = d["rect"]
        x, y, xx, yy = np.array(tuple(rect)) / factor
        w, h = xx - x, yy - y
        if (
            250 < x < 385
            and 489 < yy < 491
            and w < 0.14
            and 2.0 < h < 2.35
            and len(d["items"]) == 1
        ):
            ticks.append(rect.x0)
        if (
            250 < x < 290
            and 245 < y < 345
            and 6.2 < w < 6.9
            and 7.2 < h < 8.1
            and len(d["items"]) == 3
        ):
            if all(item[0] == "l" for item in d["items"]):
                vertices = np.array([item[j] for item in d["items"] for j in (1, 2)])
                tip = vertices[np.argmax(vertices[:, 1])]
                if abs(tip[0] - (rect.x0 + rect.x1) / 2) < 0.1:
                    triangles.append((tip[1], tip[0], rect.x0, rect.x1))
        if 280 < x < 290 and w < 0.14 and 190 < h < 220 and 265 < y < 280:
            reference = rect.x0
        if (
            d["type"] == "s"
            and 242 < x < 260
            and 245 < y < 485
            and 110 < w < 132
            and len(d["items"]) > 30
        ):
            spectra.append((d["items"][0][1].y, d))
    assert len(ticks) == 4 and len(triangles) == 4 and reference is not None, (
        edition,
        ticks,
        len(triangles),
        reference,
    )
    values = np.array([8980, 9000, 9020, 9040])
    if edition == "author":
        assert all(str(v) in text for v in values)
        assert "8994.38" in text and "8987.8" in text and "8990.2" in text
    scale, intercept = np.polyfit(sorted(ticks), values, 1)
    energy = lambda xs: np.asarray(xs) * scale + intercept
    arrows = {}
    for name, (_, tip, left, right) in zip(ARROWS, sorted(triangles), strict=True):
        arrows[name] = {
            "tip_eV": float(energy(tip)),
            "left_eV": float(energy(left)),
            "right_eV": float(energy(right)),
        }
    plots = {}
    # The OSTI version outlines text and converts most spectra to filled paths.
    # Both editions independently retain tick and triangle geometry.
    if edition == "author":
        for name, (_, d) in zip(
            CURVES, sorted(spectra, key=lambda p: p[0]), strict=True
        ):
            curve = points(d)
            plots[name] = (energy(curve[:, 0]), -curve[:, 1])
    return dict(
        tick_labels_eV=values.tolist(),
        tick_x_points=sorted(ticks),
        max_tick_fit_residual_eV=float(np.max(abs(energy(sorted(ticks)) - values))),
        dashed_reference_eV=float(energy(reference)),
        arrows=arrows,
    ), plots


def fit_curve(figure, source_energy, source_signal, declared):
    grid = np.arange(8968.0, 9035.0, 0.1)
    x, y = figure
    assert min(grid) >= min(x) and max(grid) <= max(x)
    drawn = np.interp(grid, x, y)
    drawn = drawn - drawn.mean()

    def discrepancy(shift):
        z = np.interp(grid - shift, source_energy, source_signal)
        z -= z.mean()
        amplitude = max(0, float(z @ drawn / (z @ z)))
        return float(np.sqrt(np.mean((amplitude * z - drawn) ** 2)) / np.ptp(drawn))

    offsets = np.linspace(-8, 8, 161)
    best = offsets[np.argmin([discrepancy(s) for s in offsets])]
    optimum = minimize_scalar(
        discrepancy,
        bounds=(best - 0.11, best + 0.11),
        method="bounded",
        options={"xatol": 1e-10},
    )
    return dict(
        archived_shift_eV=float(declared),
        graphic_fit_shift_eV=float(optimum.x),
        graphic_minus_archived_eV=float(optimum.x - declared),
        range_normalized_RMSE_at_zero=discrepancy(0),
        range_normalized_RMSE_at_archived_shift=discrepancy(declared),
        range_normalized_RMSE_at_best_shift=float(optimum.fun),
    )


def analyze(pdfs, energy, signals, shifts):
    all_panels = {}
    fits = {}
    for edition, path in pdfs.items():
        geometry, plots = panel(path, edition)
        all_panels[edition] = geometry
        if plots:
            for name, trace in plots.items():
                if name in signals:
                    fits[name] = fit_curve(trace, energy, signals[name], shifts[name])
    assert len(fits) == 8
    arrow = all_panels["author"]["arrows"][ARROWS[0]]
    rb = all_panels["osti"]["arrows"][ARROWS[0]]
    assert max(abs(rb[k] - arrow[k]) for k in arrow) < 0.08
    assert (
        arrow["right_eV"] < 8987.8
        and max(abs(f["graphic_minus_archived_eV"]) for f in fits.values()) < 0.18
    )
    raw = signals[ARROWS[0]]
    cal = energy + shifts[ARROWS[0]]
    sel = (cal >= 8990.2) & (cal <= 9000.0)
    m = np.argmax(raw[sel])
    return dict(
        figures=all_panels,
        curve_registration=fits,
        text_feature_interval_eV=[8987.8, 8990.2],
        published_main_peak_eV=8994.38,
        target_near_edge_max_eV=float(cal[sel][m]),
        target_workbook_energy_before_shift_eV=float(energy[sel][m]),
        gap_text_start_minus_triangle_tip_eV=8987.8 - arrow["tip_eV"],
        gap_text_start_minus_rightmost_triangle_edge_eV=8987.8 - arrow["right_eV"],
    )
