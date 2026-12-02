"""Sharp minimax location error with bounded uncertainty in horizontal and vertical field."""

from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
import math
import numpy as np
from source import geo_distances


def cue_radius_sq(a, b, c=None):
    def d2(a, b):
        return (a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2

    ab = d2(a, b)
    if c is None:
        return ab, 4
    bc = d2(b, c)
    ac = d2(a, c)
    largest = max(ab, bc, ac)
    if largest * 2 >= ab + bc + ac:
        return largest, 4
    cross = (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])
    return ab * bc * ac, 4 * cross * cross


def cap_solver(points):
    @lru_cache(None)
    def cap(ids):
        xyz = points[list(ids)]
        if len(ids) == 1:
            return 0.0, xyz[0]
        centers = [v + w for v, w in combinations(xyz, 2)]
        if len(ids) == 3:
            center = np.cross(xyz[1] - xyz[0], xyz[2] - xyz[0])
            if np.linalg.norm(center) > 1e-16:
                centers.append(center if center @ xyz[0] > 0 else -center)
        candidates = [v / np.linalg.norm(v) for v in centers]
        radius, idx = min(
            (float(np.max(geo_distances(c, xyz))), j) for j, c in enumerate(candidates)
        )
        return radius, candidates[idx]

    return cap


def threshold_table(rows, known_year):
    """Minimum squared cue tolerance for a potentially ambiguous pair or triple of sites."""
    groups = defaultdict(list)
    for r in rows:
        groups[r["year"] if known_year else 0].append(r)
    minimum = {}

    def record(ids, n, d, witness):
        old = minimum.get(ids)
        if old is None or n * old[1] < old[0] * d:
            minimum[ids] = (n, d, witness)

    for group in groups.values():
        # Site-major order avoids sorting inside the triplet loop.
        data = sorted(
            ((r["index"], (r["H"], r["Z"]), r["source_row"]) for r in group),
            key=lambda v: v[0],
        )
        for j, (a, za, ra) in enumerate(data):
            for k in range(j + 1, len(data)):
                b, zb, rb = data[k]
                if a == b:
                    continue
                n, d = cue_radius_sq(za, zb)
                record((a, b), n, d, (ra, rb))
                for c, zc, rc in data[k + 1 :]:
                    if b == c:
                        continue
                    n, d = cue_radius_sq(za, zb, zc)
                    record((a, b, c), n, d, (ra, rb, rc))
    return minimum


def frontier(rows, known_year, cap):
    records = threshold_table(rows, known_year)
    grouped = defaultdict(list)
    for ids, (n, d, w) in records.items():
        grouped[Fraction(n, d)].append((ids, w))
    steps = []
    best = 0.0
    for threshold, cases in sorted(grouped.items()):
        records_at_threshold = []
        for ids, w in cases:
            radius, _ = cap(ids)
            # Report the simplest geographically sufficient witness at a tie.
            records_at_threshold.append((radius, ids, w))
        peak = max(x[0] for x in records_at_threshold)
        if peak <= best + 1e-7:
            continue
        best = peak
        val, ids, w = min(
            (v for v in records_at_threshold if peak - v[0] < 1e-7),
            key=lambda v: (len(v[1]), v[1], v[2]),
        )
        steps.append(
            dict(
                threshold_squared_exact=str(threshold),
                threshold_nT=math.sqrt(threshold),
                minimax_error_km=val,
                site_indices=list(ids),
                source_rows=list(w),
            )
        )
    return steps


def at_tolerance(steps, eta):
    feasible = [
        s for s in steps if Fraction(s["threshold_squared_exact"]) <= Fraction(eta) ** 2
    ]
    return (
        feasible[-1]
        if feasible
        else dict(
            threshold_squared_exact="0",
            threshold_nT=0,
            minimax_error_km=0,
            site_indices=[],
            source_rows=[],
        )
    )


def strict_label_radius(rows, mode, geographic_heading):
    """Closest different labels in physical field space, optionally with absolute north as an extra cue."""
    best = (np.inf, None)

    def coords(r):
        if geographic_heading:
            d = np.radians(r["D"])
            return np.array([r["H"] * np.cos(d), r["H"] * np.sin(d), r["Z"]])
        return np.array([r["H"], r["Z"]])

    field = [coords(r) for r in rows]
    for i, j in combinations(range(len(rows)), 2):
        a, b = rows[i], rows[j]
        if a["index"] == b["index"] or (mode == "known" and a["year"] != b["year"]):
            continue
        d = float(np.linalg.norm(field[i] - field[j])) / 2
        if d < best[0]:
            best = (d, [a["source_row"], b["source_row"]])
    return dict(first_ambiguous_radius_nT=best[0], source_rows=best[1])
