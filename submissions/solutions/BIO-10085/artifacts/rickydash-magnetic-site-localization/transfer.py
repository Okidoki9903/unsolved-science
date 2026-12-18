"""Chronological nearest-template and regional-drift correction comparisons."""

from collections import defaultdict
import numpy as np
from source import geo_distances


def summarize(r):
    hits = np.array([a[0] for a in r], dtype=float)
    distances = np.array([a[1] for a in r])
    weights = np.array([a[2] for a in r])
    return dict(
        classifications=len(r),
        effective_correct=float(sum(hits)),
        site_accuracy=float(hits.mean()),
        area_weighted_accuracy=float(np.average(hits, weights=weights)),
        mean_geographic_error_km=float(distances.mean()),
        median_geographic_error_km=float(np.median(distances)),
    )


def transfer(rows, sites, points):
    n = len(sites)
    years = range(2004, 2019)
    allids = np.arange(n)
    field = np.empty((15, n, 2))
    area = np.empty((15, n))
    for r in rows:
        t = r["year"] - 2004
        i = r["index"]
        field[t, i] = [r["H"], r["Z"]]
        area[t, i] = r["hectares"]
    geo = np.array([geo_distances(p, points) for p in points])
    results = []
    examples = []
    for lag in [1, 3, 5, 10, 14]:
        pools = defaultdict(list)
        noise_margins = defaultdict(list)
        per_year = defaultdict(lambda: defaultdict(list))
        per_anchor = defaultdict(lambda: defaultdict(list))
        for late in years:
            early = late - lag
            if early < 2004:
                continue
            cur = field[late - 2004]
            ref = field[early - 2004]
            for test in allids[area[late - 2004] > 0]:
                weights = area[late - 2004, test]
                for anchor in [None, *allids]:
                    if test == anchor:
                        continue
                    idx = allids if anchor is None else allids[allids != anchor]
                    for corrected in [False] if anchor is None else [False, True]:
                        adjusted = (
                            cur[test]
                            if not corrected
                            else cur[test] - (cur[anchor] - ref[anchor])
                        )
                        distance = np.sum((ref[idx] - adjusted) ** 2, axis=1)
                        winners = idx[distance == distance.min()]
                        # Keep ties explicitly. Credit each tied template equally.
                        acc = float(np.mean(winners == test))
                        km = float(np.mean(geo[test, winners]))
                        rec = (acc, km, weights)
                        mode = (
                            "all_sites_frozen"
                            if anchor is None
                            else (
                                "reference_corrected" if corrected else "matched_frozen"
                            )
                        )
                        pools[mode].append(rec)
                        per_year[mode][late].append(rec)
                        other = idx[idx != test]
                        delta_distance = np.sum(
                            (ref[other] - adjusted) ** 2, axis=1
                        ) - np.sum((ref[test] - adjusted) ** 2)
                        margin = float(
                            np.min(
                                delta_distance
                                / (2 * np.linalg.norm(ref[other] - ref[test], axis=1))
                            )
                        )
                        # A perturbed current reference and an independently perturbed unknown
                        # field can move the corrected vector by twice the single-reading radius.
                        noise_margins[mode].append(margin / (2 if corrected else 1))
                        if anchor is not None:
                            per_anchor[int(anchor)][mode].append(rec)
                        if len(winners) > 1:
                            examples.append(
                                dict(
                                    early=early,
                                    late=late,
                                    test=int(test),
                                    anchor=None if anchor is None else int(anchor),
                                    mode=mode,
                                    possible=winners.tolist(),
                                )
                            )
        for mode, pool in pools.items():
            val = summarize(pool)
            margins = np.array(noise_margins[mode])
            val["within_year_accuracy"] = {
                str(y): summarize(rr)["site_accuracy"]
                for y, rr in per_year[mode].items()
            }
            val["smallest_signed_single_reading_margin_nT"] = float(margins.min())
            val["guaranteed_strict_classifications_at_radius_nT"] = {
                str(eta): int(np.sum(margins > eta)) for eta in [0, 1, 2, 5, 10, 20]
            }
            if mode != "all_sites_frozen":
                rr = [summarize(g[mode])["site_accuracy"] for g in per_anchor.values()]
                val["accuracy_range_across_reference_sites"] = [min(rr), max(rr)]
            results.append(dict(lag_years=lag, mode=mode, **val))
    return dict(results=results, ties=examples)
