"""Bound spectral rank correlations across all choices of one spectrum per LRD."""

import argparse
from dataclasses import dataclass
import hashlib
from itertools import combinations, product
import json
from math import isfinite
from pathlib import Path

from astropy.io import fits
import numpy as np

SOURCE_SHA256 = "8a319c5c4ba2700475247bf4a70e42baeb6d2e03b5a25365efd82808e52ed91c"
METRICS = ("OIII_5007_ew", "logLOIII_5007", "Ha_total_ew", "Balmer_dec_total")
DIAGNOSTICS = {metric: ((metric, 1),) for metric in METRICS}
DIAGNOSTICS["OIII_luminosity_minus_equivalent_width"] = (
    ("logLOIII_5007", 1), ("OIII_5007_ew", -1)
)


@dataclass(frozen=True)
class Observation:
    row: int
    ra: float
    dec: float
    z: float
    break_strength: float
    values: dict[str, float]


def string(value):
    return value.decode().strip() if isinstance(value, bytes) else str(value).strip()


def load(path):
    with path.open("rb") as raw:
        assert hashlib.file_digest(raw, "sha256").hexdigest() == SOURCE_SHA256
    with fits.open(path) as hdus:
        data = hdus[1].data
        assert len(data) == 181
        files = {string(row["file"]): i for i, row in enumerate(data)}
        assert len(files) == len(data)
        spectra = [
            Observation(i, float(row["ra"]), float(row["dec"]), float(row["zspec"]),
                        float(row["break_strength"][2]),
                        {name: float(row[name][2]) for name in METRICS})
            for i, row in enumerate(data)
        ]
        groups = []
        used = set()
        for i, row in enumerate(data):
            if not row["use_dG26"]:
                continue
            alternatives = {files[string(name)] for name in row["dup_filenames"]
                            if string(name) not in {"", "None"}}
            alternatives.discard(i)
            assert len(alternatives) == int(row["Ndup"])
            assert all(not data[k]["use_dG26"] for k in alternatives)
            group = [i, *sorted(alternatives)]
            assert not used.intersection(group)
            used.update(group)
            groups.append([spectra[k] for k in group])
        assert len(groups) == 146 and len(used) == 181
    return groups


def separation_arcsec(first, second):
    ra1, dec1, ra2, dec2 = np.deg2rad([first.ra, first.dec, second.ra, second.dec])
    hav = np.sin((dec1 - dec2) / 2)**2 + np.cos(dec1) * np.cos(dec2) * np.sin((ra1 - ra2) / 2)**2
    return float(np.rad2deg(2 * np.arcsin(np.sqrt(hav))) * 3600)


def sample(groups, diagnostic, same_pointing, stratified, positive_break):
    result = []
    strata = []
    for group in groups:
        primary = group[0]
        available = [
            obs for obs in group if isfinite(obs.break_strength)
            and all(isfinite(obs.values[metric]) for metric, _ in diagnostic)
            and (not positive_break or obs.break_strength > 0)
            and (not same_pointing or separation_arcsec(primary, obs) <= 0.5)
        ]
        if not available or available[0] != primary:
            continue
        result.append(available)
        strata.append(int(primary.z >= 4.5) + int(primary.z >= 6) if stratified else 0)
    return result, strata


def rank_comparison(first, second, diagnostic):
    x = first.break_strength - second.break_strength
    score = 0
    for metric, weight in diagnostic:
        xy = x * (first.values[metric] - second.values[metric])
        score += weight * (int(xy > 0) - int(xy < 0))
    return score


def pair_score(groups, strata, metric, chosen):
    return sum(
        rank_comparison(groups[i][chosen[i]], groups[j][chosen[j]], metric)
        for i, j in combinations(range(len(groups)), 2) if strata[i] == strata[j]
    )


def factor_objective(groups, strata, metric, sign):
    movable = [i for i, group in enumerate(groups) if len(group) > 1]
    fixed = [i for i, group in enumerate(groups) if len(group) == 1]
    unary_by_id = {
        i: tuple(
            sign * sum(rank_comparison(obs, groups[j][0], metric)
                       for j in fixed if strata[i] == strata[j])
            for obs in groups[i]
        )
        for i in movable
    }
    movable.sort(key=lambda i: max(unary_by_id[i]) - min(unary_by_id[i]), reverse=True)
    unary = tuple(unary_by_id[i] for i in movable)
    pair = {}
    constant = sign * sum(
        rank_comparison(groups[i][0], groups[j][0], metric)
        for i, j in combinations(fixed, 2) if strata[i] == strata[j]
    )
    for p, q in combinations(range(len(movable)), 2):
        i, j = movable[p], movable[q]
        pair[p, q] = tuple(
            tuple(sign * rank_comparison(a, b, metric) if strata[i] == strata[j] else 0
                  for b in groups[j])
            for a in groups[i]
        )
    return constant, movable, unary, pair


def exact_minimize(constant, unary, pair):
    count = len(unary)
    tail_bounds = [0] * (count + 1)
    for p in range(count - 1, -1, -1):
        tail_bounds[p] = tail_bounds[p + 1] + sum(
            min(min(row) for row in pair[p, q]) for q in range(p + 1, count)
        )
    best = constant + sum(costs[0] for costs in unary) + sum(m[0][0] for m in pair.values())
    best_options = (0,) * count
    nodes = 0

    def visit(p, assigned_cost, options, remaining_unary):
        nonlocal best, best_options, nodes
        nodes += 1
        lower = assigned_cost + sum(min(costs) for costs in remaining_unary) + tail_bounds[p]
        if lower >= best:
            return
        if p == count:
            best, best_options = assigned_cost, options
            return
        first = remaining_unary[0]
        for option in sorted(range(len(first)), key=first.__getitem__):
            updated = tuple(
                tuple(a + b for a, b in zip(costs, pair[p, q][option], strict=True))
                for q, costs in enumerate(remaining_unary[1:], start=p + 1)
            )
            visit(p + 1, assigned_cost + first[option], (*options, option), updated)

    visit(0, constant, (), unary)
    return best, best_options, nodes


def metric_envelope(groups, strata, metric):
    denominator = sum(strata[i] == strata[j] for i, j in combinations(range(len(groups)), 2))
    score = pair_score(groups, strata, metric, [0] * len(groups))
    output = {
        "objects": len(groups),
        "objects_with_multiple_eligible_spectra": sum(len(group) > 1 for group in groups),
        "pair_denominator": denominator,
        "published_choice_score": score,
        "published_choice_tau_a": score / denominator,
    }
    for label, sign in (("minimum", 1), ("maximum", -1)):
        constant, movable, unary, pair = factor_objective(groups, strata, metric, sign)
        best, options, nodes = exact_minimize(constant, unary, pair)
        chosen = [0] * len(groups)
        for i, j in zip(movable, options, strict=True):
            chosen[i] = j
        assert pair_score(groups, strata, metric, chosen) == sign * best
        if len(movable) <= 10:
            tested = min(
                constant + sum(unary[i][k] for i, k in enumerate(assignment))
                + sum(matrix[assignment[i]][assignment[j]] for (i, j), matrix in pair.items())
                for assignment in product(*(range(len(costs)) for costs in unary))
            )
            assert tested == best
        output[label] = {
            "score": sign * best,
            "tau_a": sign * best / denominator,
            "search_nodes": nodes,
            "row_replacements": {
                str(group[0].row): group[choice].row
                for group, choice in zip(groups, chosen, strict=True) if choice
            },
        }
    return output


def compute(path):
    groups = load(path)
    subsets = (
        ("all_released_spectra", False, False, False),
        ("within_redshift_bands", False, True, False),
        ("near_primary_sky_position", True, False, False),
        ("positive_break_medians", False, False, True),
    )
    data = {"source_sha256": SOURCE_SHA256, "subsets": {}}
    for subset, same_pointing, stratified, positive in subsets:
        data["subsets"][subset] = {}
        for label, diagnostic in DIAGNOSTICS.items():
            included, strata = sample(groups, diagnostic, same_pointing, stratified, positive)
            data["subsets"][subset][label] = metric_envelope(included, strata, diagnostic)
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("catalog", type=Path)
    parser.add_argument("--write", type=Path)
    args = parser.parse_args()
    data = compute(args.catalog)
    if args.write:
        args.write.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    else:
        expected = json.loads(Path(__file__).with_name("results.json").read_text(encoding="utf-8"))
        assert data == expected
        print("PASS: exact Kendall score endpoints and witness choices reproduced")


if __name__ == "__main__":
    main()
