"""Sensitivity to individual isolated strains, using distinct measured well growth rates."""

from collections import defaultdict, Counter
import csv
from fractions import Fraction as F
from itertools import combinations, product
import json
import math

import numpy as np
from scipy.optimize import least_squares, minimize_scalar

from certificates import four_rule
from moments import Curve, test_balance
from traits import FILES, LOSS, levels, read_traits


def wells_by_strain(rows, column):
    by_strain = defaultdict(dict)
    for r in rows:
        key = r["species_name"], r["strain_number"]
        obs = (r[column], r["mu"])
        previous = by_strain[key].setdefault(r["well_plate"], obs)
        if obs != previous:
            raise ValueError("Conflicting data within one measured well")
    return by_strain


def fit_strain(wells):
    values = [
        (float(x), float(y))
        for x, y in wells.values()
        if y and y != "NA" and math.isfinite(float(y))
    ]
    x, y = np.array(values).T

    def residual(z):
        k, mu = np.exp(z)
        return mu * x / (k + x) - y

    def jacobian(z):
        k, mu = np.exp(z)
        fitted = mu * x / (k + x)
        return np.column_stack((-k * fitted / (k + x), fitted))

    start = [np.median(x) / 2, max(y)]
    fit = least_squares(
        residual,
        np.log(start),
        jac=jacobian,
        ftol=1e-14,
        xtol=1e-14,
        gtol=1e-14,
        max_nfev=1500,
    )
    if not fit.success:
        raise ValueError(fit.message)

    # A second fit eliminates the maximum-growth parameter analytically. Compare its
    # residual minimum on a broad log-concentration grid and at the two limiting shapes.
    def projected(k):
        h = x / (k + x)
        slope = np.dot(y, h) / np.dot(h, h)
        return float(np.sum((slope * h - y) ** 2))

    grid = np.linspace(np.log(min(x)) - 20, np.log(max(x)) + 20, 161)
    errors = [projected(np.exp(t)) for t in grid]
    best = int(np.argmin(errors))
    cut = grid[max(0, best - 1)], grid[min(len(grid) - 1, best + 1)]
    alt = minimize_scalar(lambda t: projected(np.exp(t)), bounds=cut, method="bounded")
    linear_slope = np.dot(x, y) / np.dot(x, x)
    alternative = min(alt.fun, projected(0), np.sum((linear_slope * x - y) ** 2))
    if abs(np.dot(fit.fun, fit.fun) - alternative) > 1e-9 * max(1, alternative):
        raise ValueError("Independent least-squares fits disagree")
    k, mu = np.exp(fit.x)
    if k < 1e-8:
        return F(0), F(f"{np.mean(y):.8f}"), len(values)
    if k > 1e8:
        raise ValueError(f"Unresolved large half-saturation estimate {k}")
    return F(f"{k:.8f}"), F(f"{mu:.8f}"), len(values)


def strain_sensitivity(fits, raw, out):
    fit_rows = []
    quadruples = []
    summary = {}
    for resource, (_, _, column) in FILES.items():
        curves = read_traits(fits, resource)
        u = levels(raw, resource)[-1]
        groups = wells_by_strain(raw[resource], column)
        by_name = defaultdict(list)
        interior = defaultdict(list)
        for (species, code), wells in sorted(groups.items()):
            k, mu, n = fit_strain(wells)
            c = Curve(f"{species} [{code}]", k, mu)
            by_name[species].append(c)
            if k > 0:
                interior[species].append(c)
            fit_rows.append(
                dict(
                    resource=resource,
                    species=species,
                    strain=code,
                    distinct_wells=len(wells),
                    included_wells=n,
                    k=float(k),
                    maximum_growth=float(mu),
                    fit_status="interior" if k > 0 else "boundary at zero",
                )
            )
        means = [
            Curve(
                c.name,
                sum(s.k for s in by_name[c.name]) / len(by_name[c.name]),
                sum(s.mu for s in by_name[c.name]) / len(by_name[c.name]),
            )
            for c in curves
        ]
        mean_compatible = [
            sum(
                test_balance(group, [LOSS] * n, F(0), u)[0]
                for group in combinations(means, n)
            )
            for n in range(1, len(means) + 1)
        ]
        # Only subsets with all proper subsets feasible can themselves be feasible.
        # Cache across communities which reuse one or more of the same measured strains.
        cache = {(): True}

        def possible(group):
            if group in cache:
                return cache[group]
            subsets_ok = all(possible(g) for g in combinations(group, len(group) - 1))
            cache[group] = (
                subsets_ok and test_balance(group, [LOSS] * len(group), F(0), u)[0]
            )
            return cache[group]

        maximum = Counter()
        for community in product(*(interior[c.name] for c in curves)):
            largest = 0
            for size in range(1, len(community) + 1):
                if not any(possible(g) for g in combinations(community, size)):
                    break
                largest = size
            maximum[largest] += 1
        resource_quads = []
        for species_set in combinations(curves, 4):
            for group in product(*(interior[c.name] for c in species_set)):
                if possible(group):
                    witness = four_rule(group, u)
                    resource_quads.append(dict(resource=resource, **witness))
        quadruples.extend(resource_quads)
        source_names = {
            "nitrogen": ("D. armatus", "P. boryanum", "S. linearis"),
            "light": ("P. boryanum", "C. microporum", "E. elegans"),
        }
        triple = None
        if resource in source_names:
            counts = Counter()
            for g in product(*(interior[name] for name in source_names[resource])):
                pair_ok = all(possible(p) for p in combinations(g, 2))
                joint = possible(g)
                counts["all_choices"] += 1
                counts["all_pairs_possible"] += int(pair_ok)
                counts["all_pairs_possible_but_triple_impossible"] += int(
                    pair_ok and not joint
                )
                counts["triple_possible"] += int(joint)
            triple = dict(counts)
        summary[resource] = dict(
            raw_timepoint_rows=len(raw[resource]),
            distinct_wells=sum(map(len, groups.values())),
            fitted_strains=len(groups),
            interior_strains=sum(map(len, interior.values())),
            means_of_refitted_strains_counts_by_subset_size=mean_compatible,
            available_one_strain_per_species_communities=sum(maximum.values()),
            maximum_compatible_species_histogram=dict(sorted(maximum.items())),
            focal_triple=triple,
            distinct_compatible_four_strain_groups=len(resource_quads),
        )
    with (out / "strain-fits.csv").open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(fit_rows[0]), lineterminator="\n")
        w.writeheader()
        w.writerows(fit_rows)
    (out / "strain-sensitivity.json").write_text(json.dumps(summary, indent=2) + "\n")
    (out / "four-strain-witnesses.json").write_text(
        json.dumps(quadruples, indent=2) + "\n"
    )
    return summary
