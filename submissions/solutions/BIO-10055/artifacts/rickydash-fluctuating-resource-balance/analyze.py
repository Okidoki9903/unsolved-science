"""Reconstruct the common-resource feasibility analysis for all seven measured plankton species."""

import argparse
import csv
from fractions import Fraction as F
from itertools import combinations
import json
from pathlib import Path

from certificates import independent_subset_check, pair_witness, sharp_gap, triple_rule
from moments import test_balance
from strains import strain_sensitivity
from traits import FILES, LOSS, levels, read_source, read_traits


FOCAL = {
    "nitrogen": ("D. armatus", "P. boryanum", "S. linearis"),
    "light": ("P. boryanum", "E. elegans", "C. microporum"),
}


def write_csv(path, rows):
    with path.open("w", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=list(rows[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def save(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n")


def main(archive, out):
    out.mkdir(parents=True, exist_ok=True)
    fits, raw = read_source(archive)
    subset_rows, pair_rows, quadrature, reported = [], [], [], []
    summaries, separators = {}, {}
    for resource in FILES:
        curves = read_traits(fits, resource)
        by_name = {c.name: c for c in curves}
        tested = levels(raw, resource)
        upper = tested[-1]
        if resource in FOCAL:
            separators[resource] = sharp_gap(*(by_name[n] for n in FOCAL[resource]))
            assert F(separators[resource]["exact"]["positive_resource"]) < upper
        for c in curves:
            reported.append(
                dict(
                    resource=resource,
                    species=c.name,
                    half_saturation=str(c.k),
                    maximum_growth_per_day=str(c.mu),
                    resource_for_zero_net_growth=float(c.k * LOSS / (c.mu - LOSS)),
                )
            )
        for domain, lower in [
            ("zero_to_assay_maximum", F(0)),
            ("assay_minimum_to_maximum", tested[0]),
        ]:
            keys = {}
            pairs = {}
            triples = set()
            counts = []
            for n in range(1, len(curves) + 1):
                count = 0
                for group in combinations(curves, n):
                    feasible, failure = test_balance(group, [LOSS] * n, lower, upper)
                    key = frozenset(group)
                    keys[key] = feasible
                    count += feasible
                    names = " | ".join(c.name for c in group)
                    subset_rows.append(
                        dict(
                            resource=resource,
                            support=domain,
                            lower=float(lower),
                            upper=float(upper),
                            count=n,
                            species=names,
                            compatible=int(feasible),
                            first_negative_minor_factor=failure[0] if failure else "",
                            minor_indices=",".join(map(str, failure[1]))
                            if failure
                            else "",
                        )
                    )
                    if n == 2:
                        atoms = pair_witness(group, lower, upper)
                        assert (atoms is not None) == feasible
                        if atoms is not None:
                            pairs[key] = atoms
                            for level, mass in atoms:
                                pair_rows.append(
                                    dict(
                                        resource=resource,
                                        support=domain,
                                        species=names,
                                        resource_level=float(level),
                                        probability=float(mass),
                                        resource_exact=str(level),
                                        probability_exact=str(mass),
                                    )
                                )
                    if n == 3 and all(
                        frozenset(g) in pairs for g in combinations(group, 2)
                    ):
                        if feasible:
                            assert lower == 0
                            rule = triple_rule(group, upper)
                            quadrature.append(dict(resource=resource, **rule))
                            triples.add(key)
                        else:
                            assert resource in FOCAL and set(FOCAL[resource]) == {
                                c.name for c in group
                            }
                            assert (
                                separators[resource]["approximate"]["growth_ratio"] > 1
                            )
                counts.append(count)
            independent = [
                independent_subset_check(g, pairs, triples, lower, upper) == v
                for g, v in keys.items()
            ]
            assert all(independent) and len(independent) == 127
            summaries[f"{resource}_{domain}"] = dict(
                resource=resource,
                support=domain,
                measured_levels=[float(v) for v in tested],
                lower=float(lower),
                upper=float(upper),
                compatible_counts_by_size=counts,
                independently_checked_subsets=len(independent),
            )
    write_csv(out / "subsets.csv", subset_rows)
    write_csv(out / "pair-witnesses.csv", pair_rows)
    write_csv(out / "published-traits.csv", reported)
    save(out / "subset-summary.json", summaries)
    save(out / "triple-ranges.json", quadrature)
    save(out / "sharp-gaps.json", separators)
    strain_sensitivity(fits, raw, out)
    from figure import draw

    draw(fits, separators, out)
    print(
        f"Verified {len(subset_rows)} subset/support cases and {len(quadrature)} feasible three-species range certificates"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data_zip", type=Path)
    parser.add_argument("output", type=Path)
    a = parser.parse_args()
    main(a.data_zip, a.output)
