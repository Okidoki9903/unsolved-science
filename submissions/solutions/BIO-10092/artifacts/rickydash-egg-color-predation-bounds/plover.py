"""Nest-level camouflage gain and discrimination of time to predation."""

import argparse
import csv
from collections import defaultdict
from hashlib import sha256
import json
from pathlib import Path

import numpy as np

SOURCE_HASH = "4a4386e543fc5f73f89b2870bf5bcc39c923e2b76a01e3c9e00c31a0ac6cd8e3"
SEED = 20261202


def cohort(source):
    if sha256(source.read_bytes()).hexdigest() != SOURCE_HASH:
        raise ValueError("Unexpected public archive")
    grouped = defaultdict(dict)
    with source.open(newline="", encoding="utf-8-sig") as handle:
        for row in csv.DictReader(handle):
            zones = grouped[row["nest"]]
            if row["zone"] in zones:
                raise ValueError("Repeat nest-zone")
            zones[row["zone"]] = row
    data = []
    for name in sorted(grouped):
        zones = grouped[name]
        if set(zones) != set("abcdeLR"):
            raise ValueError("Missing original zone")
        fields = ("days", "outcome", "predated", "censor", "visualPredatorCensor")
        if len({tuple(row[k] for k in fields) for row in zones.values()}) != 1:
            raise ValueError("Repeated nest follow-up disagrees")
        field = zones["a"]
        cover, left, right = [float(zones[k]["eggWJND"]) for k in ("a", "L", "R")]
        if min(cover, left, right) <= 0:
            raise ValueError("Log-ratio undefined")
        data.append(
            (
                int(field["days"]),
                int(field["predated"]),
                1 - int(field["visualPredatorCensor"]),
                (left + right) / (2 * cover),
                cover,
                left,
                right,
            )
        )
    return np.array(data).T


def comparison(days, events, gain, gap, rng):
    order = (events[:, None] == 1) & ((days[None, :] - days[:, None]) > gap)
    earlier, later = np.nonzero(order)
    half_wins = (gain[None, :] > gain[:, None]).astype(float)
    half_wins += 0.5 * (gain[None, :] == gain[:, None])
    wins = float(half_wins[earlier, later].sum())
    estimate = wins / len(earlier)
    n = len(days)
    # Multiplicities resample individual nests while retaining all dependent pairs.
    counts = rng.multinomial(n, np.full(n, 1 / n), size=20000)
    weighted_wins = np.einsum(
        "bi,ij,bj->b", counts, half_wins * order, counts, optimize=True
    )
    possible = np.einsum(
        "bi,ij,bj->b", counts, order.astype(float), counts, optimize=True
    )
    boots = weighted_wins[possible > 0] / possible[possible > 0]
    extreme = 0
    permutations = 49999
    for start in range(0, permutations, 250):
        batch = min(250, permutations - start)
        ranks = rng.random((batch, n)).argsort(axis=1)
        total = half_wins[ranks[:, earlier], ranks[:, later]].sum(axis=1)
        extreme += int(
            np.count_nonzero(
                abs(2 * total - len(earlier)) >= abs(2 * wins - len(earlier))
            )
        )
    return {
        "nests": n,
        "events": int(events.sum()),
        "minimum_observed_day_gap": gap + 1,
        "comparable_pairs": len(earlier),
        "concordant_plus_half_ties": wins,
        "concordance": estimate,
        "nest_bootstrap_95": np.quantile(boots, [0.025, 0.975]).tolist(),
        "valid_bootstraps": len(boots),
        "permutations": permutations,
        "two_sided_permutation_p": (extreme + 1) / (permutations + 1),
    }


def run(source, output):
    days, all_events, visual_events, ratio, cover, left, right = cohort(source)
    result = {
        "nests": len(days),
        "with_cover_better_than_average_control": int((ratio > 1).sum()),
        "with_cover_better_than_both_controls": int(
            ((cover < left) & (cover < right)).sum()
        ),
        "median_background_to_cover_ratio": float(np.median(ratio)),
        "background_to_cover_ratio_quartiles": np.quantile(
            ratio, [0.25, 0.75]
        ).tolist(),
        "median_cover_JND": float(np.median(cover)),
        "median_of_average_control_JND": float(np.median((left + right) / 2)),
    }
    rng = np.random.default_rng(SEED)
    for label, events in [
        ("all_predation", all_events),
        ("visual_predator_subset", visual_events),
    ]:
        for gap in (0, 2):
            result[f"{label}_gap_over_{gap}_days"] = comparison(
                days, events, np.log(ratio), gap, rng
            )
    output.mkdir(parents=True, exist_ok=True)
    (output / "plover.json").write_text(json.dumps(result, indent=2) + "\n")
    return result


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source", type=Path)
    p.add_argument("results", type=Path)
    args = p.parse_args()
    print(json.dumps(run(args.source, args.results), indent=2))
