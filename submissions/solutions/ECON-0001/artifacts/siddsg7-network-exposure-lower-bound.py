"""Exact two-world lower bounds for rare network treatment exposures."""

from collections import Counter
from fractions import Fraction
from itertools import product
import json

ALPHA = Fraction(1, 20)


def exposure_absent(blocks, block_size, cluster_randomized):
    eligible_prob = Fraction(1, 2 ** (1 if cluster_randomized else block_size))
    return (1 - eligible_prob) ** blocks


def record(blocks, block_size, cluster_randomized=False):
    overlap = exposure_absent(blocks, block_size, cluster_randomized)
    return {
        "assignment": "one fair coin per clique" if cluster_randomized else "one fair coin per person",
        "cliques": blocks,
        "people_per_clique": block_size,
        "people": blocks * block_size,
        "maximum_degree": block_size - 1,
        "probability_no_fully_treated_clique": float(f"{float(overlap):.12g}"),
        "minimax_mean_absolute_error": float(f"{float(overlap / 2):.12g}"),
        "minimum_probability_of_unit_width_for_uniform_95pct_intervals": float(
            f"{float(max(overlap - 2 * ALPHA, Fraction(0))):.12g}"
        ),
    }


def enumerated_overlap(blocks, block_size, cluster_randomized):
    coins = blocks if cluster_randomized else blocks * block_size
    worlds = Counter(), Counter()
    for bits in product((0, 1), repeat=coins):
        assignment = tuple(bit for bit in bits for _ in range(block_size)) if cluster_randomized else bits
        treated = tuple(
            int(all(assignment[i:i + block_size]))
            for i in range(0, len(assignment), block_size)
        )
        worlds[0][assignment, (0,) * blocks] += 1
        worlds[1][assignment, treated] += 1
    return Fraction(sum((worlds[0] & worlds[1]).values()), 2**coins)


def main():
    for cluster in (False, True):
        for blocks, size in ((2, 2), (3, 2), (3, 3)):
            assert enumerated_overlap(blocks, size, cluster) == exposure_absent(blocks, size, cluster)
    print(json.dumps({
        "total_treatment_effects_in_two_worlds": [0, 1],
        "interval_coverage_in_each_world": float(1 - ALPHA),
        "illustrative_cases": [record(100, size) for size in (4, 8, 12, 20)] + [record(100, 20, True)],
        "logarithmic_degree_sequence": [record(2**m, 2 * m) for m in (4, 8, 12)],
        "verified_by_exhaustive_joint_data_distributions_on_small_cases": True,
    }, indent=2))


if __name__ == "__main__":
    main()
