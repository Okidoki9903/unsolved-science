"""Measure how often generic proportions qualify as near-harmonic under fixed rules."""
import argparse
import ast
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
from urllib.request import urlopen

SOURCE = (
    "https://raw.githubusercontent.com/Okidoki9903/unsolved-science/"
    "c863d427694e40e6b5414d61c59eab8ab6beb55d/submissions/solutions/HUM-20014/"
    "artifacts/jakeybakeypants-baseline-audit-hum-20014.py"
)
SHA256 = "4cd8bf29bcf185d7808597c0c209ce4af08cead8baecfbada976e777a31e8f59"
BINS = ((1, 2), (2, 4), (4, 6))
REL_TOLERANCE = (0.001, 0.0025, 0.005, 0.01, 0.02)
PRIME_SETS = {"5-smooth": (2, 3, 5), "7-smooth": (2, 3, 5, 7)}


def original_rationals(path):
    if path is None:
        with urlopen(SOURCE, timeout=30) as response:
            content = response.read()
    else:
        content = path.read_bytes()
    if hashlib.sha256(content).hexdigest() != SHA256:
        raise ValueError("Unexpected Table 1 transcription revision")
    for node in ast.parse(content).body:
        if isinstance(node, ast.Assign) and any(
            isinstance(target, ast.Name) and target.id == "FIXTURE" for target in node.targets
        ):
            fixture = ast.literal_eval(node.value)
            break
    else:
        raise ValueError("Table 1 fixture not found")
    rows = [row.split("|") for row in fixture.splitlines()]
    result = []
    for _, _, _, _, exact, label, converted, _ in rows:
        if label.startswith("C,"):
            a, b = map(int, exact.split(":"))
            assert not converted
            result.append(Fraction(max(a, b), min(a, b)))
    if (len(rows), len(result)) != (62, 31):
        raise ValueError("Unexpected number of original rational rows")
    return result


def smooth(n, primes):
    for p in primes:
        while n % p == 0:
            n //= p
    return n == 1


def candidate_ratios(integers):
    return {Fraction(a, b) for a in integers for b in integers if a >= b}


def interval_mass(intervals, low, high):
    covered = 0.0
    right = low
    for start, end in intervals:
        start, end = max(start, right), min(end, high)
        if end > start:
            covered += end - start
            right = end
    return covered / (high - low)


def per_bin_coverage(intervals):
    return [interval_mass(intervals, math.log(low), math.log(high)) for low, high in BINS]


def near_coverage(harmonic, tolerance):
    radius = math.log1p(tolerance)
    return per_bin_coverage([(center - radius, center + radius)
                             for center in sorted(map(math.log, harmonic))])


def nearest_coverage(all_candidates, harmonic):
    ratios = sorted(all_candidates)
    coordinates = [math.log(ratio) for ratio in ratios]
    boundaries = [-math.inf]
    boundaries.extend((a + b) / 2 for a, b in zip(coordinates, coordinates[1:]))
    boundaries.append(math.inf)
    intervals = [
        (boundaries[i], boundaries[i + 1]) for i, ratio in enumerate(ratios) if ratio in harmonic
    ]
    return per_bin_coverage(intervals)


def bin_index(value):
    for i, (low, high) in enumerate(BINS):
        if low <= value < high or (i == len(BINS) - 1 and value == high):
            return i
    return None


def weighted(rates, bin_counts):
    return sum(rate * count for rate, count in zip(rates, bin_counts)) / sum(bin_counts)


def profile(rates, bin_counts):
    return {
        "by_aspect_ratio_bin": [round(float(v), 8) for v in rates],
        "matched_to_observed_bin_frequencies": round(float(weighted(rates, bin_counts)), 8),
    }


def lattice_coverage(n, harmonic):
    eligible = [0] * len(BINS)
    hits = [0] * len(BINS)
    for a in range(1, n + 1):
        for b in range(1, n + 1):
            ratio = Fraction(max(a, b), min(a, b))
            i = bin_index(ratio)
            if i is not None:
                eligible[i] += 1
                hits[i] += ratio in harmonic
    return [Fraction(hit, count) for hit, count in zip(hits, eligible)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fixture", type=Path, help="Use the pinned prior submission script offline")
    args = parser.parse_args()
    original = original_rationals(args.fixture)
    bin_counts = [sum(bin_index(ratio) == i for ratio in original) for i in range(len(BINS))]
    assert sum(bin_counts) == len(original)
    results = {}
    for cap in (24, 60, 100):
        integers = range(1, cap + 1)
        candidates = candidate_ratios(integers)
        for name, primes in PRIME_SETS.items():
            harmonic = candidate_ratios([n for n in integers if smooth(n, primes)])
            results[f"{cap}/{name}"] = {
                "bounded_rational_candidates": len(candidates),
                "bounded_harmonic_candidates": len(harmonic),
                "original_rational_rows_exactly_harmonic": sum(ratio in harmonic for ratio in original),
                "nearest_bounded_rational_is_harmonic": profile(nearest_coverage(candidates, harmonic), bin_counts),
                "some_harmonic_within_relative_tolerance": {
                    str(t): profile(near_coverage(harmonic, t), bin_counts) for t in REL_TOLERANCE
                },
                "exact_harmonic_on_integer_grids": {
                    str(n): profile(lattice_coverage(n, harmonic), bin_counts)
                    for n in (8, 12, 24, 60, 100)
                },
            }
    print(json.dumps({
        "original_rational_rows": len(original),
        "observed_bin_counts": bin_counts,
        "aspect_ratio_bins": BINS,
        "results": results,
    }, indent=2))


if __name__ == "__main__":
    main()
