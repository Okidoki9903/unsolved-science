"""Exact ordinary-tree and diversity-weighted clade multiplicity fractions."""

from collections import Counter, defaultdict
from fractions import Fraction
import json
from pathlib import Path

from finite import count_laws

ROOT = Path(__file__).parent
HOSTS = (8, 12, 16, 18)


def exact_record(n, profiles):
    size = defaultdict(Fraction)
    ratios = defaultdict(Fraction)
    squared = defaultdict(Fraction)
    diversity = Fraction(0)
    for profile, probability in profiles.items():
        counts = Counter(i for i in profile if i)
        d = sum(counts.values())
        diversity += probability * d
        for r, value in counts.items():
            fraction = Fraction(value, d)
            size[r] += probability * value
            ratios[r] += probability * fraction
            squared[r] += probability * fraction**2
    assert sum(ratios.values()) == 1 and sum(size.values()) == diversity
    return {
        "leaves": n, "full_count_profiles": len(profiles), "expected_diversity": str(diversity),
        "multiplicity_fractions": {
            str(r): {
                "mean_fraction": str(ratios[r]),
                "ratio_of_means": str(size[r] / diversity),
                "ordinary_tree_variance": str(squared[r] - ratios[r]**2),
            } for r in sorted(ratios)
        },
    }


def outward(value, upper):
    unit = 10**9
    value = value * unit
    whole = -((-value.numerator) // value.denominator) if upper else value.numerator // value.denominator
    return f"{whole // unit}.{whole % unit:09d}"


def big_hosts():
    means = json.loads((ROOT / "results/diversity-correction.json").read_text())["hosts"]
    variances = json.loads((ROOT / "results/diversity-variance.json").read_text())["finite"]
    records = []
    for host in variances:
        n = host["leaves"]
        mu_low = Fraction(host["expected_distinct_sizes"][0])
        sd_high = Fraction(host["standard_deviation"][1])
        bias_bound = sd_high / (2 * mu_low)
        ratios = means[str(n)]["ratios_of_tree_expectations"]
        enclosure = {}
        for name, bounds in ratios.items():
            lo, hi = map(Fraction, bounds)
            enclosure[name] = [
                outward(max(0, lo - bias_bound), False),
                outward(min(1, hi + bias_bound), True),
            ]
        records.append({"leaves": n, "tv_bound_upper": outward(bias_bound, True), "ordinary_mean_fraction": enclosure})
    return records


if __name__ == "__main__":
    laws = count_laws(max(HOSTS))
    print(json.dumps({
        "exact_profiles": [exact_record(n, laws[n]) for n in HOSTS],
        "finite_certified_bounds": big_hosts(),
    }, indent=2))
