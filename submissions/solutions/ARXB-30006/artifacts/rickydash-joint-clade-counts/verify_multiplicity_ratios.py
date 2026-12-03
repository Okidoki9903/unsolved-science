"""Independent topology enumeration and rational finite-host bound checks."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement, product
import json
from pathlib import Path
import sys

ROOT = Path(__file__).parent


@cache
def clade_sizes(tree):
    if not tree:
        return 1, ()
    a, left = clade_sizes(tree[0])
    b, right = clade_sizes(tree[1])
    return a + b, (*left, *right, a + b)


def verify_shapes(hosts):
    """Generate each unordered topology once, including equal-size mirror multiplicities."""
    laws = {1: [((), Fraction(1))]}
    harmonic = Fraction(0)
    checked = shapes = 0
    for n in range(2, max(hosts) + 1):
        harmonic += Fraction(1, n - 1)
        shapes_n = []
        for i in range(1, n // 2 + 1):
            k = n - i
            q = (Fraction(1, i) + Fraction(1, k)) / (2 * harmonic)
            if i == k:
                pairs = combinations_with_replacement(laws[i], 2)
            else:
                pairs = product(laws[i], laws[k])
            for (a, x), (b, y) in pairs:
                symmetries = 1 if a == b else 2
                shapes_n.append(((a, b), symmetries * q * x * y))
        assert len({shape for shape, _ in shapes_n}) == len(shapes_n)
        assert sum(p for _, p in shapes_n) == 1
        laws[n] = shapes_n
        if n not in hosts:
            continue
        record = hosts[n]
        by_d = defaultdict(lambda: defaultdict(Fraction))
        second_by_d = defaultdict(lambda: defaultdict(Fraction))
        p_d = defaultdict(Fraction)
        profiles = set()
        for shape, probability in shapes_n:
            leaves, sizes = clade_sizes(shape)
            assert leaves == n and len(sizes) == n - 1
            counts = Counter(sizes)
            profiles.add(tuple(sorted(counts.items())))
            d = len(counts)
            p_d[d] += probability
            for multiplicity, number in Counter(counts.values()).items():
                by_d[d][multiplicity] += probability * number
                second_by_d[d][multiplicity] += probability * number**2
        assert len(profiles) == record["full_count_profiles"]
        mu = sum(d * p for d, p in p_d.items())
        assert mu == Fraction(record["expected_diversity"])
        all_r = set().union(*(x.keys() for x in by_d.values()))
        assert all_r == set(map(int, record["multiplicity_fractions"]))
        total_variation = Fraction(0)
        for r in all_r:
            target = record["multiplicity_fractions"][str(r)]
            ordinary = sum(x[r] / d for d, x in by_d.items())
            reweighted = sum(x[r] for x in by_d.values()) / mu
            second = sum(x[r] / d**2 for d, x in second_by_d.items())
            assert ordinary == Fraction(target["mean_fraction"])
            assert reweighted == Fraction(target["ratio_of_means"])
            assert second - ordinary**2 == Fraction(target["ordinary_tree_variance"])
            covariance = sum((d - mu) * (x[r] / d) for d, x in by_d.items())
            assert ordinary - reweighted == -covariance / mu
            total_variation += abs(ordinary - reweighted) / 2
            checked += 1
        exact_size_tilt = sum(p * abs(d - mu) for d, p in p_d.items()) / (2 * mu)
        assert total_variation <= exact_size_tilt
        shapes += len(shapes_n)
    return shapes, checked


def verify_bounds(records):
    means = json.loads((ROOT / "results/diversity-correction.json").read_text())["hosts"]
    variances = {r["leaves"]: r for r in json.loads((ROOT / "results/diversity-variance.json").read_text())["finite"]}
    for row in records:
        n = row["leaves"]
        var = Fraction(variances[n]["variance"][1])
        moment = means[str(n)]["tree_expectations"]
        low_d, high_d = map(Fraction, moment["diversity"])
        bound = Fraction(row["tv_bound_upper"])
        assert 4 * low_d**2 * bound**2 >= var
        for kind, endpoints in row["ordinary_mean_fraction"].items():
            lo, hi = map(Fraction, endpoints)
            k_lo, k_hi = map(Fraction, moment[kind])
            # Directly square the available widths from the mean-ratio interval.
            dl, dh = k_lo/high_d - lo, hi - k_hi/low_d
            assert dl > 0 and dh > 0
            assert 4 * low_d**2 * min(dl,dh)**2 >= var
        assert Fraction(row["ordinary_mean_fraction"]["singletons"][0]) > Fraction(1, 2)


if __name__ == "__main__":
    data = json.loads(Path(sys.argv[1]).read_text())
    hosts = {r["leaves"]: r for r in data["exact_profiles"]}
    shapes, cells = verify_shapes(hosts)
    verify_bounds(data["finite_certified_bounds"])
    print(json.dumps({
        "exact_hosts": sorted(hosts), "unordered_topologies_at_reported_hosts": shapes,
        "multiplicity_cells_with_exact_mean_ratio_variance_and_covariance_identity": cells,
        "larger_hosts_with_independent_variance_based_enclosures": [x["leaves"] for x in data["finite_certified_bounds"]],
        "all_reported_ordinary_singleton_lower_bounds_exceed_one_half": True,
    }, indent=2))
