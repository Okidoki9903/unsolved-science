"""Enclose the corrected-law errors using the previously certified finite host probabilities."""
from collections import defaultdict
from fractions import Fraction as Q
import json
from pathlib import Path

from all_sizes import shape_masses
from finite_probability import HOSTS, atom_bounds, decimal_band
from moment_forecast import ONE, ZERO, binomial_moments, cutoff, next_tail, raw_tails


ORDERS = (0,2,3,4)


def tv_bounds(actual, predicted):
    def positive_differences(a,b):
        low = sum(max(0,x[0]-y[1]) for x,y in zip(a,b))
        high = sum(max(0,x[1]-y[0]) for x,y in zip(a,b))
        return low, high
    forward = positive_differences(actual,predicted)
    backward = positive_differences(predicted,actual)
    return max(forward[0],backward[0]), min(forward[1],backward[1],Q(1))


def calculate():
    reference = json.loads(Path(__file__).with_name("all-sizes-results.json").read_text())
    required = defaultdict(set)
    for convention in ("ordered","unordered"):
        for n in HOSTS:
            last = cutoff(convention,n)
            assert last == reference[f"{convention}_{n}"]["largest_possible_size_upper_bound"]
            for j in range(3,last):
                required[j].add(n)
    moment_rows = {j:binomial_moments(j,ns,max(ORDERS)) for j,ns in required.items()}

    results = {}
    for key, row in reference.items():
        convention, name = key.split("_")
        n = int(name)
        last = row["largest_possible_size_upper_bound"]
        previous = {order:ONE for order in ORDERS}
        forecasts = {order:[] for order in ORDERS}
        actual = []
        for j in range(3,last+1):
            actual.append(tuple(map(Q,row["atoms"][str(j)]["tree"])))
            if j < last:
                raw = raw_tails(shape_masses(convention,j),moment_rows[j][n],max(ORDERS))
            for order in ORDERS:
                current = ZERO if j == last else next_tail(previous[order],raw[order])
                forecasts[order].append(atom_bounds(previous[order],current))
                previous[order] = current
        results[key] = {
            "previous_limiting_mean_product_tv":row["full_total_variation"],
            "exact_mean_corrected_tv":{str(order):decimal_band(tv_bounds(actual,forecasts[order]))
                                        for order in ORDERS},
            "support_upper_bound":last,
            "order_two_atoms":{str(i+3):decimal_band(p) for i,p in enumerate(forecasts[2])}}
    return results


if __name__ == "__main__":
    print(json.dumps(calculate(),indent=2))
