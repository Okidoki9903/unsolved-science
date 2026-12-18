"""Independent finite-tree certificate using unscaled probabilities and positive occupancy counts."""
import argparse
from collections import defaultdict
from fractions import Fraction as Q
from math import comb, lcm
import json
from pathlib import Path

from check import mask_coverage, ordered
from check_unordered import finite_coverages, forget
from finite_forecast import forecast_interval
from transition import prediction as ordered_prediction
from unordered import prediction as unordered_prediction


def direct_count_bounds(k, hosts, bits=68):
    """Round each individual root-split probability down before convolution."""
    scale = 1 << bits
    width = (3*bits)//8 + 1
    unit = 1 << (8*width)
    harmonic_upper = 0
    polynomials = [0]
    result = {}
    for size in range(1, max(hosts)+1):
        if size <= k:
            polynomial = scale * (unit if size == k else 1)
        else:
            total = 0
            for left in range(1, size//2+1):
                right = size-left
                weight = (size*scale**2) // (2*harmonic_upper*left*right)
                if left != right:
                    weight *= 2
                total += weight * (polynomials[left] * polynomials[right])
            raw = total.to_bytes(width*(1+size//k), "little")
            digits = []
            for offset in range(0, len(raw), width):
                value = int.from_bytes(raw[offset:offset+width], "little") >> (2*bits)
                digits.append(value)
            assert sum(digits) <= scale
            polynomial = int.from_bytes(b"".join(x.to_bytes(width, "little") for x in digits), "little")
        polynomials.append(polynomial)
        if size in hosts:
            row = []
            for _ in range(1 + size//k):
                polynomial, digit = divmod(polynomial, unit)
                row.append(Q(digit, scale))
            assert polynomial == 0
            result[size] = row
        harmonic_upper += (scale + size - 1)//size
    return result


def positive_coupon_law(convention, k, maximum):
    plane = ordered(k)
    if convention == "ordered":
        masses = list(plane.values())
    else:
        unordered = defaultdict(Q)
        for shape, probability in plane.items():
            unordered[forget(shape)] += probability
        masses = list(unordered.values())
    denominator = lcm(*(p.denominator for p in masses))
    weights = [int(denominator*p) for p in masses]
    assert sum(weights) == denominator
    binom = [[comb(m,j) for j in range(m+1)] for m in range(maximum+1)]
    counts = [1] + [0]*maximum
    for previous_types, weight in enumerate(weights):
        next_counts = [0]*(maximum+1)
        powers = [weight**j for j in range(maximum+1)]
        for m in range(previous_types+1, maximum+1):
            next_counts[m] = sum(binom[m][j]*powers[j]*counts[m-j]
                                 for j in range(1, m-previous_types+1))
        counts = next_counts
    return [Q(a, denominator**m) for m,a in enumerate(counts)]


def verify(expected):
    from finite_probability import coupon_counts

    conventions = ("ordered", "unordered")
    host_sizes = (256, 512, 1000)
    assert set(expected) == {f"{c}_{n}" for c in conventions for n in host_sizes}
    tasks = [(c,n,expected[f"{c}_{n}"]["smaller_size"]) for c in conventions for n in host_sizes]
    wanted = defaultdict(set)
    hosts_by_size = defaultdict(set)
    for convention,n,k in tasks:
        for j in (k-1,k,k+1):
            wanted[convention,j].add(n)
            hosts_by_size[j].add(n)
    host_laws = {j:direct_count_bounds(j, hosts) for j,hosts in hosts_by_size.items()}
    tails = {}
    coupon_comparisons = 0
    largest_deficit = Q(0)
    for (convention,j), hosts in wanted.items():
        maximum = max(hosts)//j
        coupons = positive_coupon_law(convention,j,maximum)
        assert coupons == coupon_counts(convention,j,maximum)
        coupon_comparisons += len(coupons)
        for n in hosts:
            row = host_laws[j][n]
            full = sum(x*y for x,y in zip(row,coupons))
            incomplete = sum(x*(1-y) for x,y in zip(row,coupons))
            tails[convention,n,j] = (full, 1-incomplete)
            deficit = 1-sum(row)
            assert 0 <= deficit < Q(1,10**12)
            largest_deficit = max(largest_deficit, deficit)

    def check_band(key, bounds, row):
        lo, hi = map(Q, row[key])
        assert lo <= bounds[0] <= bounds[1] <= hi, (key, bounds, (lo,hi))

    for convention,n,k in tasks:
        row = expected[f"{convention}_{n}"]
        before, middle, after = (tails[convention,n,j] for j in (k-1,k,k+1))
        small = (max(Q(0), before[0]-middle[1]), min(Q(1),before[1]-middle[0]))
        large = (max(Q(0), middle[0]-after[1]), min(Q(1),middle[1]-after[0]))
        forecast = forecast_interval(convention,n,k)
        calculator = ordered_prediction(str(n)) if convention == "ordered" else unordered_prediction(n)
        assert calculator["smaller_size"] == k
        displayed = Q(str(calculator["asymptotic_mass_at_larger_size"]))
        assert forecast[0]-Q(1,10**12) < displayed < forecast[1]+Q(1,10**12)

        # Sum positive deficits under the two-point forecast; all other Q-atoms are zero.
        p_lo,p_hi = forecast
        tv = (max(0, 1-p_hi-small[1]) + max(0, p_lo-large[1]),
              max(0, 1-p_lo-small[0]) + max(0, p_hi-large[0]))
        check_band("actual_smaller_mass", small, row)
        check_band("actual_larger_mass", large, row)
        check_band("predicted_larger_mass", forecast, row)
        check_band("total_variation", tv, row)
    # Whole-tree masks retain individual shape identities rather than only their count.
    anchor_sizes = range(1, 25)
    anchor_rows = direct_count_bounds(4, anchor_sizes)
    for convention in conventions:
        exact = mask_coverage(4,24) if convention == "ordered" else finite_coverages(4,24)
        coupons = positive_coupon_law(convention,4,6)
        for n, row in anchor_rows.items():
            lo = sum(x*y for x,y in zip(row,coupons))
            hi = 1-sum(x*(1-y) for x,y in zip(row,coupons))
            assert lo <= exact[n] <= hi
    return {"host_sizes":list(host_sizes),
            "two_point_laws_verified":len(tasks),
            "nine_decimal_intervals_independently_enclosed":4*len(tasks),
            "finite_coverage_probabilities_enclosed":len(tails),
            "fixed_draw_probabilities_equal_exactly":coupon_comparisons,
            "host_count_rows_verified":sum(map(len,host_laws.values())),
            "whole_tree_mask_anchors":2*len(anchor_sizes),
            "largest_missing_count_probability_mass_exact":str(largest_deficit)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path, nargs="?",
                        default=Path(__file__).with_name("finite-results.json"))
    print(json.dumps(verify(json.loads(parser.parse_args().reference.read_text())), indent=2))
