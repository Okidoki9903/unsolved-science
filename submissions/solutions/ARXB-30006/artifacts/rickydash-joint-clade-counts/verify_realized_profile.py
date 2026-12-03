"""Verify full multiplicity laws using unequal-child symmetry of individual topologies."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
import json
from math import comb, lcm
from pathlib import Path
import sys


def check_law(n, weights, denominator, record):
    assert sum(weights.values()) == denominator
    digest = sha256()
    counts = defaultdict(F)
    density = {}
    for shape_counts, w in sorted(weights.items()):
        probability = F(w, denominator)
        key = json.dumps([shape_counts, str(probability)], separators=(",", ":"))
        digest.update((key + "\n").encode())
        density[shape_counts] = probability
        for index, count in enumerate(shape_counts):
            counts[index] += probability * count
    assert digest.hexdigest() == record["exact_histogram_law_sha256"]
    assert len(weights) == record["distinct_multiplicity_histograms"]
    d_mean = sum(counts.values())
    target = [counts[i] / d_mean for i in range(n//2)]
    limiting = [F(1, 2)]
    for r in range(1, n//2):
        limiting.append(limiting[-1] * F(2*r-1, 2*(r+1)))
    tail = F(comb(2*(n//2), n//2), 4**(n//2))
    assert sum(limiting) + tail == sum(target) == 1
    first, second, infinity, infinity2, excess = [F(0)] * 5
    for cells, p in density.items():
        d = sum(cells)
        tv = sum(abs(F(count,d) - q) for count,q in zip(cells,target)) / 2
        tv_infty = (tail + sum(abs(F(count,d) - q) for count,q in zip(cells,limiting))) / 2
        gap = F(cells[0] + cells[1], d) - sum(limiting[:2])
        assert 0 <= tv <= 1 and gap <= tv_infty <= 1
        first += p * tv
        second += p * tv**2
        infinity += p * tv_infty
        infinity2 += p * tv_infty**2
        excess += p * gap
    calculated = [first, second, infinity, infinity2, excess, infinity-excess]
    names = ("tv_to_ratio_of_expectations","squared_tv_to_ratio_of_expectations",
             "tv_to_limiting_spectrum","squared_tv_to_limiting_spectrum",
             "excess_on_multiplicities_one_and_two","tv_minus_that_signed_excess")
    assert all(value == F(record["ordinary_tree_expectations"][name]) for name,value in zip(names,calculated))
    return len(calculated)


def check_expansion():
    cumulative = F(0)
    odd_harmonic = F(0)
    previous_tail = F(1)
    for r in range(1, 257):
        pi = F(comb(2*r-2, r-1), 2*r*4**(r-1))
        first = pi * (1-odd_harmonic)/2
        assert (first > 0) == (r == 1) and (first == 0) == (r == 2)
        cumulative += first
        odd_harmonic += F(1,2*r-1)
        tail = previous_tail - pi
        assert cumulative == tail*odd_harmonic/2
        previous_tail = tail

    # Combine the three previous independently enclosed unnormalized series.
    cells = json.loads((Path(__file__).parent / "results/diversity-correction.json").read_text())
    series = cells["implicit_coefficients_orders_0_1_2"]
    d, s, w = [[[F(x) for x in pair] for pair in series[key]]
               for key in ("diversity", "singletons", "doubletons")]
    for k, base, a in ((s, F(1,2), F(1,4)), (w, F(1,8), F(0))):
        possible = [(k[1][i]-base*d[1][j])/z for i in (0,1) for j in (0,1) for z in d[0]]
        assert min(possible) <= a <= max(possible)
    raw = [s[2][i]+w[2][j]-F(5,8)*d[2][k]-F(1,4)*d[1][l]
           for i,j,k,l in product((0,1), repeat=4)]
    divided = [x/y for x in raw for y in d[0]]

    # Recompute EulerGamma + 2 log(2) using the harmonic-sum remainder
    # 0 < gamma - (H_M - log(M) - 1/(2M)) < 1/(12 M^2).
    m = 4096
    harmonic = sum(F(1,k) for k in range(1,m+1))
    terms = 24
    log_lo = 2*sum(F(1,(2*k+1)*3**(2*k+1)) for k in range(terms))
    log_hi = log_lo + F(2,(2*terms+1)*3**(2*terms+1)) / (1-F(1,9))
    u_lo = harmonic - 10*log_hi - F(1,2*m)
    u_hi = harmonic - 10*log_lo - F(1,2*m) + F(1,12*m*m)
    lo, hi = F(5,32)-u_hi/8, F(5,32)-u_lo/8
    assert max(min(divided),lo) <= min(max(divided),hi)
    enclosure = ["-0.08918876","-0.08918874"]
    assert F(enclosure[0]) <= min(min(divided),lo) <= max(max(divided),hi) <= F(enclosure[1])
    return {"exact_first_coefficient_cumulative_checks":256,"second_tv_coefficient_in_implicit_scale":enclosure}


def verify(records):
    hosts = {r["leaves"]: r for r in records}
    maximum = max(hosts)
    catalog = {1: [(b"", 1)]}
    denominators = {1: 1}
    receipts = []
    for n in range(2, maximum+1):
        harmonic = sum(F(1, d) for d in range(1,n))
        ordered = [F(n, 2*i*(n-i))/harmonic for i in range(1,n//2+1)]
        scale = lcm(*(q.denominator*denominators[i]*denominators[n-i]
                      for i,q in enumerate(ordered,1)))
        denominators[n] = scale
        root = bytes([n])
        topologies = []
        weight_sum = shape_count = 0
        histograms = defaultdict(int)
        full_profiles = set()
        for i,q in enumerate(ordered,1):
            k = n-i
            factor = (scale // (q.denominator*denominators[i]*denominators[k])) * q.numerator
            for ia,(a,ma) in enumerate(catalog[i]):
                # Child catalog indices retain topology identities even when two
                # different shapes have the same multiset of clade sizes.
                start = ia if i == k else 0
                for ib in range(start,len(catalog[k])):
                    b,mb = catalog[k][ib]
                    orientation = 1 if i == k and ia == ib else 2
                    mass = orientation*factor*ma*mb
                    sizes = a+b+root
                    weight_sum += mass
                    shape_count += 1
                    if n < maximum:
                        topologies.append((sizes,mass))
                    if n in hosts:
                        profile = bytes(sorted(sizes))
                        full_profiles.add(profile)
                        values = Counter(Counter(sizes).values())
                        histogram = tuple(values[r] for r in range(1,n//2+1))
                        histograms[histogram] += mass
        assert weight_sum == scale
        catalog[n] = topologies
        if n in hosts:
            assert len(full_profiles) == hosts[n]["distinct_clade_size_count_profiles"]
            moments = check_law(n,histograms,scale,hosts[n])
            receipts.append({"leaves":n,"unordered_topologies":shape_count,
                             "complete_histogram_law_verified":True,"exact_scalar_moments_checked":moments})
    return {"enumeration":receipts,"topologies_across_reported_hosts":sum(r["unordered_topologies"] for r in receipts),
            "infinite_limit_tail_included_exactly":True, "coefficient_checks":check_expansion()}


if __name__ == "__main__":
    data = json.loads(Path(sys.argv[1]).read_text())
    print(json.dumps(verify(data["finite"]),indent=2))
