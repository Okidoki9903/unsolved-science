"""Exact finite variability of the empirical clade multiplicity law in one tree."""

from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256
import json
from math import comb, lcm

from finite import splits

HOSTS = (12, 16, 20, 22)


def spectrum_masses(law, n, bits):
    """Group complete counts by their positive multiplicities."""
    mask = (1 << bits) - 1
    histograms = defaultdict(int)
    for profile, mass in law.items():
        histogram = [0] * (n // 2)
        while profile:
            count = profile & mask
            if count:
                histogram[count - 1] += 1
            profile >>= bits
        assert sum(r * k for r, k in enumerate(histogram, 1)) == n - 1
        histograms[tuple(histogram)] += mass
    return histograms


def quantities(n, histograms, denominator):
    assert sum(histograms.values()) == denominator
    weighted = [sum(h[r] * w for h, w in histograms.items()) for r in range(n // 2)]
    size_weighted = [Fraction(w, sum(weighted)) for w in weighted]
    limiting = [Fraction(comb(2*r-2, r-1), 2*r*4**(r-1)) for r in range(1, n//2 + 1)]
    moments = Counter()
    digest = sha256()
    for h, mass in sorted(histograms.items()):
        d = sum(h)
        p = [Fraction(k, d) for k in h]
        # TV is 1 minus the common mass, including for the infinite target.
        finite_tv = 1 - sum(map(min, p, size_weighted))
        limit_tv = 1 - sum(map(min, p, limiting))
        singleton_doubleton = p[0] + p[1] - Fraction(5, 8)
        assert limit_tv >= singleton_doubleton
        for key, value in (
            ("tv_to_ratio_of_expectations", finite_tv),
            ("squared_tv_to_ratio_of_expectations", finite_tv**2),
            ("tv_to_limiting_spectrum", limit_tv),
            ("squared_tv_to_limiting_spectrum", limit_tv**2),
            ("excess_on_multiplicities_one_and_two", singleton_doubleton),
            ("tv_minus_that_signed_excess", limit_tv - singleton_doubleton),
        ):
            moments[key] += mass * value
        line = json.dumps([h, str(Fraction(mass, denominator))], separators=(",", ":"))
        digest.update((line + "\n").encode())
    return {
        "leaves": n, "distinct_multiplicity_histograms": len(histograms),
        "exact_histogram_law_sha256": digest.hexdigest(),
        "ordinary_tree_expectations": {k: str(v / denominator) for k, v in moments.items()},
    }


def calculate():
    limit = max(HOSTS)
    bits = (limit // 2).bit_length()
    laws = [{}, {0: 1}]
    denominators = [1, 1]
    outputs = []
    for n in range(2, limit + 1):
        q = splits(n)
        factors = []
        for i in range(1, n // 2 + 1):
            k = n - i
            folded = q[i-1] if i == k else q[i-1] + q[k-1]
            factors.append(folded / (denominators[i] * denominators[k]))
        den = lcm(*(x.denominator for x in factors))
        root = 1 << ((n-2) * bits)
        law = defaultdict(int)
        for i, f in enumerate(factors, 1):
            scale = f.numerator * (den // f.denominator)
            for left, a in laws[i].items():
                base, mult = root + left, scale * a
                for right, b in laws[n-i].items():
                    law[base + right] += mult * b
        assert sum(law.values()) == den
        laws.append(dict(law))
        denominators.append(den)
        if n in HOSTS:
            rec = quantities(n, spectrum_masses(law, n, bits), den)
            rec["distinct_clade_size_count_profiles"] = len(law)
            outputs.append(rec)
    return {"model": "ordered critical beta-splitting law, internal clade sizes including root",
            "finite": outputs}


if __name__ == "__main__":
    print(json.dumps(calculate(), indent=2))
