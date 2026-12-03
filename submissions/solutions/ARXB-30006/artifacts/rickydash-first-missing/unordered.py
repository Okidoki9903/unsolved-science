"""Evaluate the asymptotic two-point law for unordered fringe-shape coverage."""
import argparse
from collections import Counter
from fractions import Fraction
from functools import cache
import json
import math


@cache
def harmonic(n):
    return sum((Fraction(1, j) for j in range(1, n+1)), Fraction(0))


@cache
def mass_classes(n):
    """Exact probability -> number of distinct unordered shapes."""
    if n == 1:
        return {Fraction(1): 1}
    classes = Counter()
    for i in range(1, n//2+1):
        j = n-i
        q = Fraction(n, 2*i*j)/harmonic(n-1)
        left = mass_classes(i)
        right = mass_classes(j)
        if i < j:
            for a,count_a in left.items():
                for b,count_b in right.items():
                    classes[2*q*a*b] += count_a*count_b
            continue
        groups = list(left.items())
        for idx,(a,count_a) in enumerate(groups):
            classes[q*a*a] += count_a
            if count_a >= 2:
                classes[2*q*a*a] += count_a*(count_a-1)//2
            for b,count_b in groups[:idx]:
                classes[2*q*a*b] += count_a*count_b
    assert sum(a*c for a,c in classes.items()) == 1
    return dict(classes)


def log_coverage(classes, time):
    def log_seen(value):
        exposure = time*float(value)
        if exposure <= math.log(2):
            return math.log(-math.expm1(-exposure))
        return math.log1p(-math.exp(-exposure))
    return math.fsum(number*log_seen(mass) for mass, number in classes.items())


def prediction(n):
    if n < 1:
        raise ValueError("number of leaves must be positive")
    k = 3
    while True:
        h = float(harmonic(k-1))
        mean = n * (h / (math.pi**2/6*k*(k-1)))
        ell = 2+2*math.log2(h)
        classes = mass_classes(k)
        if log_coverage(classes,mean/ell) <= -math.log(2):
            log_full = log_coverage(classes,mean)
            return {"smaller_size": k, "larger_size": k+1, "shapes_at_selected_size": sum(classes.values()),
                    "distinct_probability_values": len(classes),
                    "asymptotic_mass_at_smaller_size": round(-math.expm1(log_full),12),
                    "asymptotic_mass_at_larger_size": round(math.exp(log_full),12)}
        k += 1


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("leaves", type=int)
    print(json.dumps(prediction(parser.parse_args().leaves),indent=2))
