"""Finite size diversity and frequency spectra in the critical beta-splitting tree."""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction as F
import json
from math import comb
from pathlib import Path

from flint import arb, arb_poly, ctx

from finite import count_laws
from growing_counts import decimal_bounds


HOSTS = (32, 64, 128, 256)


def expected_spectra(hosts, *, marginals=None):
    """Add count PGFs and optionally retain the full laws indexed by host and size."""
    limit = max(hosts)
    inv = [arb(0)] + [arb(1)/n for n in range(1, limit+1)]
    H = [arb(0)]
    for v in inv[1:]:
        H.append(H[-1]+v)
    histograms = {n:[arb(0) for _ in range(n//2+1)] for n in hosts}
    absent = {n:{} for n in hosts}
    half = [arb(0)] + [1/(2*h) for h in H[1:]]
    trivial = [arb_poly([v]) for v in inv]
    for j in range(2, limit+1):
        # polys[s] is E[z^N_{s,j}]/s. At s=j the root is the unique mark.
        polys = trivial[:j] + [arb_poly([0,inv[j]])]
        for s in range(j+1, limit+1):
            p = arb_poly()
            for i in range(1, (s+1)//2):
                p += polys[i]*polys[s-i]
            p *= 2
            if s % 2 == 0:
                p += polys[s//2]**2
            polys.append(p*half[s-1])
        for n in hosts:
            if n < j:
                continue
            probs = (polys[n]*n).coeffs()
            assert len(probs)-1 <= n//j and sum(probs,arb(0)).contains(1)
            if marginals is not None:
                marginals[n,j] = probs
            absent[n][j] = probs[0]
            for k, mass in enumerate(probs[1:],1):
                histograms[n][k] += mass
    return histograms, absent, half, inv


def absent_pair(n, j, k, half, inv):
    """Probability that neither size occurs, computed from zero-boundary states."""
    table = inv[:j] + [arb(0)]
    for s in range(j+1, n+1):
        if s == k:
            table.append(arb(0))
            continue
        total = 2*sum((table[i]*table[s-i] for i in range(1,(s+1)//2)),arb(0))
        if s % 2 == 0:
            total += table[s//2]**2
        table.append(total*half[s-1])
    return n*table[n]


def variance(n, absent, half, inv):
    # Covariance of two occupancies equals that of the complementary absences.
    var = sum((p*(1-p) for p in absent.values()),arb(0))
    for j in range(2,n):
        for k in range(j+1,n+1):
            var += 2*(absent_pair(n,j,k,half,inv)-absent[j]*absent[k])
    return var


def exact_small():
    laws = count_laws(13)
    out = []
    for n in (5,8,13):
        pmf = defaultdict(F)
        ratio = F(0)
        for profile, p in laws[n].items():
            counts = Counter(k for k in profile if k)
            d = sum(counts.values())
            pmf[d] += p
            ratio += p*F(counts[1],d)
        out.append({"leaves":n, "distinct_count_pmf":{str(d):str(p) for d,p in sorted(pmf.items())},
                    "expected_fraction_occurring_once":str(ratio)})
    return out


def report():
    ctx.prec = 176
    spectra, absent, half, inv = expected_spectra(HOSTS)
    rows = []
    for n in HOSTS:
        hist = spectra[n]
        mean = sum(hist,arb(0))
        assert sum((k*v for k,v in enumerate(hist)),arb(0)).contains(n-1)
        assert (mean-sum((1-p for p in absent[n].values()),arb(0))).contains(0)
        row = {"leaves":n, "expected_distinct_sizes":decimal_bounds(mean),
               "expected_distinct_per_sqrt_n_log_n":decimal_bounds(mean/(n*arb(n).log()).sqrt()),
               "expected_sizes_by_multiplicity_from_1":[decimal_bounds(v) for v in hist[1:]]}
        powers = {}
        for exponent in (F(1,4), F(1,2), F(3,4), F(2)):
            b = arb(exponent.numerator)/exponent.denominator
            value = sum((arb(k)**b * hist[k] for k in range(1,len(hist))),arb(0))
            powers[str(exponent)] = decimal_bounds(value)
        row["expected_frequency_power_sums"] = powers
        if n <= 64:
            row["variance_distinct_sizes"] = decimal_bounds(variance(n,absent[n],half,inv))
        rows.append(row)
    shares = [F(comb(2*(k-1),k-1),4**(k-1)*2*k) for k in range(1,17)]
    return {"limit_distinct_per_sqrt_n_log_n":decimal_bounds((3/arb.pi()).sqrt()),
            "critical_square_root_power_constant":decimal_bounds(1/(3*arb.pi()**2).sqrt()),
            "limiting_shares_first_16":[str(x) for x in shares],
            "limiting_share_above_16":str(1-sum(shares)),
            "exact_small":exact_small(), "finite":rows}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output",type=Path)
    args = parser.parse_args()
    args.output.write_text(json.dumps(report(),indent=2)+"\n")
