"""Verify the frequency spectrum using marked subsets, binomial inversion, and tree enumeration."""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
import json
from math import comb
from pathlib import Path

from flint import arb, arb_poly, ctx, fmpq

from finite import splits
from verify_growing_counts import within


def root_weights(n):
    return [arb(0)] + [arb(fmpq(q.numerator,q.denominator)) for q in splits(n)]


def marked_subsets(hosts, weights, *, marginals=None):
    """Coefficient l counts expected l-subsets of clades of the target size."""
    limit = max(hosts)
    hist = {n:[arb(0) for _ in range(n//2+1)] for n in hosts}
    hits = {n:{} for n in hosts}
    for j in range(2,limit+1):
        # Exclude the empty subset and count selections in one child or in both.
        marked = [arb_poly() for _ in range(j)] + [arb_poly([0,1])]
        for n in range(j+1,limit+1):
            one_child = arb_poly()
            for i in range(j,n):
                one_child += marked[i]*weights[n][i]
            both = arb_poly()
            for i in range(j,n-j+1):
                both += (marked[i]*marked[n-i])*weights[n][i]
            marked.append(2*one_child + both)
        for n in hosts:
            if n < j:
                continue
            moments = marked[n].coeffs()
            hit = arb(0)
            if marginals is not None:
                marginals[n,j] = [arb(0)]
            for k in range(1,len(moments)):
                prob = sum(((-1)**(l-k)*comb(l,k)*moments[l]
                            for l in range(k,len(moments))),arb(0))
                assert not prob < 0, (n,j,k,prob)
                if not prob >= 0:
                    assert prob.abs_upper() < arb("1e-140"), (n,j,k,prob)
                    prob = prob.nonnegative_part()
                if marginals is not None:
                    marginals[n,j].append(prob)
                hist[n][k] += prob
                hit += prob
            if marginals is not None:
                marginals[n,j][0] = 1-hit
            hits[n][j] = hit
    return hist, hits


def variance_by_union(n, hits, weights):
    mean = sum(hits.values(),arb(0))
    raw = mean
    for j in range(2,n):
        for k in range(j+1,n+1):
            hit = [arb(0) for _ in range(j)] + [arb(1)]
            for s in range(j+1,n+1):
                if s == k:
                    hit.append(arb(1))
                else:
                    hit.append(sum((weights[s][i]*(hit[i]+hit[s-i]-hit[i]*hit[s-i])
                                    for i in range(1,s)),arb(0)))
            raw += 2*(hits[j]+hits[k]-hit[n])
    return raw-mean**2


@cache
def tree_counts(tree):
    if not tree:
        return 1, Counter()
    i, left = tree_counts(tree[0])
    k, right = tree_counts(tree[1])
    counts = left + right
    counts[i+k] += 1
    return i+k, counts


def check_small(rows):
    limit = max(row["leaves"] for row in rows)
    by_size = [{},{():F(1)}]
    for n in range(2,limit+1):
        law = defaultdict(F)
        for i,q in enumerate(splits(n),1):
            for a,pa in by_size[i].items():
                for b,pb in by_size[n-i].items():
                    law[tuple(sorted((a,b)))] += q*pa*pb
        assert sum(law.values()) == 1
        by_size.append(law)
    checks = 0
    for row in rows:
        n = row["leaves"]
        pmf = defaultdict(F)
        fraction = F(0)
        for tree,p in by_size[n].items():
            size, counts = tree_counts(tree)
            assert size == n and sum(counts.values()) == n-1
            d = len(counts)
            pmf[d] += p
            fraction += p * F(sum(k==1 for k in counts.values()),d)
            checks += 1
        assert pmf == {int(d):F(p) for d,p in row["distinct_count_pmf"].items()}
        assert fraction == F(row["expected_fraction_occurring_once"])
    return checks


def report(path):
    ctx.prec = 1024
    data = json.loads(path.read_text())
    hosts = [row["leaves"] for row in data["finite"]]
    weights = [None,None]+[root_weights(i) for i in range(2,max(hosts)+1)]
    hist, hits = marked_subsets(hosts,weights)
    count = square = powers = 0
    for row in data["finite"]:
        n = row["leaves"]
        entries = hist[n][1:]
        for mass, pair in zip(entries,row["expected_sizes_by_multiplicity_from_1"],strict=True):
            within(mass,pair)
            count += 1
        total = sum(hits[n].values(),arb(0))
        within(total,row["expected_distinct_sizes"])
        within(total/arb(n).sqrt()/arb(n).log().sqrt(),row["expected_distinct_per_sqrt_n_log_n"])
        for exponent,pair in row["expected_frequency_power_sums"].items():
            beta = F(exponent)
            value = arb(0)
            for k,mass in enumerate(entries,1):
                root = arb(k)
                for _ in range(beta.denominator.bit_length()-1):
                    root = root.sqrt()
                value += mass*root**beta.numerator
            within(value,pair)
            powers += 1
        if "variance_distinct_sizes" in row:
            within(variance_by_union(n,hits[n],weights),row["variance_distinct_sizes"])
            square += 1
    # Integrating the Poisson mass gives Gamma(k-1/2)/(2 sqrt(pi) k!).
    prev = F(1)
    for k,share in enumerate(data["limiting_shares_first_16"],1):
        after = prev * F(2*k-1,2*k)
        assert F(share) == prev-after
        prev = after
    assert F(data["limiting_share_above_16"]) == prev
    within(1/(2*arb(2).zeta()/arb.pi()).sqrt(),data["limit_distinct_per_sqrt_n_log_n"])
    within(1/(3*(2*arb(2).zeta()).sqrt()),data["critical_square_root_power_constant"])
    return {"certified_histogram_entries":count, "distinct_variances":square,
            "finite_frequency_power_sums":powers, "multiplicity_probabilities":16,
            "small_unordered_shapes":check_small(data["exact_small"])}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate",type=Path)
    args = parser.parse_args()
    print(json.dumps(report(args.certificate),indent=2))
