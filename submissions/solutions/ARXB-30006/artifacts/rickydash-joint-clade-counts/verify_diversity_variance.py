"""Check the variance with raw splits and enumerate the conditional laws of local switches."""

from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction as F
from itertools import combinations
import json
from pathlib import Path
import sys

from flint import arb, ctx, fmpq

from finite import splits
from verify_gap_limit import raw_voids, split_weights


def enclosure(x, stored, tolerance="0.00002"):
    lo, hi = map(arb, stored)
    assert not (x < lo or x > hi) and 2*x.rad() < arb(tolerance), (x,stored)


@cache
def rotation_prob(v):
    weights = splits(v)
    direct = 2*weights[1]
    two = 4*weights[0]*splits(v-1)[0]
    return direct, two


def direct_unique(n, v, weights):
    # Keep counting inside a v-clade. Its chance of missing v-1 is explicit.
    zero = [arb(1) for _ in range(v-1)] + [arb(0), arb(0)]
    inside = 1-2*weights[v][0]
    one = [arb(0) for _ in range(v)] + [inside]
    for s in range(v+1,n+1):
        weights_s = weights[s]
        zero.append(sum((q*zero[i]*zero[s-i] for i,q in enumerate(weights_s,1)),arb(0)))
        one.append(2*sum((weights_s[i-1]*one[i]*zero[s-i] for i in range(v,s)),arb(0)))
    return one[n]/inside


def real_tree(n, record):
    sizes = tuple(range(3,n))
    groups = [(j,) for j in sizes] + list(combinations(sizes,2))
    results = raw_voids(n, groups, split_weights(n))
    absent = dict(zip(sizes, results[:len(sizes)],strict=True))
    present = {j:1-p for j,p in absent.items()}
    mean = sum(present.values(),arb(0))
    raw_second = mean
    adjacent = distant = arb(0)
    for (j,k),void in zip(groups[len(sizes):],results[len(sizes):],strict=True):
        both = 1-absent[j]-absent[k]+void
        raw_second += 2*both
        contribution = 2*(both-present[j]*present[k])
        if k-j == 1:
            adjacent += contribution
        else:
            distant += contribution
    variance = raw_second-mean**2
    for name,x in [
        ("variance",variance), ("standard_deviation",variance.sqrt()),
        ("expected_distinct_sizes",mean+2), ("twice_adjacent_covariances",adjacent),
        ("twice_other_covariances",distant),
        ("diagonal_bernoulli_variance",sum((x*(1-x) for x in present.values()),arb(0)))]:
        enclosure(x,record[name])
    assert record["nonconstant_size_pairs"] == len(groups)-len(sizes)
    weights = [[],[]]+[[arb(fmpq(p.numerator,p.denominator)) for p in splits(s)] for s in range(2,n+1)]
    bound = arb(0)
    for v in range(6,n+1,2):
        a,b = rotation_prob(v)
        c = a*b/(a+b)
        bound += direct_unique(n,v,weights)*arb(fmpq(c.numerator,c.denominator))
    enclosure(bound,record["unique_switch_variance_lower_bound"],"1e-10")
    return len(groups),len(range(6,n+1,2))


@cache
def nleaves(t):
    return 1 if not t else nleaves(t[0])+nleaves(t[1])


@cache
def scaffolding(t):
    if not t:
        return (0,),frozenset(),()
    v = nleaves(t)
    a,b = sorted(t,key=nleaves)
    base = None
    if v >= 6 and v%2 == 0:
        if nleaves(a) == 2:
            base = b
        elif nleaves(a) == 1:
            u,w = sorted(b,key=nleaves)
            if nleaves(u) == 1:
                base = w
    if base is not None:
        node,forced,sites = scaffolding(base)
        return (2,v,node),forced|{v},sites+(v,)
    left,f,g = scaffolding(a)
    right,h,k = scaffolding(b)
    return (1,*sorted((left,right))),f|h|{v},tuple(sorted(g+k))


@cache
def diversity(t):
    if not t:
        return frozenset()
    return diversity(t[0])|diversity(t[1])|{nleaves(t)}


def small_laws():
    laws = [{},{(): F(1)}]
    checked = nontrivial = shapes = repeated = 0
    for n in range(2,15):
        law = defaultdict(F)
        for i,p in enumerate(splits(n),1):
            for a,x in laws[i].items():
                for b,y in laws[n-i].items():
                    law[tuple(sorted((a,b)))] += p*x*y
        assert sum(law.values()) == 1
        laws.append(law)
        if n not in (8,10,12,14):
            continue
        groups = defaultdict(lambda: [F(0),F(0),F(0)])
        for t,p in law.items():
            key, forced, sites = scaffolding(t)
            moments = groups[(key,forced|{2},tuple(sorted(sites)))]
            d = len(diversity(t))
            for r in range(3):
                moments[r] += p*d**r
        for (_,forced,sites),(mass,first,second) in groups.items():
            exp = F(len(forced))
            var = F(0)
            for v,k in Counter(sites).items():
                if v-1 in forced:
                    continue
                a,b = rotation_prob(v)
                p = 1-(a/(a+b))**k
                exp += p
                var += p*(1-p)
                repeated += k>1
            assert first == mass*exp and second*mass-first**2 == mass**2*var
            nontrivial += var>0
            checked += 1
        shapes += len(law)
    assert repeated and nontrivial
    return {"unordered_shapes":shapes,"conditional_shape_classes":checked,
            "classes_with_positive_variance":nontrivial,"unforced_repeated_size_groups":repeated}


if __name__ == "__main__":
    ctx.prec = 192
    certificate = json.loads(Path(sys.argv[1]).read_text())
    receipts = [real_tree(r["leaves"],r) for r in certificate["finite"]]
    print(json.dumps({"raw_single_and_pair_avoidance_probabilities":sum(a for a,_ in receipts),
                      "clean_switch_probabilities":sum(b for _,b in receipts),
                      "exact_conditional_enumeration":small_laws()},indent=2))
