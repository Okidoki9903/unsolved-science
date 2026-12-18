"""Check first-gap certificates with raw split probabilities, subset inversion and log hazards."""

import argparse
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path

import numpy as np
from flint import arb, ctx, fmpq

from verify_growing_counts import within
from verify_first_absent import exact_or


def compatible(v, pair, tol="0.00001"):
    lo, hi = map(arb, pair)
    assert not (v < lo or v > hi), (v,pair)
    assert 2*v.rad() < arb(tol) and hi-lo < arb(tol), (v,pair)


def split_weights(n):
    """Bound folded oriented probabilities with independent outward arithmetic."""
    inv = 1 / np.arange(1,n+1,dtype=np.float64)
    directions = (-np.inf,np.inf)
    inverses = [np.r_[0,np.nextafter(inv,d)] for d in directions]
    weight = [None,None]
    h = Fraction(0)
    for s in range(2,n+1):
        h += Fraction(1,s-1)
        half = s//2
        sides = []
        for d,recip in zip(directions,inverses,strict=True):
            other = recip[s-1:s-half-1:-1]
            total = np.nextafter(recip[1:half+1]+other,d)
            q = np.nextafter(total*np.nextafter(float(1/h),d),d)
            if s%2 == 0:
                q[-1] /= 2
            sides.append(q)
        weight.append(sides)
    return weight


def raw_voids(n, targets, weights):
    out = []
    for start in range(0,len(targets),128):
        batch = targets[start:start+128]
        forbidden = {}
        for col,group in enumerate(batch):
            for j in group:
                forbidden.setdefault(j,[]).append(col)
        ends = []
        for index,sign in enumerate((-1,1)):
            p = np.zeros((n+1,len(batch)),dtype=np.float64)
            p[1] = 1
            for s in range(2,n+1):
                half = s//2
                v = np.einsum("i,ij,ij->j",weights[s][index],p[1:half+1],p[s-1:s-half-1:-1],
                              dtype=np.float64,optimize=False)
                slack = 12*(s+5)*np.finfo(np.float64).eps
                p[s] = np.clip(np.nextafter(v*(1+sign*slack)+sign*1e-200,sign*np.inf),0,1)
                if s in forbidden:
                    p[s,forbidden[s]] = 0
            ends.append(p[n].copy())
        assert np.all(ends[0] <= ends[1])
        out.extend(arb(float(lo)).union(arb(float(hi))) for lo,hi in zip(*ends,strict=True))
    return out


def scales(n, row):
    root = (6*arb(n)).sqrt()/arb.pi()
    width = root/(6*arb(n)/arb.pi()**2).log()
    center = root+width*(arb.const_euler().exp()*root/width).log()
    within(root,row["leading_location"])
    within(width,row["width"])
    within(center,row["center"])
    within(center-width*arb.const_euler(),row["asymptotic_mean_formula"])
    within(width*arb.pi()/arb(6).sqrt(),row["asymptotic_standard_deviation"])
    for k, bounds in zip((1,2,3),row["limiting_formula_quartiles"],strict=True):
        y = (-(1-arb(k)/4).log()).log()
        within(center+width*y,bounds)
    return center, width


def proxy_quantiles(n, row, zeta):
    endings = row["finite_intensity_poisson_quartiles"],row["independent_presence_quartiles"]
    needed = {k-off for values in endings for k in values for off in (0,1)}
    phi = 1/(2*zeta)
    hazard = ind_hazard = arb(0)
    record = {}
    for j in range(2,max(needed)+1):
        missing = (-n*phi).exp()
        hazard += missing
        ind_hazard -= (-missing).log1p()
        if j in needed: record[j] = (hazard,ind_hazard)
        phi = ((j-1)*phi+1/(zeta*j*j))/(j+1)
    for col,values in enumerate(endings):
        for percent,k in zip((25,50,75),values,strict=True):
            mark = -arb(fmpq(100-percent,100)).log()
            assert record[k-1][col] < mark <= record[k][col]


def window_check(n,row,sc,weights,zeta):
    w = row["sizes"]
    center,scale = sc
    assert w == list(range(int((center-scale).floor().unique_fmpz())+1,int(center.floor().unique_fmpz())+1))
    full = (1<<len(w))-1
    subsets = [tuple(j for b,j in enumerate(w) if mask>>b&1) for mask in range(full+1)]
    void = raw_voids(n,subsets,weights)
    for v,pair in zip(void,row["all_target_absence_by_bitmask"],strict=True): compatible(v,pair)
    # P(the represented sizes are contained in M). Invert to probabilities of
    # each exact present mask, then collect them by the number of missing sizes.
    exact = [void[full^m] for m in range(full+1)]
    for b in range(len(w)):
        for m in range(full+1):
            if m>>b&1: exact[m] -= exact[m^(1<<b)]
    pmf = [arb(0) for _ in range(len(w)+1)]
    for m,x in enumerate(exact):
        pmf[len(w)-m.bit_count()] += x
    assert sum(pmf,arb(0)).contains(1)
    for x,pair in zip(pmf,row["gap_count_probabilities"],strict=True): compatible(x,pair)
    compatible(sum((k*p for k,p in enumerate(pmf)),arb(0)),row["expected_absent_sizes"])
    phi = 1/(2*zeta)
    lam = arb(0)
    for j in range(2,w[-1]+1):
        if j in w: lam += (-n*phi).exp()
        phi = ((j-1)*phi + 1/(zeta*j*j))/(j+1)
    within(lam,row["proxy_expected_absent_sizes"])
    for mean,key in ((lam,"tv_to_poisson_with_proxy_mean"),(1-1/arb(1).exp(),"tv_to_limiting_window_poisson")):
        q = (-mean).exp()
        common = arb(0)
        for k,p in enumerate(pmf):
            common += (p+q-abs(p-q))/2
            q *= mean/(k+1)
        compatible(1-common,row[key])
    return len(void)


def median_check(n,row,weights):
    k, start = row["median"],row["first_included_size"]
    early = [(j,) for j in range(3,start)]
    groups = [t for r in range(1,6) for t in combinations(range(start,k+1),r)]
    vals = raw_voids(n,early+groups,weights)
    old = sum(vals[:len(early)],arb(0))
    compatible(old,row["sum_earlier_gap_probabilities"])
    for end in (k-1,k):
        ordered = [arb(0) for _ in range(6)]
        ordered[0] = arb(1)
        for t,p in zip(groups,vals[len(early):],strict=True):
            if t[-1] <= end: ordered[len(t)] += p
        proof = row["thresholds"][str(end)]
        for i,value in enumerate(ordered):
            compatible(value,proof["window_binomial_moments_0_to_5"][i])
        hi = sum(((-1)**r*ordered[r] for r in range(5)),arb(0))
        lo = hi-ordered[5]-old
        a,b = proof["full_first_gap_survival"]
        # The published numbers round the lower and upper bounds outwards.
        assert abs(lo-arb(a)) < arb("0.00001") and abs(hi-arb(b)) < arb("0.00001")
        assert (lo > arb(1)/2 if end < k else hi < arb(1)/2)
    return len(groups)+len(early)


def report(path):
    ctx.prec = 224
    data = json.loads(path.read_text())
    zeta = arb.pi()**2/6
    within(arb(6).sqrt()/arb.pi(),data["first_absent_limit_over_sqrt_n"])
    within(1-1/arb(1).exp(),data["continuum_window_mean"])
    assert data["continuum_window"] == [-1,0]
    max_n = max(int(n) for n,r in data["hosts"].items() if "true_window" in r)
    weights = split_weights(max_n)
    windows = certs = terms = comparison_hosts = 0
    prior = json.loads((Path(__file__).parent/"results/first-absent.json").read_text())
    laws = exact_or(max(map(int,data["small_true_tree_moments"])))
    for ns,record in data["small_true_tree_moments"].items():
        mean = second = Fraction(0)
        for mask,p in laws[int(ns)].items():
            first = 3
            while mask & (1 << (first-3)):
                first += 1
            mean += first*p
            second += first*first*p
        for x,key in ((mean,"mean"),(second-mean*mean,"variance")):
            within(arb(fmpq(x.numerator,x.denominator)),record[key])
    for ns,row in data["hosts"].items():
        n = int(ns)
        sc = scales(n,row)
        proxy_quantiles(n,row,zeta)
        if "previous_true_tree_quartiles" in row:
            earlier=prior["hosts"][ns]["quantiles_percent"]
            assert row["previous_true_tree_quartiles"] == [earlier[str(k)] for k in (25,50,75)]
            comparison_hosts += 1
        if "true_window" in row:
            windows += window_check(n,row["true_window"],sc,weights,zeta)
        if "median_certificate" in row:
            terms += median_check(n,row["median_certificate"],weights)
            certs += 1
    return {"finite_proxy_quantiles":6*len(data["hosts"]),"real_asymptotic_quantiles":3*len(data["hosts"]),
            "asymptotic_moment_formulas":2*len(data["hosts"]),"exact_small_tree_moments":2*len(data["small_true_tree_moments"]),
            "previous_tree_quartiles":3*comparison_hosts,"checked_window_void_probabilities":windows,
            "certified_new_medians":certs,"independent_voids_used_for_median_certificates":terms}


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate",type=Path)
    print(json.dumps(report(parser.parse_args().certificate),indent=2))
