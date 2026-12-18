"""First missing clade size: certified finite laws and the predicted extreme-value scale."""

from itertools import combinations
import json
from math import comb, factorial
from pathlib import Path

from flint import arb, arb_poly, ctx, fmpq

from growing_counts import decimal_bounds


def scales(n):
    root = (arb(n)/arb(2).zeta()).sqrt()
    h = root.log()
    width = root/(2*h)
    center = root + width*((2*h).log() + arb.const_euler())
    return root, center, width


def extent(n):
    _, center, width = scales(n)
    return tuple(range(int((center-width).floor().unique_fmpz())+1,
                       int(center.floor().unique_fmpz())+1))


def harmonics(n):
    h = [arb(0)]
    for k in range(1, n+1):
        h.append(h[-1]+arb(1)/k)
    return h


def void_engine(n, h):
    """Solve the quadratic root recurrence through online polynomial convolution."""
    factors = [arb(0), arb(0)]+[1/(2*h[s-1]) for s in range(2,n+1)]
    inverse = [arb(0)] + [arb(1)/i for i in range(1,n+1)]

    def void(targets):
        if not targets:
            return arb(1)
        banned = frozenset(targets)
        bottom = min(banned)
        rate = [arb(0) for _ in range(n+1)]
        pending = [arb(0) for _ in range(n+1)]

        def solve(lo, hi):
            if hi - lo <= 24:
                for s in range(lo, hi):
                    if s < bottom:
                        rate[s] = inverse[s]
                    elif s not in banned:
                        total = pending[s]
                        for i in range(lo, s):
                            k = s-i
                            prod = rate[i]*rate[k]
                            total += 2*prod if k < lo else prod
                        rate[s] = total*factors[s]
                return
            mid = (lo+hi)//2
            solve(lo, mid)
            block = arb_poly(rate[lo:mid])
            cross = block*arb_poly(rate[:min(lo, hi-lo)])
            for s in range(mid, hi):
                pending[s] += 2*cross[s-lo]
            if 2*lo < hi:
                square = block*block
                for s in range(max(mid,2*lo), hi):
                    pending[s] += square[s-2*lo]
            solve(mid, hi)

        solve(1, n+1)
        v = n*rate[n]
        assert v >= 0 and v <= 1
        return v
    return void


def poisson_mass(lam, r):
    return (-lam).exp()*lam**r/factorial(r)


def distance(p, q):
    # Excess probability on the finite support, including any mass of q beyond it.
    return sum(((x-y).nonnegative_part() for x,y in zip(p,q,strict=True)),arb(0))


def local_window(n):
    window = extent(n)
    h = harmonics(n)
    void = void_engine(n,h)
    w = len(window)
    moments = [arb(0) for _ in range(w+1)]
    cells = []
    for mask in range(1<<w):
        targets = tuple(j for b,j in enumerate(window) if mask & (1<<b))
        p = void(targets)
        cells.append(decimal_bounds(p))
        moments[len(targets)] += p
    pmf = [sum(((-1)**(s-k)*comb(s,k)*moments[s] for s in range(k,w+1)),arb(0))
           for k in range(w+1)]
    assert all(x >= 0 for x in pmf) and sum(pmf,arb(0)).contains(1)
    zeta = arb(2).zeta()
    individual = [(-n*h[j-1]/(zeta*j*(j-1))).exp() for j in window]
    lam = sum(individual,arb(0))
    continuum = 1-arb(-1).exp()
    return {"sizes": list(window), "all_target_absence_by_bitmask": cells,
            "gap_count_probabilities": [decimal_bounds(p) for p in pmf],
            "expected_absent_sizes": decimal_bounds(moments[1]),
            "proxy_expected_absent_sizes": decimal_bounds(lam),
            "tv_to_poisson_with_proxy_mean": decimal_bounds(distance(pmf,[poisson_mass(lam,k) for k in range(w+1)])),
            "tv_to_limiting_window_poisson": decimal_bounds(distance(pmf,[poisson_mass(continuum,k) for k in range(w+1)]))}


def forecasts(n):
    root, center, width = scales(n)
    h = arb(1)
    zeta = arb(2).zeta()
    intensity = arb(0)
    independent_tail = arb(1)
    levels = (25,50,75)
    hazard_crossings, product_crossings = {}, {}
    j = 1
    while len(hazard_crossings) < len(levels) or len(product_crossings) < len(levels):
        j += 1
        absent = (-n*h/(zeta*j*(j-1))).exp()
        intensity += absent
        independent_tail *= 1-absent
        for level in levels:
            tail = arb(fmpq(100-level,100))
            if level not in hazard_crossings and (-intensity).exp() <= tail:
                hazard_crossings[level] = j
            if level not in product_crossings and independent_tail <= tail:
                product_crossings[level] = j
        h += arb(1)/j
    gumbel = [decimal_bounds(center+width*(-arb(fmpq(100-k,100)).log()).log()) for k in levels]
    return {"leading_location":decimal_bounds(root), "center":decimal_bounds(center),
            "width":decimal_bounds(width), "limiting_formula_quartiles":gumbel,
            "asymptotic_mean_formula":decimal_bounds(root+width*(2*root.log()).log()),
            "asymptotic_standard_deviation":decimal_bounds(arb(n).sqrt()/(2*root.log())),
            "finite_intensity_poisson_quartiles":[hazard_crossings[k] for k in levels],
            "independent_presence_quartiles":[product_crossings[k] for k in levels]}


def median_certificate(n, candidate, width):
    """Bonferroni bounds on all late presences plus a union bound for earlier gaps."""
    start = candidate-width+1
    void = void_engine(n, harmonics(n))
    early = sum((void((j,)) for j in range(3,start)),arb(0))
    moments = {end:[arb(1)]+[arb(0) for _ in range(5)] for end in (candidate-1,candidate)}
    for r in range(1,6):
        for targets in combinations(range(start,candidate+1),r):
            value = void(targets)
            moments[candidate][r] += value
            if targets[-1] < candidate:
                moments[candidate-1][r] += value
    evidence = {}
    for end, m in moments.items():
        upper = m[0]-m[1]+m[2]-m[3]+m[4]
        lower = upper-m[5]-early
        assert (lower > arb(1)/2 if end < candidate else upper < arb(1)/2)
        evidence[str(end)] = {"window_binomial_moments_0_to_5":[decimal_bounds(z) for z in m],
                              "full_first_gap_survival":[decimal_bounds(lower)[0],decimal_bounds(upper)[1]]}
    return {"median":candidate,"first_included_size":start,"sum_earlier_gap_probabilities":decimal_bounds(early),
            "thresholds":evidence}


def report():
    ctx.prec = 192
    hosts = (32,64,128,256,512,1024,4096,10**6,10**8)
    medians = {256:(19,10), 512:(27,12), 1024:(36,18)}
    prior = json.loads((Path(__file__).parent/"results/first-absent.json").read_text())
    values = {}
    for n in hosts:
        row = forecasts(n)
        if str(n) in prior["hosts"]:
            exact = prior["hosts"][str(n)]["quantiles_percent"]
            row["previous_true_tree_quartiles"] = [exact[str(k)] for k in (25,50,75)]
        if n in (256,1024,4096):
            row["true_window"] = local_window(n)
        if n in medians:
            row["median_certificate"] = median_certificate(n,*medians[n])
        values[str(n)] = row
    small = {}
    for n in (8,16):
        tails = prior["hosts"][str(n)]["survival_numerators"]
        survival = [arb(1),arb(1)]
        for k in range(2,n+1):
            lo,hi = tails[str(k)]
            survival.append(arb(lo).union(arb(hi))/prior["denominator"])
        mean = sum(survival,arb(0))
        second = sum(((2*k+1)*p for k,p in enumerate(survival)),arb(0))
        small[str(n)] = {"mean":decimal_bounds(mean),"variance":decimal_bounds(second-mean**2)}
    return {"first_absent_limit_over_sqrt_n": decimal_bounds(1/arb(2).zeta().sqrt()),
            "continuum_window": [-1,0], "continuum_window_mean": decimal_bounds(1-arb(-1).exp()),
            "small_true_tree_moments":small,"hosts":values}


if __name__ == "__main__":
    print(json.dumps(report(),indent=2))
