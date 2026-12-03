"""Check critical sampling by unordered topology enumeration and marked-subset inversion."""

from collections import defaultdict
from fractions import Fraction
from hashlib import sha256
from itertools import accumulate
import json
from math import factorial
from pathlib import Path
import sys

from flint import arb, ctx, fmpq

from verify_growing_counts import within
from verify_size_spectrum import marked_subsets, root_weights


def exact_weight(value):
    return arb(fmpq(value.numerator,value.denominator))


def shape_laws(hosts):
    """Generate unique unordered topologies while retaining each topology's orientation mass."""
    catalog = {1:[((),Fraction(1))]}
    counts = {}
    laws = {}
    for n in range(2,max(hosts)+1):
        h = sum(Fraction(1,i) for i in range(1,n))
        shapes = []
        profiles = defaultdict(Fraction)
        for i in range(1,n//2+1):
            j = n-i
            q = (Fraction(1,i)+Fraction(1,j))/(2*h)
            for ai,(left,p) in enumerate(catalog[i]):
                start = ai if i == j else 0
                for bi in range(start,len(catalog[j])):
                    right,r = catalog[j][bi]
                    factor = 1 if i == j and ai == bi else 2
                    weight = p*r*q*factor
                    # The list of ancestor sizes is sufficient for the statistics; the
                    # position of each entry in the catalog retains its topology identity.
                    sizes = left+right+(n,)
                    shapes.append((sizes,weight))
                    if n in hosts:
                        vector = [0]*(n-1)
                        for size in sizes:
                            vector[size-2] += 1
                        profiles[tuple(vector)] += weight
        assert sum(w for _,w in shapes) == 1
        catalog[n] = shapes
        if n in hosts:
            counts[n] = len(shapes)
            laws[n] = profiles
    return counts,laws


def independent_observations(n):
    from math import comb
    zeta = arb.pi()**2 / 6
    l = arb(n).log()
    harmonic = list(accumulate((arb(1)/i for i in range(1,n))))
    table = {}
    for j in range(2,n+1):
        # j(j-1) = 2 times the number of leaf pairs of that size.
        mu = n*harmonic[j-2] / (2*comb(j,2)*zeta)
        h = arb(j).log()
        for r in range(1,n//j+1):
            root = arb(r).sqrt()
            z = r/mu.sqrt() - mu.sqrt()
            assert z < 0 or z > 0
            signed = int(z < 0)
            shift = (arb(r)/mu).log() + (j*harmonic[j-2]/((j-1)*h)).log()
            table[j,r] = root, (h/l, 2*root.log()/l, signed, signed*h/l,
                                 abs(shift).min(arb(1)), abs(z))
    return table


def verify_ordinary(row, profiles):
    n = row["leaves"]
    assert len(profiles) == row["count_profiles"]
    digest = sha256()
    cells = independent_observations(n)
    expectations = [arb(0) for _ in range(6)]
    second = raw_sign = raw_total = arb(0)
    for vector, p in sorted(profiles.items()):
        digest.update((json.dumps([vector,str(p)],separators=(",",":"))+"\n").encode())
        used = [cells[j,k] for j,k in enumerate(vector,2) if k]
        weight = sum((w for w,_ in used),arb(0))
        probability = exact_weight(p)
        sign_chance = arb(0)
        for w,observables in used:
            within_tree = w/weight
            for i,value in enumerate(observables):
                expectations[i] += probability*within_tree*value
            sign_chance += within_tree*observables[2]
            raw_sign += probability*w*observables[2]
        second += probability*sign_chance**2
        raw_total += probability*weight
    assert digest.hexdigest() == row["exact_count_profile_law_sha256"]
    expected_names = ("log_size","log_multiplicity","residual_nonpositive",
                      "log_size_times_residual_nonpositive","clipped_fine_discrepancy","absolute_gaussian_mark")
    for k,v in zip(expected_names,expectations,strict=True):
        within(v,row["ordinary_tree_then_sample"][k])
    within(second-expectations[2]**2,row["tree_variance_of_conditional_sign_probability"])
    within(raw_sign/raw_total,row["sign_probability_after_weighting_trees_by_mass"])
    within(raw_total,row["expected_square_root_mass"])


def curve(t):
    # Substitute sqrt(2x)=v in the integral. The kth term integrates v^(2k+2).
    c = 1/(arb.pi()*arb(3).sqrt())
    # 1/(3 sqrt(2 zeta(2))) = 1/(sqrt(3) pi).
    partial = sum((arb(-t)**k/(factorial(k)*(2*k+3)) for k in range(101)),arb(0))
    remainder = arb(abs(t)).exp()*arb(abs(t))**101/factorial(101)
    return 3*c*arb(t).exp()*(partial+arb(0,remainder)), 3*c/2


def verify_large(data):
    rows = {r["leaves"]:r for r in data["finite_absolute_marks"]}
    powers = {r["leaves"]:r for r in data["finite_expected_powers"]}
    hosts = sorted(rows)
    weights = [None,None]+[root_weights(i) for i in range(2,max(hosts)+1)]
    distributions = {}
    hist, _ = marked_subsets(hosts,weights,marginals=distributions)
    zeta = arb.pi()**2/6
    cells_checked = 0
    for n in hosts:
        l = arb(n).log()
        scale = (n*l**3).sqrt()
        cut = rows[n]["size_cutoff"]
        assert cut**2 <= n*l < (cut+1)**2
        for t in (-2,0,2):
            weighted = sum((cnt*(arb(k).log()*(arb(1)/2+t/l)).exp()
                            for k,cnt in enumerate(hist[n]) if k),arb(0))
            row = powers[n]["at_tilt"][str(t)]
            within(weighted/scale,row["normalized_expected_power"])
            f,boundary = curve(t)
            within(f,data["critical_curve"][str(t)]["limit"])
            within(t*f+boundary,data["critical_curve"][str(t)]["loglog_coefficient"])
            within(f+(t*f+boundary)*l.log()/l,row["limit_plus_loglog_term"])
        mu = n/(2*zeta)
        inner = outer = mass = arb(0)
        for j in range(2,n+1):
            prob = distributions[n,j]
            assert sum(prob,arb(0)).contains(1)
            for k,p in enumerate(prob[1:],1):
                w = p*arb(k).sqrt()
                mass += w
                noise = abs(k/mu.sqrt()-mu.sqrt())
                if j > cut:
                    outer += w*noise
                else:
                    inner += w*noise
                cells_checked += 1
            mu = (j*(j-1)*mu + n/(zeta*j))/(j*(j+1))
        within(inner/scale,rows[n]["inner_expected_absolute_numerator_over_scale"])
        within(outer/scale,rows[n]["outer_expected_absolute_numerator_over_scale"])
        within((inner+outer)/mass,rows[n]["mean_absolute_mark_after_weighting_trees_by_mass"])

        # A uniform tagged leaf counts each size-j node with probability j/n.
        # The backward recursion is independent of the whole-tree count probabilities.
        rewards = [arb(0)]*(n+1)
        h = arb(0)
        for s in range(2,n+1):
            h += arb(1)/(s-1)
            if s <= cut:
                continue
            intensity = n*h/(zeta*s*(s-1))
            rewards[s] = n/(s*intensity.sqrt()) + sum(
                (rewards[i]/(s-i) for i in range(1,s)),arb(0))/h
        within(rewards[n]/scale,rows[n]["linear_outer_expectation_over_scale"])
    return cells_checked


def verify(data):
    ctx.prec = 256
    small = data["ordinary_tree_laws"]
    counts,laws = shape_laws({r["leaves"] for r in small})
    for row in small:
        verify_ordinary(row,laws[row["leaves"]])
    ctx.prec = 1024
    marginal_cells = verify_large(data)
    return {
        "unordered_topologies_by_host":dict(sorted(counts.items())),
        "total_unordered_topologies_at_reported_hosts":sum(counts.values()),
        "exact_full_profile_laws_verified":len(small),
        "normalized_tree_statistics_and_mass_comparisons":9*len(small),
        "finite_critical_window_power_enclosures":3*len(data["finite_expected_powers"]),
        "finite_positive_multiplicity_cells_used":marginal_cells,
        "tagged_leaf_outer_reward_checks":len(data["finite_absolute_marks"]),
        "independent_curve_series_verified_at":[-2,0,2],
    }


if __name__ == "__main__":
    print(json.dumps(verify(json.loads(Path(sys.argv[1]).read_text())),indent=2))
