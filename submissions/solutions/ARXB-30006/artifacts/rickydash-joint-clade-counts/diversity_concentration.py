"""Exact concentration and lattice-smoothing statistics of clade-size diversity."""

from collections import defaultdict
from fractions import Fraction
from math import lcm
import json


HOSTS = (16,20,24)


def full_laws(limit):
    # All mask masses for a host share one integer denominator. Fold the
    # oriented root split, preserving the single central term when n is even.
    laws = [{},{0:1}]
    denominators = [1,1]
    harmonic = Fraction(0)
    for n in range(2,limit+1):
        harmonic += Fraction(1,n-1)
        factors = []
        for i in range(1,n//2+1):
            k = n-i
            folded = Fraction(n,i*k*(2 if i==k else 1))/harmonic
            factors.append(folded/(denominators[i]*denominators[k]))
        den = lcm(*(f.denominator for f in factors))
        root = 1 << (n-2)
        masses = defaultdict(int)
        for i,f in enumerate(factors,1):
            coefficient = f.numerator*(den//f.denominator)
            for left,p in laws[i].items():
                base = root|left
                multiplier = coefficient*p
                for right,q in laws[n-i].items():
                    masses[base|right] += multiplier*q
        assert sum(masses.values()) == den
        laws.append(dict(masses))
        denominators.append(den)
    return laws,denominators


def statistics(n, masses, den):
    hist = [0]*n
    for mask,weight in masses.items():
        hist[mask.bit_count()] += weight
    supported = [i for i,w in enumerate(hist) if w]

    def quantile(a,b):
        total = 0
        for i,w in enumerate(hist):
            total += w
            if total*b >= a*den:
                return i
        raise ValueError("empty law")
    half_l1 = sum(abs(x-y) for x,y in zip([0]+hist,hist+[0],strict=True))
    moduli = {}
    for m in (2,3,4):
        counts = [sum(hist[r::m]) for r in range(m)]
        moduli[str(m)] = str(Fraction(sum(abs(m*w-den) for w in counts),2*m*den))
    return {"leaves":n,"distinct_size_masks":len(masses),
            "diversity_pmf":{str(k):str(Fraction(hist[k],den)) for k in supported},
            "quartiles":[quantile(1,4),quantile(1,2),quantile(3,4)],
            "max_atom":str(Fraction(max(hist),den)),
            "modal_counts":[k for k in supported if hist[k]==max(hist)],
            "unit_shift_total_variation":str(Fraction(half_l1,2*den)),
            "total_variation_to_uniform_modulo":moduli}


if __name__ == "__main__":
    laws,den = full_laws(max(HOSTS))
    print(json.dumps({"finite":[statistics(n,laws[n],den[n]) for n in HOSTS]},indent=2))
