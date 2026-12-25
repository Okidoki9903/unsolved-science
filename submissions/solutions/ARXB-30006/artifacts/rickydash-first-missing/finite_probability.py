"""Finite enclosures for the first missing clade, using positive integer polynomials."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from math import comb, lcm

from check import ordered
from unordered import mass_classes

HOSTS = (256, 512, 1000)
# Certified against the defining threshold tests in finite_forecast.py.
TARGETS = {"ordered": (5,5,5), "unordered": (5,6,6)}


def encode(coefficients, width):
    return int.from_bytes(b"".join(c.to_bytes(width, "little") for c in coefficients), "little")


def decode(value, degree, width):
    raw = value.to_bytes((degree+1)*width, "little")
    return [int.from_bytes(raw[i:i+width],"little") for i in range(0,len(raw),width)]


def count_enclosures(k, hosts, bits=76):
    """L[r,j]/S <= P(N[r,k]=j)/r. No signed or floating-point convolutions."""
    scale = 1 << bits
    nmax = max(hosts)
    width = (2*bits + nmax.bit_length() + 8)//8
    packed = [0]
    harmonic = Q(0)
    out = {}
    for r in range(1,nmax+1):
        if r <= k:
            coeff = [0]*(1+r//k)
            coeff[int(r==k)] = scale//r
        else:
            total = 2*sum(packed[i]*packed[r-i] for i in range(1,(r+1)//2))
            if r%2==0:
                total += packed[r//2]**2
            cap = -((-scale*harmonic.numerator)//harmonic.denominator)
            coeff = [v//(2*cap) for v in decode(total,r//k,width)]
        assert r*sum(coeff) <= scale
        packed.append(encode(coeff,width))
        if r in hosts:
            out[r] = [Q(r*c,scale) for c in coeff]
        harmonic += Q(1,r)
    return out


@cache
def coupon_data(convention,k):
    classes = Counter(ordered(k).values()) if convention=="ordered" else mass_classes(k)
    den = lcm(*(p.denominator for p in classes))
    return den, {int(den*p):v for p,v in classes.items()}


def coupon_counts(convention,k,maximum):
    denominator, weights = coupon_data(convention,k)
    # Multiply the integer polynomial product (1-z^weight)^multiplicity.
    poly = {0:1}
    for w, count in weights.items():
        nxt = defaultdict(int)
        for size in range(count+1):
            factor = (-1)**size*comb(count,size)
            for exponent,value in poly.items():
                nxt[exponent+size*w] += value*factor
        poly = {a:b for a,b in nxt.items() if b}
    ntypes = sum(weights.values())
    base = [(denominator-i, c) for i,c in poly.items()]
    powers = [pow(i,ntypes) for i,c in base]
    out = [Q(0)]*(maximum+1)
    for m in range(ntypes,maximum+1):
        count = sum(value*c for value,(i,c) in zip(powers,base))
        out[m] = Q(count,denominator**m)
        assert out[m-1] <= out[m] <= 1
        powers = [value*i for value,(i,c) in zip(powers,base)]
    return out


def mixture(probability_lower, full):
    assert len(full) >= len(probability_lower)
    lower = sum(p*f for p,f in zip(probability_lower,full))
    remainder = 1-sum(probability_lower)
    return (lower, min(Q(1),lower+remainder))


def cover_bands():
    requested = defaultdict(set)
    for convention, indices in TARGETS.items():
        for n,k in zip(HOSTS,indices):
            for j in (k-1,k,k+1):
                requested[(convention,j)].add(n)
    hosts_at_size = defaultdict(set)
    for (_,j), ns in requested.items():
        hosts_at_size[j].update(ns)
    counts = {j:count_enclosures(j,ns) for j,ns in hosts_at_size.items()}
    coverage = {}
    for (convention,j), ns in requested.items():
        full = coupon_counts(convention,j,max(ns)//j)
        for n in ns:
            coverage[convention,n,j] = mixture(counts[j][n],full)
    return coverage


def atom_bounds(above,below):
    return max(Q(0),above[0]-below[1]), min(Q(1),above[1]-below[0])


def tv_interval(small, large, forecast_large):
    # TV(P,Q)=1-sum_x min(P(x),Q(x)); Q has just two atoms.
    lo,hi = forecast_large
    lower = 1-min(small[1],1-lo)-min(large[1],hi)
    upper = 1-min(small[0],1-hi)-min(large[0],lo)
    return max(Q(0),lower), min(Q(1),upper)


def decimal_band(band,places=9):
    unit = 10**places
    def display(i):
        whole,part = divmod(i,unit)
        return f"{whole}.{part:0{places}d}"
    lo,hi = band
    return [display(lo.numerator*unit//lo.denominator),display(-((-hi.numerator*unit)//hi.denominator))]


if __name__ == "__main__":
    import json
    from finite_forecast import forecast_interval
    ranges = cover_bands()
    out = {}
    for convention,indices in TARGETS.items():
        for n,k in zip(HOSTS,indices):
            a,b,c = [ranges[convention,n,j] for j in (k-1,k,k+1)]
            small,large = atom_bounds(a,b),atom_bounds(b,c)
            forecast = forecast_interval(convention,n,k)
            out[f"{convention}_{n}"] = {"smaller_size":k, "actual_smaller_mass":decimal_band(small),
                "actual_larger_mass":decimal_band(large),"predicted_larger_mass":decimal_band(forecast),
                "total_variation":decimal_band(tv_interval(small,large,forecast))}
    print(json.dumps(out,indent=2))
