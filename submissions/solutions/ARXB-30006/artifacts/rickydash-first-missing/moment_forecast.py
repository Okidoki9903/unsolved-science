"""Finite-moment corrections to the full smallest-missing-clade distribution."""
import argparse
from fractions import Fraction as Q
import json
from math import factorial

from all_sizes import shape_masses
from finite_forecast import exp_negative, outward
from finite_probability import atom_bounds, decimal_band, decode, encode


ZERO = (Q(0), Q(0))
ONE = (Q(1), Q(1))


def product(x, y):
    values = (x[0]*y[0], x[0]*y[1], x[1]*y[0], x[1]*y[1])
    return outward(min(values), max(values))


def scaled(x, factor):
    if factor < 0:
        return x[1]*factor, x[0]*factor
    return x[0]*factor, x[1]*factor


def multiply_series(left, right, order):
    result = []
    for degree in range(order+1):
        terms = [product(left[i], right[degree-i]) for i in range(degree+1)]
        result.append(outward(sum(a for a,_ in terms), sum(b for _,b in terms)))
    return result


def binomial_moments(j, hosts, order, bits=106):
    """Positive enclosures for E[binom(N,j')] at every requested host, through j'=order."""
    if j < 2 or not hosts or min(hosts) < 1 or order < 0:
        raise ValueError("a valid target, nonempty positive hosts, and nonnegative order are required")
    maximum = max(hosts)
    unit = 1 << bits
    max_row = 2*unit*(1+maximum)**order
    width = (maximum*max_row**2).bit_length()//8 + 1
    low_digits_mask = (1 << (8*width*(order+1)))-1
    lower_rows, upper_rows = [0], [0]
    h = Q(0)
    result = {}
    for r in range(1,maximum+1):
        if r <= j:
            lower, upper = [0]*(order+1), [0]*(order+1)
            if r == j and order:
                lower[1], upper[1] = unit//r, (unit+r-1)//r
        else:
            totals = []
            for rows in (lower_rows,upper_rows):
                total = 2*sum(rows[i]*rows[r-i] for i in range(1,(r+1)//2))
                if r % 2 == 0:
                    total += rows[r//2]**2
                totals.append(decode(total & low_digits_mask,order,width))
            lower_h = (unit*h.numerator)//h.denominator
            upper_h = -((-unit*h.numerator)//h.denominator)
            lower = [value//(2*upper_h) for value in totals[0]]
            upper = [(value+2*lower_h-1)//(2*lower_h) for value in totals[1]]
        # The degree-zero moment before normalizing by r is exactly one.
        lower[0], upper[0] = unit//r, (unit+r-1)//r
        assert sum(upper) <= max_row
        assert all(a <= b for a,b in zip(lower,upper))
        lower_rows.append(encode(lower,width))
        upper_rows.append(encode(upper,width))
        if r in hosts:
            result[r] = [(Q(r*a,unit), Q(r*b,unit)) for a,b in zip(lower,upper)]
            result[r][0] = ONE
        h += Q(1,r)
    return result


def derivative_series(masses, t, order):
    """Taylor coefficients F^(s)(t)/s!, obtained as a product over shape types."""
    result = [ONE]+[ZERO]*order
    for p,count in masses.items():
        absence = exp_negative(t[1]*p)[0], exp_negative(t[0]*p)[1]
        factor = [(1-absence[1], 1-absence[0])]
        for s in range(1,order+1):
            factor.append(scaled(absence, (-1)**(s+1)*p**s/factorial(s)))
        while count:
            if count % 2:
                result = multiply_series(result, factor, order)
            count //= 2
            if count:
                factor = multiply_series(factor, factor, order)
    return result


def charlier_coefficients(moments, order):
    t = moments[1]
    exponential = [ONE]
    negative_t = scaled(t,-1)
    for i in range(1,order+1):
        exponential.append(scaled(product(exponential[-1],negative_t),Q(1,i)))
    coefficients = multiply_series(moments,exponential,order)
    coefficients[0] = ONE
    if order:
        coefficients[1] = ZERO  # the expansion is centered at the exact mean
    return coefficients


def raw_tails(masses, moments, order):
    terms = derivative_series(masses, moments[1], order)
    coefficients = charlier_coefficients(moments, order)
    values = []
    lo = hi = Q(0)
    for s in range(order+1):
        a,b = scaled(product(coefficients[s],terms[s]),factorial(s))
        lo, hi = outward(lo+a,hi+b)
        values.append((lo,hi))
    return values


def next_tail(previous, raw):
    # The probability tails are nonincreasing. Clipping and running minima
    # preserve any uniform absolute error bound against such a sequence.
    return (max(0,min(previous[0],raw[0])), max(0,min(previous[1],raw[1])))


def cutoff(convention, n):
    j = 3
    while sum(shape_masses(convention,j).values()) <= n//j:
        j += 1
    return j


def distribution(convention, n, order, through=None):
    if n < 2 or order < 0 or (through is not None and through < 3):
        raise ValueError("at least two host leaves, nonnegative order and last size at least three required")
    last = cutoff(convention,n)
    limit = last if through is None else min(last,through)
    previous = ONE
    atoms = {}
    for j in range(3,limit+1):
        if j == last:
            current = ZERO
        else:
            moments = binomial_moments(j,{n},max(1,order))[n]
            raw = raw_tails(shape_masses(convention,j),moments,order)[order]
            current = next_tail(previous,raw)
        atoms[j] = decimal_band(atom_bounds(previous,current))
        previous = current
    return {"host_leaves":n, "child_order":convention, "order":order, "atoms":atoms,
            "mass_above_last_reported_size":decimal_band(previous)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("convention", choices=("ordered","unordered"))
    parser.add_argument("leaves", type=int)
    parser.add_argument("order", type=int)
    parser.add_argument("--through", type=int)
    args = parser.parse_args()
    print(json.dumps(distribution(args.convention,args.leaves,args.order,args.through),indent=2))
