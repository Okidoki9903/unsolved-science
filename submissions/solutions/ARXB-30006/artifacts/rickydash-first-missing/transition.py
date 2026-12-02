"""Asymptotic two-point prediction for the first missing ordered shape."""
import argparse
from decimal import Decimal, localcontext
import json


def pi_value():
    # The arithmetic-geometric mean doubles its correct digits on each step.
    a, b, correction, scale = Decimal(1), 1 / Decimal(2).sqrt(), Decimal(1)/4, 1
    while True:
        midpoint = (a+b)/2
        geometric = (a*b).sqrt()
        correction -= scale*(a-midpoint)**2
        if midpoint in (a,b) or midpoint == geometric:
            return (midpoint+geometric)**2/(4*correction)
        a, b, scale = midpoint, geometric, 2*scale


def prediction(n):
    with localcontext() as ctx:
        ctx.prec = 70
        n = Decimal(n)
        if not n.is_finite() or n < 1 or n != n.to_integral_value():
            raise ValueError("number of leaves must be a positive integer")
        size = 2
        harmonic = Decimal(1)
        intensity = n*3 / pi_value()**2
        log2 = Decimal(2).ln()
        while size < 3 or intensity > 2*(size-2)*log2:
            intensity *= Decimal(size-1)/(2*size*harmonic)
            harmonic += Decimal(1)/size
            size += 1
        x = intensity - (size-2)*log2
        # Beyond these limits the displayed probabilities round to 0 or 1.
        complete = Decimal(0) if x < -6 else Decimal(1) if x > 40 else (-(-x).exp()).exp()
        return {"smaller_size": size, "larger_size": size+1,
                "offset": format(x, ".12f"),
                "asymptotic_mass_at_smaller_size": format(1-complete, ".12f"),
                "asymptotic_mass_at_larger_size": format(complete, ".12f")}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("leaves")
    print(json.dumps(prediction(parser.parse_args().leaves), indent=2))
