"""Second-order size diversity, certified finite trees and Poisson comparisons."""

from fractions import Fraction
import json
from math import factorial
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory, TemporaryFile

from flint import arb, arb_poly, arb_series, ctx

from certify import frequencies
from growing_counts import decimal_bounds


HOSTS = (32, 64, 128, 256, 512, 1024)
OBSERVABLES = ("diversity", "singletons", "doubletons")
UNIT = 1 << 60
TAIL_CUTOFF = 1 << 18


def bounds(x):
    return decimal_bounds(x, digits=9)


def true_spectra():
    """Generate exact dyadic intervals for oriented split weights folded by symmetry."""
    with TemporaryDirectory() as tmp, TemporaryFile(mode="w+") as weights:
        exe = Path(tmp) / "finite-diversity"
        src = Path(__file__).with_name("finite_diversity.cpp")
        subprocess.run(["g++", "-O3", "-std=c++17", str(src), "-o", str(exe)], check=True)
        limit = max(HOSTS)
        print(limit, file=weights)
        h = Fraction(0)
        for s in range(2, limit + 1):
            h += Fraction(1, s - 1)
            numerator = UNIT * s * h.denominator
            for i in range(1, s // 2 + 1):
                j = s - i
                denominator = h.numerator * i * j * (2 if i == j else 1)
                lo, remainder = divmod(numerator, denominator)
                print(lo, lo + (remainder != 0), file=weights)
        weights.seek(0)
        result = subprocess.run([str(exe)], stdin=weights, capture_output=True, text=True, check=True)
    values = {}
    for line in result.stdout.splitlines():
        s, *endpoints = map(int, line.split())
        assert len(endpoints) == 6
        values[s] = {}
        for k, name in enumerate(OBSERVABLES):
            lo, hi = endpoints[2*k:2*k+2]
            assert 0 <= lo <= hi <= UNIT * (s - 1)
            values[s][name] = arb(lo).union(arb(hi)) / UNIT
    assert tuple(values) == HOSTS
    return values


def independent_intensity_spectra(zeta):
    """Infinite sums using the exact remaining first moment and an explicit quadratic error."""
    totals = {n: [arb(0), arb(0), arb(0)] for n in HOSTS}
    harmonic = reciprocal_squares = arb(1)
    for j in range(2, TAIL_CUTOFF + 1):
        x = HOSTS[0] * harmonic / (zeta * j * (j - 1))
        zero = (-x).exp()
        for n in HOSTS:
            one = x * zero
            row = totals[n]
            row[0] += 1 - zero
            row[1] += one
            row[2] += x * one / 2
            x *= 2
            zero = zero * zero
        harmonic += arb(1) / j
        reciprocal_squares += arb(1) / j**2
    for n in HOSTS:
        first = n * (harmonic / TAIL_CUTOFF + zeta - reciprocal_squares) / zeta
        largest = n * harmonic / (zeta * TAIL_CUTOFF * (TAIL_CUTOFF + 1))
        row = totals[n]
        row[0] += (first * (1 - largest / 2)).union(first)
        row[1] += (first * (1 - largest)).union(first)
        row[2] += arb(0).union(first * largest / 2)
    return totals


def coefficients():
    half = arb(1) / 2
    derivatives = {}
    for r in (1, 2):
        series = arb_series([r - half, arb(1)], prec=3).gamma()
        derivatives[r] = (series[0], series[1], 2 * series[2])
    out = {"diversity": (
        arb.pi().sqrt(), -derivatives[1][1] / 4, -derivatives[2][2] / 16
    )}
    for r, name in ((1, "singletons"), (2, "doubletons")):
        g, gp, gpp = derivatives[r]
        denominator = arb(2 * factorial(r))
        out[name] = (g / denominator, (g/2 - gp/4) / denominator,
                     (g/4 - gpp/32) / denominator)
    return out


def finite_marginal(n, j, zeta):
    """Actual PGF and an a priori computable comparison from the proof."""
    inv = [arb(0)] + [arb(1)/s for s in range(1, n+1)]
    h = [arb(0)]
    for v in inv[1:]:
        h.append(h[-1] + v)
    phi = h[j-1] / (zeta * j * (j-1))
    means = [s * x for s, x in enumerate(frequencies(n, j, h, inv))]
    residual = [mean - s*phi for s, mean in enumerate(means)]
    boundary = [arb(0) for _ in range(n+1)]
    for s in range(1, j):
        x = s * phi
        boundary[s] = x*x * (-x).exp()
    x = j*phi
    boundary[j] = 1 - (-x).exp() * (1-x+x*x)

    pgf = [arb_poly([v]) for v in inv[:j]] + [arb_poly([0, inv[j]])]
    budget = [arb(0) for _ in range(n+1)]
    for s in range(j+1, n+1):
        poly = arb_poly()
        inherited = cross = arb(0)
        for i in range(1, s//2+1):
            k = s-i
            fold = 1 if i == k else 2
            weight = fold * s * inv[i] * inv[k] / (2 * h[s-1])
            poly += fold * pgf[i] * pgf[k]
            cross += weight * residual[i] * residual[k]
            inherited += weight * (budget[i] + budget[k] + boundary[i] + boundary[k]
                                   + 2 * boundary[i] * boundary[k])
        budget[s] = inherited + 2*abs(cross)
        pgf.append(poly * (1 / (2 * h[s-1])))
    law = [n*p for p in pgf[n].coeffs()]
    assert len(law) == n//j + 1 and sum(law, arb(0)).contains(1)
    assert (sum(k*p for k, p in enumerate(law)) - means[n]).contains(0)
    poisson = (-means[n]).exp()
    common = arb(0)
    for k, p in enumerate(law):
        common += (p + poisson - abs(p-poisson)) / 2
        poisson *= means[n] / (k+1)
    distance = 1 - common
    e = residual[n]
    final_bound = budget[n] + e * (1 - (-e).exp())
    assert distance <= final_bound
    return {"size": j, "count_mean": bounds(means[n]), "actual_tv_to_poisson": bounds(distance),
            "computed_upper_bound": bounds(final_bound)}


def report():
    ctx.prec = 160
    zeta = arb(2).zeta()
    gamma = arb.const_euler()
    explicit_constant = 3*gamma + (2/zeta).log()
    truth = true_spectra()
    proxy = independent_intensity_spectra(zeta)
    orders = coefficients()
    hosts = {}
    for n in HOSTS:
        log_n = arb(n).log()
        h = -(-2*zeta*(-2*gamma).exp()/n).lambertw(-1) / 2
        b = (n*h/zeta).sqrt()
        assert (b.log() + gamma - h).contains(0)
        leading = (3*n*log_n/arb.pi()).sqrt()
        corrected = leading * (1 + (log_n.log() + explicit_constant)/(2*log_n))
        predictions = {}
        for name, (a0, a1, a2) in orders.items():
            predictions[name] = [bounds(b*a0), bounds(b*(a0+a1/h)), bounds(b*(a0+a1/h+a2/h**2))]
        hosts[str(n)] = {
            "tree_expectations": {key: bounds(v) for key,v in truth[n].items()},
            "ratios_of_tree_expectations": {
                key: bounds(truth[n][key]/truth[n]["diversity"]) for key in ("singletons","doubletons")
            },
            "infinite_intensity_sums": {key: bounds(v) for key,v in zip(OBSERVABLES,proxy[n])},
            "explicit_leading_diversity": bounds(leading), "explicit_corrected_diversity": bounds(corrected),
            "implicit_scale_b": bounds(b), "implicit_terms_through_orders_0_1_2": predictions,
        }
        if n >= 128:
            target = int(((3*n*log_n).sqrt()/arb.pi()).floor().unique_fmpz())
            hosts[str(n)]["marginal_witness"] = finite_marginal(n, target, zeta)
    return {"explicit_logarithmic_constant": bounds(explicit_constant),
            "intensity_sum_cutoff": TAIL_CUTOFF,
            "implicit_coefficients_orders_0_1_2": {k: [bounds(v) for v in c] for k,c in orders.items()},
            "hosts": hosts}


if __name__ == "__main__":
    print(json.dumps(report(), indent=2))
