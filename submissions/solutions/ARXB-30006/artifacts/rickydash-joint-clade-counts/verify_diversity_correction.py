"""Independent checks for the finite tree law, intensity approximation and expansion."""

import argparse
from fractions import Fraction
import json
from math import comb, factorial
from pathlib import Path

import numpy as np
from flint import arb, arb_poly, ctx, fmpq

from verify_growing_counts import within


NAMES = ("diversity", "singletons", "doubletons")


def rational_ball(x):
    return arb(fmpq(x.numerator, x.denominator))


def overlap(interval, pair, tolerance):
    lo, hi = map(arb, pair)
    assert interval.overlaps(lo.union(hi)), (interval, pair)
    assert interval.rad() * 2 < tolerance and hi - lo < tolerance, (interval, pair)


def outer_float(value, upper):
    nearest = np.float64(float(value))
    return np.longdouble(np.nextafter(nearest, np.inf if upper else -np.inf))


def oriented_tree_bounds(hosts, upper):
    """Compute P(N_{s,j}=r)/s for r=0,1,2 using the full oriented convolution."""
    limit = max(hosts)
    info = np.finfo(np.longdouble)
    assert info.eps <= 2.0**-52 and info.tiny <= 2.0**-1022
    state = np.zeros((3, limit + 1, limit + 1), dtype=np.longdouble)
    harmonic = Fraction(0)
    direction = np.longdouble(np.inf if upper else -np.inf)
    guard = np.longdouble("1e-200")
    results = {}
    for s in range(1, limit + 1):
        inverse = outer_float(Fraction(1, s), upper)
        state[0, s, s + 1:] = inverse
        state[1, s, s] = inverse
        if s == 1:
            continue
        harmonic += Fraction(1, s - 1)
        factor = outer_float(1 / (2 * harmonic), upper)
        cells = state[:, 1:s, 2:s]
        reverse = cells[:, ::-1, :]

        def dot(r, t):
            return np.einsum("ij,ij->j", cells[r], reverse[t],
                             dtype=np.longdouble, optimize=False)

        totals = (dot(0, 0), 2 * dot(0, 1), 2 * dot(0, 2) + dot(1, 1))
        # Every positive sum has <= s products. The bound also covers final rounding,
        # scaling and any subnormals. Each initialized factor is separately outward.
        slack = 8 * (s + 4) * info.eps
        for r, total in enumerate(totals):
            approx = factor * total
            end = (approx * (1 + slack) + guard if upper
                   else approx * (1 - slack) - guard)
            state[r, s, 2:s] = np.clip(np.nextafter(end, direction), 0, inverse)
        if s in hosts:
            sums = []
            for r in range(3):
                vals = state[r, s, 2:s + 1]
                sums.append(s * sum((Fraction(*p.as_integer_ratio()) for p in vals), Fraction(0)))
            results[s] = (s - 1 - sums[0], sums[1], sums[2])
    return results


def tree_checks(rows):
    hosts = tuple(map(int, rows))
    lower = oriented_tree_bounds(hosts, False)
    upper = oriented_tree_bounds(hosts, True)
    prior = json.loads((Path(__file__).parent / "results/size-spectrum.json").read_text())
    previous = {r["leaves"]: r for r in prior["finite"]}
    legacy_checks = 0
    for n in hosts:
        row = rows[str(n)]
        # Diversity is the sum of 1-P(0), so its endpoint directions are reversed.
        values = [rational_ball(min(x, y)).union(rational_ball(max(x, y)))
                  for x, y in zip(lower[n], upper[n], strict=True)]
        assert upper[n][0] <= lower[n][0]
        assert all(lower[n][k] <= upper[n][k] for k in (1, 2))
        for name, value in zip(NAMES, values, strict=True):
            overlap(value, row["tree_expectations"][name], arb("1e-5"))
        for k in (1, 2):
            overlap(values[k] / values[0], row["ratios_of_tree_expectations"][NAMES[k]],
                    arb("1e-5"))
        if n in previous:
            old = previous[n]
            targets = [old["expected_distinct_sizes"], *old["expected_sizes_by_multiplicity_from_1"][:2]]
            for value, pair in zip(values, targets, strict=True):
                overlap(value, pair, arb("1e-5"))
                legacy_checks += 1
    return legacy_checks


def intensity_checks(rows, zeta, cutoff=200000):
    # Recurrence for consecutive intensities, with the total mass normalized to one.
    hosts = tuple(map(int, rows))
    totals = {n: [arb(0), arb(0), arb(0)] for n in hosts}
    phi = 1 / (2 * zeta)
    mass = arb(0)
    for j in range(2, cutoff + 1):
        mass += phi
        for n in hosts:
            x = n * phi
            p0 = (-x).exp()
            totals[n][0] += 1 - p0
            totals[n][1] += p0 * x
            totals[n][2] += p0 * x**2 / 2
        phi = ((j - 1) * phi + 1 / (zeta * j**2)) / (j + 1)
    for n in hosts:
        tail = n * (1 - mass)
        squared = tail * n * phi
        ends = (tail.union(tail - squared / 2), tail.union(tail - squared),
                arb(0).union(squared / 2))
        for k, name in enumerate(NAMES):
            overlap(totals[n][k] + ends[k], rows[str(n)]["infinite_intensity_sums"][name],
                    arb("1e-7"))


def implicit_root(n, zeta, gamma):
    lo, hi = Fraction(1), Fraction(n)
    # The derivative of 2h-log(h) is positive throughout the bracket.
    def equation(v):
        h = rational_ball(v)
        return 2*h - h.log() - (n/zeta).log() - 2*gamma
    assert equation(lo) < 0 < equation(hi)
    for _ in range(130):
        mid = (lo + hi) / 2
        value = equation(mid)
        if value > 0:
            hi = mid
        else:
            assert value < 0
            lo = mid
    return rational_ball(lo).union(rational_ball(hi))


def coefficient_checks(data, zeta):
    gamma = arb.const_euler()
    pi = arb.pi()
    g = pi.sqrt()
    psi = -gamma - 2 * arb(2).log()
    trigamma = pi**2 / 2
    c = {"diversity": [g, -g*psi/4, -g/2*((psi+2)**2+trigamma-4)/16]}
    for r, name in enumerate(NAMES[1:], 1):
        lead = g / (2 * factorial(r))
        c[name] = [lead, lead*(arb(1)/2-psi/4), lead*(arb(1)/4-(psi**2+trigamma)/32)]
        g /= 2
        psi += 2
        trigamma -= 4
    for name, coeffs in c.items():
        for x, pair in zip(coeffs, data["implicit_coefficients_orders_0_1_2"][name], strict=True):
            within(x, pair)
    constant = 3*gamma + arb(2).log() - zeta.log()
    within(constant, data["explicit_logarithmic_constant"])
    for ns, row in data["hosts"].items():
        n = int(ns)
        h = implicit_root(n, zeta, gamma)
        b = (h-gamma).exp()
        within(b, row["implicit_scale_b"])
        logn = arb(n).log()
        leading = (pi*n*logn/(2*zeta)).sqrt()
        within(leading, row["explicit_leading_diversity"])
        within(leading*(1+(logn.log()+constant)/(2*logn)), row["explicit_corrected_diversity"])
        for name, coeffs in c.items():
            estimate = arb(0)
            for k, target in enumerate(row["implicit_terms_through_orders_0_1_2"][name]):
                estimate += b * coeffs[k] / h**k
                within(estimate, target)


def marginal_check(n, row, zeta):
    """Compute binomial moments and invert, then sum local errors over ancestor visits."""
    j = row["size"]
    inv = [arb(0)] + [arb(1)/k for k in range(1, n + 1)]
    harmonic = [arb(0)]
    for x in inv[1:]:
        harmonic.append(harmonic[-1] + x)
    marked = [arb_poly() for _ in range(j)] + [arb_poly([0, inv[j]])]
    for s in range(j + 1, n + 1):
        one = sum((marked[i] * inv[s-i] for i in range(j, s)), arb_poly())
        both = sum((marked[i] * marked[s-i] for i in range(j, s-j+1)), arb_poly())
        marked.append((one + both * (arb(1)/2)) * (1 / harmonic[s-1]))
    moments = [s*p[1] for s, p in enumerate(marked)]
    m = moments[n]
    within(m, row["count_mean"])
    binomial = (n*marked[n] + arb_poly([1])).coeffs()
    pmass = (-m).exp()
    excess = arb(0)
    total = arb(0)
    for k in range(len(binomial)):
        true = sum(((-1)**(r-k)*comb(r, k)*binomial[r] for r in range(k, len(binomial))), arb(0))
        assert true >= 0
        total += true
        excess += (true-pmass).nonnegative_part()
        pmass *= m/(k+1)
    assert total.contains(1)
    within(excess, row["actual_tv_to_poisson"])

    phi = harmonic[j-1] / (zeta * j * (j-1))
    residual = arb_poly([arb(0)] + [moments[s]*inv[s]-phi for s in range(1, n+1)])
    boundary = [arb(0)] * (j+1)
    for s in range(1, j):
        x = s*phi
        boundary[s] = inv[s]*x**2*(-x).exp()
    x = j*phi
    boundary[j] = inv[j]*(1-(1-x*(1-x))*(-x).exp())
    boundary = arb_poly(boundary)
    sibling = residual*residual
    edge = boundary*(arb_poly(inv)+boundary)
    visits = [arb(0) for _ in range(n+1)]
    visits[n] = arb(1)
    accounting = arb(0)
    for s in range(n, j, -1):
        flow = visits[s]/harmonic[s-1]
        # Expected number of these parents is n*visits[s]/s.
        accounting += n*flow*(abs(sibling[s]) + edge[s])
        for i in range(j+1, s):
            visits[i] += flow*inv[s-i]
    e = m-n*phi
    within(accounting+e*(1-(-e).exp()), row["computed_upper_bound"])
    assert excess <= accounting+e*(1-(-e).exp())


def report(path):
    ctx.prec = 256
    data = json.loads(path.read_text())
    rows = data["hosts"]
    zeta = arb.pi()**2 / 6
    previous = tree_checks(rows)
    intensity_checks(rows, zeta)
    coefficient_checks(data, zeta)
    witnesses = 0
    for n, row in rows.items():
        if "marginal_witness" in row:
            marginal_check(int(n), row["marginal_witness"], zeta)
            witnesses += 1
    return {"finite_tree_expectations": 3*len(rows), "ratios_of_expectations": 2*len(rows),
            "overlapping_previous_certificates": previous, "infinite_intensity_sums": 3*len(rows),
            "implicit_expansion_coefficients": 9, "implicit_scale_bisections": len(rows),
            "explicit_and_implicit_predictions": 11*len(rows),
            "binomial_inversions_and_top_down_error_bounds": witnesses}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    print(json.dumps(report(parser.parse_args().certificate), indent=2))
