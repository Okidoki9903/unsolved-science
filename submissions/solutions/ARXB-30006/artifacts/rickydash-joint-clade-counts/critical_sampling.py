"""Finite critical multiplicity sampling, with a fresh normalization on each tree."""

from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import json
from math import factorial

from flint import arb, ctx, fmpq

from finite import count_laws
from size_spectrum import expected_spectra
from verify_growing_counts import enclose


HERE = Path(__file__).resolve().parent
HOSTS = (8, 12, 16, 18)
TILTS = (-2, 0, 2)
METRICS = (
    "log_size", "log_multiplicity", "residual_nonpositive",
    "log_size_times_residual_nonpositive", "clipped_fine_discrepancy", "absolute_gaussian_mark",
)


def ball(rational):
    return arb(fmpq(rational.numerator, rational.denominator))


def critical_curve(t):
    """Beta(1, 3/2) exponential series and a uniform Taylor tail on [-2,2]."""
    constant = 1 / (3 * (2 * arb(2).zeta()).sqrt())
    term, series = arb(1), arb(1)
    for k in range(1, 101):
        term *= arb(2*t) / (2*k+3)
        series += term
    tail = arb(2).exp() * 2**101 / factorial(101)
    f = constant * (series + arb(0, tail))
    return f, t*f + 3*constant/2


def observations(n):
    log_n = arb(n).log()
    zeta = arb(2).zeta()
    harmonic = Fraction(0)
    data = {}
    for j in range(2, n+1):
        harmonic += Fraction(1, j-1)
        intensity = ball(harmonic * Fraction(n, j*(j-1))) / zeta
        size = arb(j).log() / log_n
        for count in range(1, n//j+1):
            r = arb(count)
            noise = (r-intensity) / intensity.sqrt()
            assert noise > 0 or noise < 0
            sign = int(noise < 0)
            discrepancy = abs((j*j*r*zeta/(n*arb(j).log())).log()).min(arb(1))
            data[j,count] = (r.sqrt(), (size, r.log()/log_n, sign, size*sign, discrepancy, abs(noise)))
    return data


def ordinary(n, profiles):
    marks = observations(n)
    averages = [arb(0) for _ in METRICS]
    sign_second, sign_numerator, mass_mean = arb(0), arb(0), arb(0)
    digest = sha256()
    for profile, probability in sorted(profiles.items()):
        line = json.dumps([profile[:n-1], str(probability)],separators=(",",":"))
        digest.update((line+"\n").encode())
        p = ball(probability)
        weight = arb(0)
        numerators = [arb(0) for _ in METRICS]
        for j, count in enumerate(profile, 2):
            if count == 0:
                continue
            mass, values = marks[j,count]
            weight += mass
            for i,value in enumerate(values):
                numerators[i] += mass * value
        assert weight > 0
        for i, numerator in enumerate(numerators):
            averages[i] += p * numerator / weight
        sign_second += p * (numerators[2]/weight)**2
        sign_numerator += p * numerators[2]
        mass_mean += p * weight
    return {
        "leaves": n,
        "count_profiles": len(profiles),
        "exact_count_profile_law_sha256": digest.hexdigest(),
        "ordinary_tree_then_sample": {k:enclose(v,10) for k,v in zip(METRICS,averages,strict=True)},
        "tree_variance_of_conditional_sign_probability": enclose(sign_second-averages[2]**2,10),
        "sign_probability_after_weighting_trees_by_mass": enclose(sign_numerator/mass_mean,10),
        "expected_square_root_mass": enclose(mass_mean,10),
    }


def finite_powers(rows):
    output = []
    for record in rows:
        n = record["leaves"]
        l = arb(n).log()
        normalizer = arb(n).sqrt() * l * l.sqrt()
        result = {}
        for t in TILTS:
            expected = arb(0)
            for r, (a,b) in enumerate(record["expected_sizes_by_multiplicity_from_1"],1):
                mass = arb(a).union(arb(b))
                expected += mass * arb(r).sqrt() * (t*arb(r).log()/l).exp()
            f, coefficient = critical_curve(t)
            result[str(t)] = {
                "normalized_expected_power":enclose(expected/normalizer,9),
                "limit_plus_loglog_term":enclose(f+coefficient*l.log()/l,9),
            }
        output.append({"leaves":n, "at_tilt":result})
    return output


def absolute_marks(hosts):
    marginal = {}
    expected_spectra(hosts, marginals=marginal)
    zeta = arb(2).zeta()
    records = []
    for n in hosts:
        l = arb(n).log()
        a = arb(n).sqrt() * l * l.sqrt()
        cutoff = int((n*l).sqrt().floor().unique_fmpz())
        harmonic = Fraction(0)
        base_mass = inner = outer = linear = arb(0)
        for j in range(2,n+1):
            harmonic += Fraction(1,j-1)
            intensity = ball(harmonic)*n / (zeta*j*(j-1))
            root = intensity.sqrt()
            for r,p in enumerate(marginal[n,j][1:],1):
                weight = p * arb(r).sqrt()
                base_mass += weight
                deviation = weight * abs(r-intensity)/root
                if j <= cutoff:
                    inner += deviation
                else:
                    outer += deviation
                    linear += p*r/root
        records.append({
            "leaves":n, "size_cutoff":cutoff,
            "inner_expected_absolute_numerator_over_scale":enclose(inner/a,10),
            "outer_expected_absolute_numerator_over_scale":enclose(outer/a,10),
            "linear_outer_expectation_over_scale":enclose(linear/a,10),
            "mean_absolute_mark_after_weighting_trees_by_mass":enclose((inner+outer)/base_mass,10),
        })
    return records


def calculate():
    ctx.prec = 192
    laws = count_laws(max(HOSTS))
    archived = json.loads((HERE / "results/size-spectrum.json").read_text())
    curve = {}
    for t in TILTS:
        f,c = critical_curve(t)
        curve[str(t)] = {"limit":enclose(f,12),"loglog_coefficient":enclose(c,12)}
    return {
        "model":"critical beta-splitting tree, internal clades including the root",
        "critical_curve":curve,
        "ordinary_tree_laws":[ordinary(n,laws[n]) for n in HOSTS],
        "finite_expected_powers":finite_powers(archived["finite"]),
        "finite_absolute_marks":absolute_marks([r["leaves"] for r in archived["finite"]]),
    }


if __name__ == "__main__":
    print(json.dumps(calculate(),indent=2))
