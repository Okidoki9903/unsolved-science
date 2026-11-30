"""Calculate ideal transit-window selection for a circular Solar System analog."""

import json
from fractions import Fraction
from itertools import pairwise
from math import asin, atan2, ceil, cos, hypot, pi, radians, sin, tau


# Semimajor axis (AU), inclination and node (degrees), diameter (km), period (days).
# JPL approximate positions table 1, J2000 rows. Earth uses the Earth–Moon barycenter.
# NASA Planetary Fact Sheet supplies diameter and period.
PLANETS = {
    "Mercury": (0.38709927, 7.00497902, 48.33076593, 4879, "88.0"),
    "Venus": (0.72333566, 3.39467605, 76.67984255, 12104, "224.7"),
    "Earth": (1.00000261, -0.00001531, 0.0, 12756, "365.2"),
    "Mars": (1.52371034, 1.84969142, 49.55953891, 6792, "687.0"),
    "Jupiter": (5.20288700, 1.30439695, 100.47390909, 142984, "4331"),
    "Saturn": (9.53667594, 2.48599187, 113.66242448, 120536, "10747"),
    "Uranus": (19.18916464, 0.77263783, 74.01692503, 51118, "30589"),
    "Neptune": (30.06992276, 1.77004347, 131.78422574, 49528, "59800"),
}
AU_KM = 149597870.7
SUN_RADIUS_KM = 695700
YEAR_DAYS = Fraction("365.25")
EARTH_BIT = 1 << list(PLANETS).index("Earth")
JUPITER_BIT = 1 << list(PLANETS).index("Jupiter")
MIN_TRANSITS = 3


def planet_geometry(coplanar=False):
    output = []
    for axis, inclination, node, diameter, _ in PLANETS.values():
        i, omega = radians(inclination), radians(node)
        normal = (0, 0, 1) if coplanar else (sin(i) * sin(omega), -sin(i) * cos(omega), cos(i))
        half_width = (SUN_RADIUS_KM + diameter / 2) / (axis * AU_KM)
        output.append((normal, half_width))
    return output


def geometry_distribution(longitudes, coplanar=False):
    """For each longitude integrate latitude analytically between zone edges."""
    planets = planet_geometry(coplanar)
    histogram = [0.0] * (1 << len(planets))
    for j in range(longitudes):
        longitude = tau * (j + 0.5) / longitudes
        c, s = cos(longitude), sin(longitude)
        terms = [(nx * c + ny * s, nz, width) for (nx, ny, nz), width in planets]
        boundaries = [-pi / 2, pi / 2]
        for horizontal, vertical, width in terms:
            amplitude = hypot(horizontal, vertical)
            assert amplitude > width
            offset = atan2(horizontal, vertical)
            angle = asin(width / amplitude)
            for root in (angle - offset, -angle - offset):
                # These tilts keep the other sine roots outside [-pi/2, pi/2].
                assert abs(offset) + angle < pi / 2
                boundaries.append(root)
        for left, right in pairwise(sorted(boundaries)):
            latitude = (left + right) / 2
            cl, sl = cos(latitude), sin(latitude)
            mask = sum(1 << index for index, (h, v, width) in enumerate(terms) if abs(h * cl + v * sl) < width)
            histogram[mask] += (sin(right) - sin(left)) / (2 * longitudes)
    assert abs(sum(histogram) - 1) < 1e-11
    for index, (_, width) in enumerate(planets):
        measured = sum(weight for mask, weight in enumerate(histogram) if mask & (1 << index))
        assert abs(measured - width) < 2e-8
    return histogram


def exact_phase_histogram(period, visits):
    """Count conjunctions in half-open visit intervals for uniform phase."""
    breakpoints = sorted({Fraction(0), period, *(end % period for visit in visits for end in visit)})
    weights = {}
    for left, right in pairwise(breakpoints):
        phase = (left + right) / 2
        count = sum(ceil((end - phase) / period) - ceil((start - phase) / period) for start, end in visits)
        weights[count] = weights.get(count, Fraction(0)) + (right - left) / period
    assert sum(weights.values()) == 1
    assert sum(count * weight for count, weight in weights.items()) == sum(b - a for a, b in visits) / period
    return dict(sorted(weights.items()))


def verify_phase_histogram(period, visits, histogram):
    """Check against direct enumeration of conjunctions on a uniform phase grid."""
    resolution = 4096
    float_visits = [(float(start), float(end)) for start, end in visits]
    float_period = float(period)
    cycles = ceil(max(end for _, end in float_visits) / float_period)
    frequencies = {}
    for j in range(resolution):
        phase = float_period * (j + 0.5) / resolution
        n = sum(any(start <= phase + k * float_period < end for start, end in float_visits) for k in range(cycles))
        frequencies[n] = frequencies.get(n, 0) + 1
    for count in histogram.keys() | frequencies.keys():
        reference = histogram.get(count, 0)
        observed = Fraction(frequencies.get(count, 0), resolution)
        assert abs(reference - observed) <= (2 * len(visits) + 1) / resolution


def selected_architectures(geometry, probabilities):
    """Mix independent orbital phases conditional on each viewpoint."""
    outcomes = [0.0] * len(geometry)
    for visible_mask, area in enumerate(geometry):
        if area == 0:
            continue
        distribution = {0: area}
        for index, chance in enumerate(probabilities):
            bit = 1 << index
            if visible_mask & bit:
                distribution = {
                    key: value
                    for mask, weight in distribution.items()
                    for key, value in ((mask, weight * (1 - chance)), (mask | bit, weight * chance))
                }
        for mask, weight in distribution.items():
            outcomes[mask] += weight
    assert abs(sum(outcomes) - 1) < 1e-11
    return outcomes


def metrics(outcomes):
    earth = sum(weight for mask, weight in enumerate(outcomes) if mask & EARTH_BIT)
    jupiter = sum(weight for mask, weight in enumerate(outcomes) if mask & JUPITER_BIT)
    joint = sum(weight for mask, weight in enumerate(outcomes) if mask & (EARTH_BIT | JUPITER_BIT) == (EARTH_BIT | JUPITER_BIT))
    return {
        "at_least_one_planet": sum(outcomes[1:]),
        "at_least_two_planets": sum(weight for mask, weight in enumerate(outcomes) if mask.bit_count() >= 2),
        "at_least_three_planets": sum(weight for mask, weight in enumerate(outcomes) if mask.bit_count() >= 3),
        "earth": earth,
        "jupiter": jupiter,
        "earth_and_jupiter": joint,
        "jupiter_given_earth": joint / earth,
    }


def observe(geometry, visits):
    schedules = tuple((year_start * YEAR_DAYS, year_end * YEAR_DAYS) for year_start, year_end in visits)
    weights = {}
    for name, (_, _, _, _, period_days) in PLANETS.items():
        period = Fraction(period_days)
        phase_histogram = exact_phase_histogram(period, schedules)
        verify_phase_histogram(period, schedules, phase_histogram)
        weights[name] = sum((weight for count, weight in phase_histogram.items() if count >= MIN_TRANSITS), Fraction(0))
    outcomes = selected_architectures(geometry, [float(weight) for weight in weights.values()])
    return {
        "intervals_in_julian_years": [[str(start), str(end)] for start, end in visits],
        "phase_acceptance_exact": {name: str(weight) for name, weight in weights.items()},
        "probabilities": metrics(outcomes),
    }


def main():
    step_counts = [4096, 8192, 16384]
    refinements = [geometry_distribution(count) for count in step_counts]
    precision = {str(count): metrics(weights) for count, weights in zip(step_counts, refinements, strict=True)}
    base = refinements[-1]
    coplanar = geometry_distribution(1, coplanar=True)
    widths = [width for _, width in planet_geometry()]
    expected_joint = min(widths[list(PLANETS).index(name)] for name in ("Earth", "Jupiter"))
    assert abs(metrics(coplanar)["earth_and_jupiter"] - expected_joint) < 1e-14
    assert max(abs(x - y) for x, y in zip(refinements[-2], base, strict=True)) < 1e-8

    examples = {"four_continuous": [(0, 4)], "six_continuous": [(0, 6)], "thirty_continuous": [(0, 30)]}
    examples.update({f"three_visits_every_{s}_years": [(0, 2), (s, s + 2), (2 * s, 2 * s + 2)] for s in range(10, 14)})
    examples["same_exposure_same_span_moved_middle_visit"] = [(0, 2), (10, 12), (24, 26)]
    jupiter_period = Fraction(PLANETS["Jupiter"][-1]) / YEAR_DAYS
    examples["three_visits_at_jupiter_period"] = [(k * jupiter_period, k * jupiter_period + 2) for k in range(3)]
    results = {name: observe(base, visits) for name, visits in examples.items()}
    aligned = results["three_visits_every_12_years"]["phase_acceptance_exact"]["Jupiter"]
    shifted = results["same_exposure_same_span_moved_middle_visit"]["phase_acceptance_exact"]["Jupiter"]
    optimal = results["three_visits_at_jupiter_period"]["phase_acceptance_exact"]["Jupiter"]
    assert Fraction(aligned) == (2 - 2 * (12 - jupiter_period)) / jupiter_period
    assert Fraction(shifted) == 0
    assert Fraction(optimal) == 6 / (MIN_TRANSITS * jupiter_period)
    output = {
        "planet_inputs": PLANETS,
        "strict_minimum_conjunctions": MIN_TRANSITS,
        "geometric_convergence": precision,
        "coplanar_geometry_control": metrics(coplanar),
        "six_year_three_event_jupiter_phase_upper_bound_exact": optimal,
        "window_cases": results,
    }
    print(json.dumps(output, indent=2))


if __name__ == "__main__":
    main()
