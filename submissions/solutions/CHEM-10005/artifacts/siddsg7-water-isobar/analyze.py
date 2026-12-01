"""Exact controls for Kell's published 1977 water-isotope volume correlation."""

import json
from fractions import Fraction as F
from math import comb


def poly(*values):
    return tuple(map(F, values))


def scale(polynomial, factor):
    return tuple(c * factor for c in polynomial)


def add(*polynomials):
    degree = max(map(len, polynomials))
    return tuple(sum(p[i] for p in polynomials if i < len(p)) for i in range(degree))


def value(polynomial, t):
    result = F(0)
    for coefficient in reversed(polynomial):
        result = t * result + coefficient
    return result


def bernstein(polynomial, lower, upper):
    """Power coefficients in t converted to Bernstein coefficients on [lower, upper]."""
    n = len(polynomial) - 1
    powers = [sum(polynomial[k] * comb(k, i) * lower**(k - i)
                  for k in range(i, n + 1)) * (upper - lower)**i for i in range(n + 1)]
    return tuple(sum(F(comb(j, i), comb(n, i)) * powers[i] for i in range(j + 1))
                 for j in range(n + 1))


def enclose(polynomial):
    weights = [b for t in range(10, 60) for b in bernstein(polynomial, t, t + 1)]
    return min(weights), max(weights)


# Kell eq. 45, p = 0 and zero tritium and oxygen-17.
TAIL = poly(0, 0, 0, 0, 0, 0, 0, "-4.6064706e-15", "7.0649600e-18")
OXYGEN_TAIL = poly(0, 0, 0, 0, 0, 0, 0, "4.7139486e-15", "-7.2297994e-18")
BASE = add(TAIL, poly("18.018091", "-1.2180767e-3", "162.74383e-6", "-1.7708337e-6",
                      "22.185652e-9", "-207.62281e-12", "1.2926583e-12"))
DEUTERIUM = add(scale(TAIL, -1), poly("0.110806", "-2.7831566e-3", "48.71835e-6",
                "-0.4984752e-6", "0.295791e-9", "73.73169e-12", "-944.3124e-15"))
OXYGEN = add(OXYGEN_TAIL, poly("-0.024770", "0.0096245e-3", "-10.99772e-6",
             "0.5519056e-6", "-13.630708e-9", "183.64296e-12", "-1.3228188e-12"))
CROSS = add(scale(OXYGEN_TAIL, -1), poly("0.019832", "-0.2222123e-3", "19.50627e-6",
            "-0.686562e-6", "12.461793e-9", "-132.20709e-12", "0.9679070e-12"))
HYDROGEN_EXCESS = poly("-0.0007616", "0.07256e-3", "-0.5316e-6")
M_H, M_D, M_16, M_18 = poly("1.00782503223", "2.01410177812",
                            "15.99491461957", "17.99915961286")
MASS_H = 2 * (M_D - M_H)
MASS_O = M_18 - M_16
MASS_0 = 2 * M_H + M_16
R = MASS_O / MASS_H


def volume(t, x, y):
    return (value(BASE, t) + x * value(DEUTERIUM, t) + y * value(OXYGEN, t)
            + x*y * value(CROSS, t) + x*(1-x) * value(HYDROGEN_EXCESS, t))


def maximum_matched_volume_polynomial():
    return add(scale(DEUTERIUM, R), scale(OXYGEN, -1), scale(HYDROGEN_EXCESS, R * (1 - R)))


def certificates():
    polynomial = maximum_matched_volume_polynomial()
    negative_derivative = tuple(-i * a for i, a in enumerate(polynomial) if i)
    proofs = {
        "cross_coefficient": CROSS,
        "cross_plus_twice_r_times_hydrogen_excess": add(CROSS, scale(HYDROGEN_EXCESS, 2 * R)),
        "negative_temperature_derivative_of_maximum_volume_gap": negative_derivative,
    }
    for sign in (-1, 1):
        proofs[f"volume_slope_lower_bound_with_Q_sign_{sign}"] = add(
            DEUTERIUM, scale(OXYGEN, -1 / R), scale(CROSS, -1 / R),
            scale(HYDROGEN_EXCESS, sign),
        )
        proofs[f"cross_minus_abs_Q_bound_with_Q_sign_{sign}"] = add(
            CROSS, scale(HYDROGEN_EXCESS, sign),
        )
    results = {}
    for name, p in proofs.items():
        lower, upper = enclose(p)
        assert lower > 0, name
        results[name] = {"lower": float(lower), "upper": float(upper)}
    return results


def diagnostics(t):
    pure = {(x, y): volume(t, F(x), F(y)) for x in (0, 1) for y in (0, 1)}
    cross = pure[1, 1] - pure[1, 0] - pure[0, 1] + pure[0, 0]
    assert cross == value(CROSS, t)
    center = volume(t, F(1, 2), F(1, 2))
    light_plus_double = (pure[0, 0] + pure[1, 1]) / 2
    two_single = (pure[0, 1] + pure[1, 0]) / 2
    q = value(HYDROGEN_EXCESS, t)
    assert center - light_plus_double == (q - cross) / 4
    assert center - two_single == (q + cross) / 4
    oxygen_end, deuterium_end = pure[0, 1], volume(t, R, F(0))
    maximum_gap = deuterium_end - oxygen_end
    same_mass = MASS_0 + MASS_O
    densities = [1000 * same_mass / v for v in (oxygen_end, deuterium_end)]
    assert maximum_gap == value(maximum_matched_volume_polynomial(), t)
    return {key: float(v) for key, v in {
        "H2_16O_cm3_mol": pure[0, 0], "H2_18O_cm3_mol": pure[0, 1],
        "D2_16O_cm3_mol": pure[1, 0], "D2_18O_cm3_mol": pure[1, 1],
        "mixed_site_contrast_cm3_mol": cross,
        "minimax_additive_site_error_cm3_mol": cross / 4,
        "equilibrated_center_minus_light_plus_double_average_cm3_mol": center - light_plus_double,
        "equilibrated_center_minus_two_single_average_cm3_mol": center - two_single,
        "maximum_equal_mass_volume_gap_cm3_mol": maximum_gap,
        "matched_H2_18O_density_kg_m3": densities[0],
        "matched_oxygen16_mixture_density_kg_m3": densities[1],
        "difference_between_the_two_matched_densities_kg_m3": densities[0] - densities[1],
    }.items()}


def main():
    assert 0 < R < 1
    # The separately printed 30 °C equation has coefficients 0.05915 and -0.02677.
    eq40_gap = F("0.05915") * R + F("0.02677")
    results = {
        "Kell_equation": "45, atmospheric pressure, no tritium or oxygen-17, degrees Celsius IPTS-68",
        "matched_mixture_deuterium_atom_fraction": float(R),
        "common_molar_mass_g_mol": float(MASS_0 + MASS_O),
        "exact_polynomial_sign_enclosures_10_to_60_C": certificates(),
        "eq40_approximate_30_C_matched_volume_gap_cm3_mol": float(eq40_gap),
        "Kell_eq45": {str(t): diagnostics(F(t)) for t in range(10, 61, 5)},
    }
    print(json.dumps(results, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
