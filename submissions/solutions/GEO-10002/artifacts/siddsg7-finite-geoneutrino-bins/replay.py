"""Reproduce two angular spectra with equal bin counts and distinct total source strength."""

import json
import math
from decimal import Decimal as D, localcontext


EARTH_RADIUS = 6371
COSINE_CUT = D("0.8")
BANDS = {"deep": (3480, 3580), "middle": (5500, 5600), "shallow": (6220, 6320)}


def acosh(x):
    return (x + (x * x - 1).sqrt()).ln()


def total_primitive(r):
    return ((r * r - 1) * ((1 + r) / (1 - r)).ln() / 2 + r) / 2


def peripheral_primitive(r):
    y = (1 - r * r).sqrt()
    if y >= COSINE_CUT:
        return D(0)
    return (COSINE_CUT * (COSINE_CUT**2 - y**2).sqrt() - y**2 * acosh(COSINE_CUT / y)) / 2


def kernels(edges):
    lo, hi = (D(x) / EARTH_RADIUS for x in edges)
    volume = (hi**3 - lo**3) / 3
    total = (total_primitive(hi) - total_primitive(lo)) / volume
    peripheral = (peripheral_primitive(hi) - peripheral_primitive(lo)) / volume
    return total, peripheral


def simpson(f, lo, hi, steps):
    width = (hi - lo) / steps
    odd = sum(f(lo + i * width) for i in range(1, steps, 2))
    even = sum(f(lo + i * width) for i in range(2, steps, 2))
    return width * (f(lo) + f(hi) + 4 * odd + 2 * even) / 3


def numerical_kernels(edges):
    """Independent integration in log source-detector distance, then across the band."""
    lo, hi = (x / EARTH_RADIUS for x in edges)
    cut = float(COSINE_CUT)
    volume = (hi**3 - lo**3) / 3

    def all_directions(r):
        return r * math.log((1 + r) / (1 - r)) / 2

    def peripheral(r):
        discriminant = cut**2 - (1 - r**2)
        if discriminant <= 0:
            return 0
        root = math.sqrt(discriminant)
        left = max(1 - r, cut - root)
        right = min(1 + r, cut + root)
        return r * math.log(right / left) / 2

    def outward_current(r):
        def incidence_cosine(log_d):
            d = math.exp(log_d)
            return (1 - r**2 + d**2) / (2 * d)
        return r * simpson(incidence_cosine, math.log(1 - r), math.log(1 + r), 256) / 2

    return tuple(
        simpson(integrand, lo, hi, 256) / volume
        for integrand in (all_directions, peripheral, outward_current)
    )


def fixed(x):
    return format(x, ".12f")


def main():
    with localcontext() as ctx:
        ctx.prec = 65
        rows = {name: kernels(edges) for name, edges in BANDS.items()}
        numerical_differences = {}
        for name, edges in BANDS.items():
            numeric = numerical_kernels(edges)
            closed = tuple(float(x) for x in rows[name]) + (1.0,)
            error = max(abs(a - b) for a, b in zip(closed, numeric))
            assert error < 1e-8
            numerical_differences[name] = format(error, ".3e")

        a, b, c = (rows[name] for name in ("deep", "middle", "shallow"))
        middle_heat = 1 / b[0]
        shallow_heat = middle_heat * b[1] / c[1]
        deep_heat = (1 - shallow_heat * c[0]) / a[0]
        assert deep_heat > 0 and shallow_heat > 0
        assert a[1] == 0
        middle = (middle_heat * b[0], middle_heat * b[1])
        mix = (deep_heat * a[0] + shallow_heat * c[0],
               deep_heat * a[1] + shallow_heat * c[1])
        assert all(abs(x - y) < D("1e-62") for x, y in zip(middle, mix))
        mixture_heat = deep_heat + shallow_heat
        ratio = middle_heat / mixture_heat
        assert D("1.41") < ratio < D("1.42")

        print(json.dumps({
            "earth_radius_km": EARTH_RADIUS,
            "cosine_cut": str(COSINE_CUT),
            "per_band": {
                name: {
                    "radius_interval_km": BANDS[name],
                    "all_direction_signal_per_unit_source": fixed(values[0]),
                    "peripheral_signal_per_unit_source": fixed(values[1]),
                }
                for name, values in rows.items()
            },
            "shared_bin_signals": {
                "peripheral": fixed(middle[1]),
                "near_nadir": fixed(middle[0] - middle[1]),
            },
            "middle_only_total_source": fixed(middle_heat),
            "mixed_deep_source": fixed(deep_heat),
            "mixed_shallow_source": fixed(shallow_heat),
            "mixture_total_source": fixed(mixture_heat),
            "middle_to_mixture_source_ratio": fixed(ratio),
            "max_absolute_differences_vs_independent_quadrature": numerical_differences,
        }, indent=2))


if __name__ == "__main__":
    main()
