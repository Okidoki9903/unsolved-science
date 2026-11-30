"""Numerical checks for smooth FLRW continuations with three different futures."""

import json
import math

OMEGA_M = 0.3
OMEGA_X = 0.7
CUTOFFS = (1, 2, 10)
STEPS = (2048, 4096)


def transition(x):
    """Return a smooth monotone switch and its derivative."""
    if x <= 0:
        return 0.0, 0.0
    if x >= 1:
        return 1.0, 0.0
    rising, falling = math.exp(-1 / x), math.exp(-1 / (1 - x))
    weight = rising / (rising + falling)
    derivative = weight * (1 - weight) * (1 / x**2 + 1 / (1 - x)**2)
    return weight, derivative


def friedmann(x, cutoff, direction):
    """Return E=H²/H0² and dE/dx for x=log(a/cutoff)."""
    dust = OMEGA_M * math.exp(-3 * x) / cutoff**3
    if x <= 0 or direction == 0:
        return dust + OMEGA_X, -3 * dust
    switch, derivative = transition(x)
    change = OMEGA_X * switch * math.expm1(x)
    change_rate = OMEGA_X * (derivative * math.expm1(x) + switch * math.exp(x))
    return dust + OMEGA_X + direction * change, -3 * dust + direction * change_rate


def baseline_age(scale_factor):
    return 2 * math.asinh(math.sqrt(OMEGA_X / OMEGA_M) * scale_factor**1.5) / (
        3 * math.sqrt(OMEGA_X)
    )


def numerical_integral(function, start, end, steps):
    width = (end - start) / steps
    interior = math.fsum((4 if i % 2 else 2) * function(start + i * width) for i in range(1, steps))
    return width / 3 * (function(start) + interior + function(end))


def turnaround(cutoff):
    left, right = 0.0, 2.0
    assert friedmann(left, cutoff, -1)[0] > 0 > friedmann(right, cutoff, -1)[0]
    for _ in range(50):
        middle = (left + right) / 2
        if friedmann(middle, cutoff, -1)[0] > 0:
            left = middle
        else:
            right = middle
    return (left + right) / 2


def compute(cutoff, steps):
    now, departure = baseline_age(1), baseline_age(cutoff)
    turn = turnaround(cutoff)
    turn_e, turn_slope = friedmann(turn, cutoff, -1)

    def transformed(u):
        if u == 0:
            return 2 / math.sqrt(-turn_slope)
        return 2 * u / math.sqrt(friedmann(turn - u * u, cutoff, -1)[0] - turn_e)

    to_turn = numerical_integral(transformed, 0, math.sqrt(turn), steps)
    to_rip_switch_end = numerical_integral(
        lambda x: 1 / math.sqrt(friedmann(x, cutoff, 1)[0]), 0, 1, steps
    )
    # On x>=1, E=Omega_X*exp(x) + Omega_M*cutoff**-3*exp(-3*x).
    # Set t=exp(-x/2), removing the infinite integration endpoint.
    to_rip_tail = numerical_integral(
        lambda t: 2 / math.sqrt(OMEGA_X + OMEGA_M / cutoff**3 * t**8),
        0, math.exp(-0.5), steps,
    )
    return {
        "turnaround_scale_factor": cutoff * math.exp(turn),
        "turnaround_dE_dlog_a": turn_slope,
        "H0_times_from_today_to_turnaround": departure - now + to_turn,
        "H0_times_from_today_to_crunch": 2 * (departure + to_turn) - now,
        "H0_times_from_today_to_rip": departure - now + to_rip_switch_end + to_rip_tail,
    }


def main():
    cases = []
    for cutoff in CUTOFFS:
        common_history = all(
            friedmann(x, cutoff, -1) == friedmann(x, cutoff, 0) == friedmann(x, cutoff, 1)
            for x in (-5, -2, -1, -0.25, -0.0001, 0)
        )
        first, second = (compute(cutoff, steps) for steps in STEPS)
        change = max(abs(first[key] - value) for key, value in second.items())
        assert common_history and change < 5e-7
        cases.append({
            "shared_through_scale_factor": cutoff,
            "sampled_common_history_matches": common_history,
            "de_sitter_fate": "infinite proper time",
            "max_change_on_doubling_quadrature_steps": float(f"{change:.2g}"),
            **{key: round(value, 6) for key, value in second.items()},
        })
    print(json.dumps({
        "parameters_are_illustrative_not_fitted": {"Omega_m": OMEGA_M, "Omega_X": OMEGA_X},
        "time_units": "H0^-1",
        "quadrature_steps_per_integral": STEPS,
        "examples": cases,
    }, indent=2))


if __name__ == "__main__":
    main()
