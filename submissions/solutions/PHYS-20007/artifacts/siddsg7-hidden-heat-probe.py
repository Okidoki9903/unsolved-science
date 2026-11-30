"""Exact two-bath control for a probe with an equilibrium-looking path law."""

import json
from collections import defaultdict
from fractions import Fraction


def reference(gap):
    return ((Fraction(1, 4 ** gap), Fraction(1)),)


def two_baths(gap, cold_inverse_temperature):
    """Return (up, down) rates for hot and cold reservoirs, in base-2 units."""
    hot_ratio = Fraction(1, 2 ** gap)
    cold_ratio = Fraction(1, 2 ** (cold_inverse_temperature * gap))
    target_ratio = Fraction(1, 4 ** gap)
    hot_down = (target_ratio - cold_ratio) / (hot_ratio - cold_ratio)
    cold_down = 1 - hot_down
    return ((hot_down * hot_ratio, hot_down), (cold_down * cold_ratio, cold_down))


def total_rates(channels):
    return tuple(map(sum, zip(*channels, strict=True)))


def stationary_heat(gap, channels):
    up, down = total_rates(channels)
    state_1 = up / (up + down)
    currents = [gap * ((1 - state_1) * bath_up - state_1 * bath_down) for bath_up, bath_down in channels]
    assert sum(currents) == 0
    return state_1, currents


def histories(initial, scheduled_channels):
    """At a unit-rate clock, sum the probabilities of every unlabelled history."""
    law = {(initial,): Fraction(1)}
    for channels in scheduled_channels:
        next_law = defaultdict(Fraction)
        for existing, probability in law.items():
            state = existing[-1]
            next_law[existing + (state,)] += probability
            for channel in channels:
                switching = probability * channel[state]
                next_law[existing + (1 - state,)] += switching
                next_law[existing + (state,)] -= switching
        assert sum(next_law.values()) == 1 and all(value >= 0 for value in next_law.values())
        law = next_law
    return law


def exact_response_control():
    channels = two_baths(1, 3)
    state_1, (heat_hot, heat_cold) = stationary_heat(1, channels)
    stationary_variance = state_1 * (1 - state_1)
    up, down = total_rates(channels)
    # With fixed channel prefactors, the field derivative of the upward rate
    # is the rate times bath inverse temperature, with ln(2) factored out.
    fixed_derivative = channels[0][0] + 3 * channels[1][0]
    apparent_inverse_temperature = Fraction(2)
    fixed_response = fixed_derivative / up
    assert fixed_response == Fraction(5, 3)
    assert fixed_derivative / (up + down) ** 2 == fixed_response * stationary_variance
    assert heat_hot == -heat_cold == Fraction(1, 15)
    return {
        "bath_rate_pairs_up_down": [[str(value) for value in pair] for pair in channels],
        "occupation_probability_upper_state": str(state_1),
        "occupation_variance": str(stationary_variance),
        "relaxation_rate": str(up + down),
        "hot_bath_heat_into_system": str(heat_hot),
        "cold_bath_heat_into_system": str(heat_cold),
        "entropy_production_in_units_of_ln2": str((3 - 1) * heat_hot),
        "equilibrium_and_adaptive_inverse_response_temperature_in_units_of_ln2": str(apparent_inverse_temperature),
        "fixed_prefactor_inverse_response_temperature_in_units_of_ln2": str(fixed_response),
    }


def main():
    cold_values = (3, 4, 6, 10, 20, 50, 100)
    gaps = range(1, 9)
    schedule = (1, 3, 2, 2, 1, 5, 4, 1)
    cases = []
    for cold in cold_values:
        for gap in gaps:
            channels = two_baths(gap, cold)
            assert all(value > 0 for pair in channels for value in pair)
            assert total_rates(channels) == total_rates(reference(gap))
            state_1, (hot, cold_current) = stationary_heat(gap, channels)
            assert state_1 == Fraction(1, 1 + 4 ** gap)
            assert hot > 0 and cold_current == -hot
            for (up, down), beta in zip(channels, (1, cold), strict=True):
                assert up / down == Fraction(1, 2 ** (beta * gap))

        for initial in (0, 1):
            ref_law = histories(initial, [reference(gap) for gap in schedule])
            new_law = histories(initial, [two_baths(gap, cold) for gap in schedule])
            assert len(ref_law) == 2 ** len(schedule) and ref_law == new_law

        _, (hot, _) = stationary_heat(1, two_baths(1, cold))
        assert Fraction(1, 15) <= hot < Fraction(1, 10)
        cases.append({
            "cold_inverse_temperature_in_units_of_ln2": cold,
            "hot_heat_current_at_unit_gap": str(hot),
            "entropy_production_at_unit_gap_in_units_of_ln2": str((cold - 1) * hot),
        })

    print(json.dumps({
        "checked_positive_integer_gap_and_cold_cases": len(gaps) * len(cold_values),
        "uniformization_clock_schedule_gaps": schedule,
        "exact_history_entries_compared": len(cold_values) * 2 ** (len(schedule) + 1),
        "fixed_prefactor_and_baseline_probe_control": exact_response_control(),
        "entropy_production_family": cases,
    }, indent=2))


if __name__ == "__main__":
    main()
