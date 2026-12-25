"""Verify distinct rational paths allowed by the same two-station fluid model."""
from fractions import Fraction as F
import json

SERVICE_TIMES = (F(1, 8), F(3, 8), F(1, 8), F(3, 4))
STATIONS = ((0, 3), (2, 1))  # (lower priority upstream, higher priority final)
INITIAL = (F(1), F(0), F(0), F(0))
DRAINS = tuple(1 / m for m in SERVICE_TIMES)
CYCLES = 8


def step(state, rates, dt):
    """Check fluid balance, nonnegativity, station capacity, and priority."""
    assert dt > 0 and all(rate >= 0 for rate in rates)
    r1, r2, r3, r4 = rates
    slope = (1 - r1, r1 - r2, 1 - r3, r3 - r4)
    result = tuple(level + dt * change for level, change in zip(state, slope))
    assert all(v >= 0 for v in state + result)
    for low, high in STATIONS:
        workload = SERVICE_TIMES[low] * rates[low] + SERVICE_TIMES[high] * rates[high]
        assert workload <= 1
        if state[low] + state[high] + result[low] + result[high] > 0:
            assert workload == 1
        if state[high] + result[high] > 0:
            assert rates[high] == DRAINS[high] and rates[low] == 0
    return result


def encode(values):
    return [str(value) for value in values]


def alternating_path(state, t0):
    records = []
    elapsed = t0
    launch_size = state[0]
    multiplier = 1 / ((DRAINS[1] - 1) * (DRAINS[3] - 1))
    for cycle in range(1, CYCLES + 1):
        for first, last, opposing in ((0, 1, 2), (2, 3, 0)):
            initial_mass = state[first]
            assert initial_mass > 0 and sum(state) == initial_mass
            rates = [F(0)] * 4
            rates[first], rates[last] = DRAINS[first], DRAINS[last]
            build_time = initial_mass / (DRAINS[first] - 1)
            state = step(state, tuple(rates), build_time)
            assert state[first] == 0
            rates[first] = F(1)
            drain_time = state[last] / (DRAINS[last] - 1)
            state = step(state, tuple(rates), drain_time)
            elapsed += build_time + drain_time
            assert sum(state) == state[opposing] == initial_mass / (DRAINS[last] - 1)
        assert state[0] == launch_size * multiplier**cycle
        records.append({"cycle": cycle, "time": str(elapsed), "buffers": encode(state)})
    return records


def main():
    steady = (F(1),) * 4
    throughput = (1 - SERVICE_TIMES[3]) / SERVICE_TIMES[0]
    drain = (throughput, throughput, F(1), F(1))
    empty_at = 1 / (throughput - 1)
    terminal = step(INITIAL, drain, empty_at)
    assert terminal == step(terminal, steady, F(1)) == (F(0),) * 4
    switch_time = empty_at / 2
    delayed_initial = step(INITIAL, drain, switch_time)
    print(json.dumps({
        "initial_buffer_content": encode(INITIAL),
        "service_time_per_class": encode(SERVICE_TIMES),
        "physical_offered_load": [str(SERVICE_TIMES[a] + SERVICE_TIMES[b]) for a, b in STATIONS],
        "downstream_virtual_load": str(SERVICE_TIMES[1] + SERVICE_TIMES[3]),
        "convergent_path": {"empty_at_time": str(empty_at), "drain_throughput": encode(drain)},
        "divergent_from_initial_state": alternating_path(INITIAL, F(0)),
        "divergent_after_following_convergent_path": {
            "switch_time": str(switch_time),
            "switch_state": encode(delayed_initial),
            "cycles": alternating_path(delayed_initial, switch_time),
        },
    }, indent=2))


if __name__ == "__main__":
    main()
