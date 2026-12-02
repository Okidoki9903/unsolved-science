"""Check the two explicit NFA constructions using compressed zero runs."""
import json
from math import lcm


def move(states, transitions):
    result = 0
    while states:
        lowest = states & -states
        result |= transitions[lowest.bit_length() - 1]
        states ^= lowest
    return result


def zeros(states, transitions, length):
    while length:
        if length & 1:
            states = move(states, transitions)
        length >>= 1
        if length:
            transitions = [move(row, transitions) for row in transitions]
    return states


def accepts(zero, one, final, word):
    prefix, suffix = word
    before_marker = zeros(1, zero, prefix)
    after_marker = move(before_marker, one)
    return bool(zeros(after_marker, zero, suffix) & (1 << final))


def easy_nfa(q):
    zero = [1 << i for i in range(1, q)] + [0b11]
    one = [1] + [0] * (q - 1)
    return zero, one, 0


def exact_prefix_nfa(prefix):
    final = prefix + 1
    zero = [1 << i for i in range(1, prefix + 1)] + [0, 1 << final]
    one = [0] * prefix + [1 << final, 0]
    return zero, one, final


def main():
    verdicts = []
    for q in range(2, 13):
        m = (q - 1)**2
        period = lcm(*range(1, m + 2))
        b = m**2 + 1
        for additional_zeros in (0, 1000):
            suffix = b + additional_zeros
            u = [m, suffix + period]
            v = [m + period, suffix]
            easy = easy_nfa(q)
            hard = exact_prefix_nfa(m)
            assert not accepts(*easy, u) and accepts(*easy, v)
            assert accepts(*hard, u) and not accepts(*hard, v)
            length = 1 + sum(u)
            assert length == 1 + sum(v)
            verdicts.append({
                "length": length,
                "u_zero_run_lengths": u,
                "v_zero_run_lengths": v,
                "v_only_nfa_states": len(easy[0]),
                "u_only_nfa_states": len(hard[0]),
            })
    print(json.dumps(verdicts, indent=2))


if __name__ == "__main__":
    main()
