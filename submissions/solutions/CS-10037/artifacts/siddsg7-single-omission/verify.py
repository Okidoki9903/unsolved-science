#!/usr/bin/env python3
"""Exact shortest uncompletable lengths for a uniform code with one omission."""

from collections import deque
from itertools import accumulate, product
from math import gcd
import json


def gcd_steps(word):
    """Return (old gcd, gap, new gcd) for the gaps that reduce the gcd."""
    k = len(word)
    if not k:
        raise ValueError("The omitted word needs positive length")
    prefixes = [0] * k
    for index in range(1, k):
        border = prefixes[index - 1]
        while border and word[index] != word[border]:
            border = prefixes[border - 1]
        prefixes[index] = border + (word[index] == word[border])

    periods = []
    border = prefixes[-1]
    while border:
        periods.append(k - border)
        border = prefixes[border - 1]
    periods.append(k + 1)

    divisor = k
    steps = []
    for gap in periods:
        if gap % divisor:
            reduced = gcd(divisor, gap)
            steps.append((divisor, gap, reduced))
            divisor = reduced
    if divisor != 1:
        raise AssertionError(word)
    return steps


def predicted_length(word):
    return len(word) + sum((old - new) * gap for old, gap, new in gcd_steps(word))


def construct_witness(word):
    k = len(word)
    gaps = []
    for old, gap, new in gcd_steps(word):
        copies = old // new
        gaps = (gaps + [gap]) * (copies - 1) + gaps
    parts = [word]
    for gap in gaps:
        if gap < k:
            parts.append(word[k - gap:])
        else:
            parts.extend((word[0] * (gap - k), word))
    return "".join(parts), (0, *accumulate(gaps))


def shortest_killing_word(word, alphabet):
    """Breadth-first search with every state initially available."""
    k = len(word)
    num_states = 2 * k - 1
    transitions = []
    for letter in alphabet:
        destinations = []
        for state in range(num_states):
            pos = (state + 1) // 2
            matching = (state == 0 or state % 2 == 1) and letter == word[pos]
            if pos + 1 == k:
                destination = 0 if matching else 1
            else:
                destination = 1 << (2 * (pos + 1) - int(matching))
            destinations.append(destination)
        transitions.append(destinations)

    initial = (1 << num_states) - 1
    distances = {initial: 0}
    queue = deque([initial])
    while queue:
        mask = queue.popleft()
        distance = distances[mask] + 1
        for destinations in transitions:
            next_mask = 0
            pending = mask
            while pending:
                bit = pending & -pending
                next_mask |= destinations[bit.bit_length() - 1]
                pending ^= bit
            if not next_mask:
                return distance, len(distances)
            if next_mask not in distances:
                distances[next_mask] = distance
                queue.append(next_mask)
    raise AssertionError("The automaton has no killing word")


def check_witness(word, expected):
    k = len(word)
    witness, starts = construct_witness(word)
    assert len(witness) == expected
    assert len(starts) == k and len({start % k for start in starts}) == k
    assert all(witness[start:start + k] == word for start in starts)


def exact_controls(alphabet, largest):
    cases = subsets = 0
    for k in range(1, largest + 1):
        lengths = []
        bordered = []
        for chars in product(alphabet, repeat=k):
            word = "".join(chars)
            expected = predicted_length(word)
            check_witness(word, expected)
            observed, visited = shortest_killing_word(word, alphabet)
            assert observed == expected, (word, observed, expected)
            cases += 1
            subsets += visited
            lengths.append(observed)
            if any(word[:border] == word[-border:] for border in range(1, k)):
                bordered.append(observed)
        assert min(lengths) == 2 * k - 1 and max(lengths) == k * k + k - 1
        if k >= 2:
            assert max(bordered) == k * k - k + 1
    return {"alphabet": alphabet, "largest_length": largest, "cases": cases,
            "visited_subsets_with_repeats_across_runs": subsets}


def main():
    controls = [exact_controls("01", 10), exact_controls("012", 6)]
    family = []
    word = "0"
    for level in range(7):
        k = len(word)
        expected = (3 * k * k + 1) // 4
        assert k == 3**level and len(gcd_steps(word)) == level
        assert predicted_length(word) == expected
        check_witness(word, expected)
        family.append({"depth": level, "word_length": k, "shortest_length": expected})
        word = word + "1" * k + word
    witness = "000100000100"
    observed, visited = shortest_killing_word(witness, "01")
    assert observed == predicted_length(witness) == 99
    check_witness(witness, observed)
    print(json.dumps({
        "exhaustive_shortest_path_controls": controls,
        "recursive_family": family,
        "three_gap_case": {"word": witness, "gcd_steps": gcd_steps(witness),
                           "shortest_length": observed, "visited_subsets": visited},
    }, indent=2))


if __name__ == "__main__":
    main()
