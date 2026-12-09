#!/usr/bin/env python3
"""Replay the small integer consequences in the conference graph proof."""

import argparse
import json
from math import isqrt
from pathlib import Path


def primes_at_most(n):
    return [q for q in range(2, n + 1) if all(q % d for d in range(2, isqrt(q) + 1))]


def allowable_moved_cycles(n, p):
    return [
        (cycles, fixed)
        for cycles in range(2, n // p + 1, 2)
        if 2 * (fixed := n - p * cycles) <= n + 1
        and n * max(0, fixed - cycles - 1) <= fixed * (fixed - 1)
    ]


def independent_moved_cycles(n, p):
    # Scan the fixed count and use an equivalent squared Frobenius bound
    # involving n, f, and p alone.
    return sorted(
        ((n - f) // p, f)
        for f in range((n + 1) // 2 + 1)
        if (n - f) % (2 * p) == 0
        and n * ((p + 1) * f - n - p) <= p * f * (f - 1)
    )


def uniform_profile_test(n, p, cycles, fixed):
    k, mu = (n - 1) // 2, (n - 1) // 4
    degree_choices = [(size, k-p*size) for size in range(cycles + 1) if 0 <= k-p*size < fixed]
    if len(degree_choices) != 1:
        return None
    size, degree = degree_choices[0]
    if degree * fixed % 2:
        return {"neighbor_orbits": size, "internal_degree": degree, "obstruction": "odd degree sum"}
    possible_intersections = set()
    for common in range(max(0, 2 * size - cycles), size + 1):
        for adjacent in (False, True):
            internal = mu - adjacent - p * common
            if max(0, 2 * (degree - adjacent) - (fixed - 2)) <= internal <= degree - adjacent:
                possible_intersections.add(common)
    if fixed >= 2 and not possible_intersections:
        return {"neighbor_orbits": size, "internal_degree": degree, "obstruction": "no compatible pair"}
    if fixed > cycles - 1 and possible_intersections and all(
        common * cycles == size * size for common in possible_intersections
    ):
        return {
            "neighbor_orbits": size, "internal_degree": degree, "obstruction": "orthogonal centered profiles",
            "profile_intersection": sorted(possible_intersections), "ambient_dimension": cycles - 1,
        }
    return None


def calculate():
    n = 145
    candidates = {}
    remaining = {}
    eliminated = {}
    for p in primes_at_most(n):
        possible = allowable_moved_cycles(n, p)
        assert sorted(possible) == independent_moved_cycles(n, p)
        if possible:
            candidates[str(p)] = [{"cycles": r, "fixed": f} for r, f in possible]
        for r, f in possible:
            obstruction = uniform_profile_test(n, p, r, f)
            if obstruction is None:
                remaining.setdefault(str(p), []).append(f)
            else:
                eliminated.setdefault(str(p), []).append({"cycles": r, "fixed": f, **obstruction})
    assert sorted(map(int, remaining)) == [2, 3, 5, 7]
    assert sorted(remaining["7"]) == [5, 19]
    assert sorted(remaining["5"]) == [5, 15, 25]
    assert set(eliminated) == {"11", "17", "23", "71"}

    # Check instances of the general composite-order corollary using the
    # finite inequalities. Testing is separate from the algebra in the note.
    checked = []
    for p in primes_at_most(100):
        for m in range(3, p-1, 2):
            if m * p % 4 != 1 or isqrt(m)**2 == m:
                continue
            assert allowable_moved_cycles(m*p, p) == []
            checked.append((m,p))
    return {
        "order": n, "trace_survivors": candidates,
        "eliminations_after_trace": eliminated,
        "still_permitted_fixed_counts": {p: sorted(counts) for p, counts in remaining.items()},
        "general_corollary_sample_instances": len(checked),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-results", type=Path)
    args = parser.parse_args()
    result = calculate()
    if args.write_results:
        args.write_results.write_text(json.dumps(result, indent=2) + "\n")
    else:
        assert result == json.loads(Path(__file__).with_name("results.json").read_text())
        print("PASS: two enumerations of every prime-order type and four residual obstructions")


if __name__ == "__main__":
    main()
