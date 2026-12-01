#!/usr/bin/env python3
"""Test an unequal-split Grundy prefix and one proposed periodic block."""
from collections import Counter
from itertools import product
import json


def mex(values):
    value = 0
    while value in values:
        value += 1
    return value


def grundy(limit):
    values = [0] * (limit + 1)
    for n in range(1, limit + 1):
        values[n] = mex({values[k] ^ values[n-k] for k in range(1, (n+1)//2)})
    return values


def smallest_sums(prefix, start, period):
    """One dictionary per residue, mapping an option XOR to its first sum."""
    result = [{} for _ in range(period)]
    for a in range(1, start + period):
        for b in range(max(a, start), start + period):
            first_sum = a+b if a != b else a+b+period
            value = prefix[a] ^ prefix[b]
            bucket = result[first_sum % period]
            if value not in bucket or first_sum < bucket[value]:
                bucket[value] = first_sum
    return result


def representative(residue, bound, period):
    return bound + (residue-bound) % period


def projected_value(prefix, start, period, n):
    return prefix[n if n < start else representative(n % period, start, period)]


def options(prefix, start, period, n):
    q = [projected_value(prefix, start, period, i) for i in range(n)]
    return {q[k] ^ q[n-k] for k in range(1, (n+1)//2)}


def obstructed(prefix, start, period, sums=None):
    """Return separate diagnostics for early and residue-based recurrence tests."""
    sums = smallest_sums(prefix, start, period) if sums is None else sums
    early = [
        n for n in range(start, 2*start-1)
        if projected_value(prefix, start, period, n) != mex(options(prefix, start, period, n))
    ]
    first = []
    late = []
    for residue, possible in enumerate(sums):
        n = representative(residue, 2*start-1, period)
        target = projected_value(prefix, start, period, n)
        if any(lower not in possible or possible[lower] > n for lower in range(target)):
            first.append(n)
        if target in possible:
            late.append(representative(residue, max(n, possible[target]), period))
    return {"early_failure": min(early, default=None),
            "first_missing_lower_option": min(first, default=None),
            "first_self_option": min(late, default=None)}


def crosschecks():
    controls = Counter()
    for start in range(1, 5):
        for period in range(1, 5):
            for word in product(range(3), repeat=start+period-1):
                prefix = (0,) + word
                sums = smallest_sums(prefix, start, period)
                diagnostics = obstructed(prefix, start, period, sums)
                bad = []
                for n in range(start, 2*start+3*period):
                    explicit = options(prefix, start, period, n)
                    if n >= 2*start-1:
                        predicted = {v for v,x in sums[n % period].items() if x <= n}
                        assert predicted == explicit
                        controls["matched_option_sets"] += 1
                    if mex(explicit) != projected_value(prefix, start, period, n):
                        bad.append(n)
                computed_first = min((n for n in diagnostics.values() if n is not None),
                                     default=None)
                assert computed_first == min(bad, default=None)
                controls["arbitrary_prefix_block_pairs"] += 1
    return controls


def empirical():
    values = grundy(2500)
    counts = Counter()
    examples = []
    for start in range(1, 101):
        for period in range(1, 101):
            prefix_limit = 2*start+period-2
            if any(values[n] != values[n-period]
                   for n in range(start+period, prefix_limit+1)):
                counts["fail_short_numerical_window"] += 1
                continue
            counts["pass_short_numerical_window"] += 1
            prefix = values[:start+period]
            diag = obstructed(prefix, start, period)
            assert diag["early_failure"] is None
            assert diag["first_missing_lower_option"] is None
            n = diag["first_self_option"]
            assert n is not None
            assert n == next(k for k in range(start+period, len(values))
                             if values[k] != values[k-period])
            counts["rejected_by_stable_self_option"] += 1
            if start >= 2:
                child = next(k for k in range(1, (n+1)//2)
                             if (values[k] ^ values[n-k]) == values[n-period])
                examples.append({"start": start, "period": period,
                                 "short_window_through": prefix_limit,
                                 "first_disagreement": n,
                                 "predicted": values[n-period], "actual": values[n],
                                 "legal_split": [child, n-child],
                                 "child_values": [values[child], values[n-child]]})
    return {"bounds": {"max_start": 100, "max_period": 100, "computed_grundy_through": 2500},
            "counts": dict(sorted(counts.items())), "passing_nonvacuous_examples": examples}


if __name__ == "__main__":
    print(json.dumps({"controls": crosschecks(), "grundy_cases": empirical()}, indent=2))
