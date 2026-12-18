"""Fast short-circuit ternary-60 join for the CS-10038 replication.

Reuses ternary_frontiers() from replicate_cs10038.py (the independent
re-implementation). The join check here is mathematically identical to
part_ternary()'s `digit_set(n*n//place, 3) <= {1, 2}` -- a number passes
iff every base-3 digit of n*n//place is 1 or 2 -- but it fails fast on the
first offending digit instead of building the full digit set, which makes
the 67,915,534-candidate join tractable (the naive version was still
running after 10+ CPU-minutes). The low digits were already verified by
the suffix frontier, exactly as in the original verify.py.
"""
import json
import sys
import time

sys.path.insert(0, ".")
from replicate_cs10038 import ternary_frontiers


def allowed_short(value, dset=(1, 2)):
    """True iff every base-3 digit of value is in dset (fail-fast)."""
    if value == 0:
        return 0 in dset
    while value:
        value, d = divmod(value, 3)
        if d not in dset:
            return False
    return True


def main():
    t0 = time.time()
    prefs, suffs = ternary_frontiers(60)
    solutions = []
    candidates = 0
    for length in range(1, 61):
        sl = length // 2
        place = 3 ** sl
        left, right = prefs[length - sl], suffs[sl]
        candidates += len(left) * len(right)
        for prefix in left:
            start = prefix * place
            for suffix in right:
                n = start + suffix
                if allowed_short(n * n // place):
                    solutions.append(n)
    out = {
        "max_length": 60,
        "solutions": sorted(solutions),
        "frontier_candidate_squares": candidates,
        "seconds": round(time.time() - t0, 1),
        "expected_solutions": [1, 2, 4, 5, 7, 22, 43, 131, 394],
        "expected_candidates": 67915534,
        "match": sorted(solutions) == [1, 2, 4, 5, 7, 22, 43, 131, 394]
        and candidates == 67915534,
    }
    with open("repl_ternary60.json", "w") as f:
        json.dump(out, f, indent=1, sort_keys=True)
    print(json.dumps(out, indent=1, sort_keys=True))


if __name__ == "__main__":
    main()
