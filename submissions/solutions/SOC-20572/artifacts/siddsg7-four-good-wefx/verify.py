"""Exact checks for the two-agent, four-good weighted EFX bound."""
import itertools
import json
from fractions import Fraction as Q

RATIOS = tuple(map(Q, ("1", "9/8", "6/5", "5/4", "13/10", "3/2", "8/5", "5/3", "2", "3")))


def direct_scores(rows, r):
    """Check every allocation, ordered comparison, and individual deletion."""
    scores = {}
    for owners in itertools.product(range(2), repeat=len(rows[0])):
        score = Q(1)
        for agent, (row, weight, other_weight) in enumerate(zip(rows, (1, r), (r, 1))):
            own = sum(value for value, owner in zip(row, owners) if owner == agent)
            other = [value for value, owner in zip(row, owners) if owner != agent]
            for removed in other:
                residual = sum(other) - removed
                if residual:
                    score = min(score, Q(own) * other_weight / (weight * residual))
        scores["".join("AB"[agent] for agent in owners)] = score
    return scores


def mask_values(row):
    """Summarize each bundle by its total and max remaining value after removal."""
    result = []
    for mask in range(1 << len(row)):
        bundle = [value for good, value in enumerate(row) if mask & (1 << good)]
        total = sum(bundle)
        result.append((total, total - min(bundle, default=0)))
    return result


def best_fast(left, right, r):
    """Independently use max residuals and integer cross-products."""
    full = len(left) - 1
    best_num, best_den = 0, 1
    for mask, (left_total, _) in enumerate(left):
        other = full ^ mask
        num, den = 1, 1
        for candidate_num, candidate_den in (
            (r.numerator * left_total, r.denominator * left[other][1]),
            (r.denominator * right[other][0], r.numerator * right[mask][1]),
        ):
            if candidate_den and candidate_num * den < num * candidate_den:
                num, den = candidate_num, candidate_den
        if num * best_den > best_num * den:
            best_num, best_den = num, den
    return Q(best_num, best_den)


def reaches_bound(score, r):
    assert score >= 1 / r
    if score == 1:
        return
    # Since x^2+x is increasing on x>=0, this is exactly score >= r/phi.
    x = score / r
    assert x * (x + 1) >= 1, (score, r)


def main():
    witness = ((162, 161, 100, 1), (101, 100, 2, 1))
    witness_scores = direct_scores(witness, Q(5, 4))
    assert max(witness_scores.values()) == Q(103, 125)
    assert [name for name, score in witness_scores.items() if score == Q(103, 125)] == ["BABA"]
    for i in range(2):
        assert all(a > b > 0 for a, b in zip(witness[i], witness[i][1:]))

    counts = {}
    for m in range(1, 5):
        left_rows = [mask_values(row) for row in itertools.combinations_with_replacement(range(4), m)]
        right_rows = [mask_values(row) for row in itertools.product(range(4), repeat=m)]
        count = 0
        for left, right, r in itertools.product(left_rows, right_rows, RATIOS):
            score = best_fast(left, right, r)
            if m <= 3:
                assert score == 1
            else:
                reaches_bound(score, r)
            count += 1
        counts[str(m)] = count

    # Exact rational enclosure of 1/phi, and strict positive integer
    # valuations converging after scaling to the limiting four-good profile.
    lambda_low = Q(61803398874989, 10**14)
    lambda_high = Q(61803398874990, 10**14)
    assert lambda_low * (lambda_low + 1) < 1 < lambda_high * (lambda_high + 1)
    f, g = 832040, 1346269
    sharp = ((g + 1, g, f, 1), (f + 1, f, 2, 1))
    near_sharp = {}
    for r in RATIOS:
        scores = direct_scores(sharp, r)
        optimum = max(scores.values())
        assert optimum == best_fast(*(mask_values(row) for row in sharp), r)
        reaches_bound(optimum, r)
        lower = min(1, max(1 / r, r * lambda_low))
        upper = min(1, max(1 / r, r * lambda_high))
        assert lower <= optimum <= upper + Q(1, 100000)
        near_sharp[str(r)] = str(optimum)

    print(json.dumps({
        "profiles_checked_by_number_of_goods": counts,
        "ratios_checked": [str(r) for r in RATIOS],
        "strict_counterexample_weights": [4, 5],
        "strict_counterexample_rows": witness,
        "strict_counterexample_all_allocations": {k: str(v) for k, v in witness_scores.items()},
        "strict_counterexample_best_score": str(max(witness_scores.values())),
        "strict_positive_near_sharp_rows": sharp,
        "strict_positive_near_sharp_scores": near_sharp,
    }, indent=2))


if __name__ == "__main__":
    main()
