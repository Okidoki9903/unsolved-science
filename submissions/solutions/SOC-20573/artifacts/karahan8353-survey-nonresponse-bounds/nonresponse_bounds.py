"""Run with Python 3.10+ and its standard library. Inputs are entirely synthetic."""
import json
from itertools import product


# Amounts are in tenths of a monetary unit. Official GDP is 1,000 units.
GDP = 10_000
CAPS = (10,) * 90 + (90,) * 10


def percent(amount):
    return 100 * amount / GDP


def audit(missing_large):
    # Firms of a given size are exchangeable. These 11 masks exhaust size mixes.
    missing_small = 10 - missing_large
    indices = list(range(missing_small)) + list(range(90, 90 + missing_large))
    missing = set(indices)
    observed = tuple(None if i in missing else cap // 5 for i, cap in enumerate(CAPS))
    reported = sum(value for value in observed if value is not None)
    upper = reported + sum(CAPS[i] for i in indices)

    # Hold every observed field fixed. Complete the masked reports at all vertices
    # of their support box, remask them, and recover the actual extreme totals.
    totals = []
    for flags in product((0, 1), repeat=len(indices)):
        completed = list(observed)
        for i, flag in zip(indices, flags):
            completed[i] = flag * CAPS[i]
        assert tuple(None if i in missing else x for i, x in enumerate(completed)) == observed
        totals.append(sum(completed))
    assert (min(totals), max(totals)) == (reported, upper)
    midpoint = (reported + upper) / 2
    radius = max(abs(total - midpoint) for total in totals)
    assert 2 * radius == upper - reported
    return {
        "missing_large": missing_large,
        "missing_small": missing_small,
        "respondents": len(observed) - len(indices),
        "vertices_checked": len(totals),
        "lower_pct_official_gdp": percent(reported),
        "upper_pct_official_gdp": percent(upper),
        "width_pp": percent(upper - reported),
        "minimax_point_pct_official_gdp": percent(midpoint),
        "minimax_absolute_error_pp": percent(radius),
    }


if __name__ == "__main__":
    rows = [audit(count) for count in range(11)]
    print(json.dumps({
        "cases": rows,
        "total_vertices_checked": sum(row["vertices_checked"] for row in rows),
    }, indent=2))
