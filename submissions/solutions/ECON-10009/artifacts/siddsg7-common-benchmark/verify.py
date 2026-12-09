#!/usr/bin/env python3
"""Exact benchmark-free bounds for GCAP equity fund domestic shares."""

import argparse
from collections import defaultdict
import csv
from fractions import Fraction
from itertools import combinations, accumulate
import hashlib
import io
import json
from pathlib import Path
from zipfile import ZipFile

HASH = "24fc5128c2f4d8a6344f59e515cfd760229cf5b5e5c40b42615c1dfd9a425bcc"
PREFIX = "GCAP_FundHoldingsStatistics/CSV/"
BASIS = ("residency", "nationality_th", "nationality_full")


def csv_rows(archive, name):
    with archive.open(PREFIX + name) as data:
        yield from csv.DictReader(io.TextIOWrapper(data, encoding="utf-8-sig", newline=""))


def read_panel(path):
    with path.open("rb") as data:
        assert hashlib.file_digest(data, "sha256").hexdigest() == HASH
    positions = {}
    home = defaultdict(dict)
    with ZipFile(path) as archive:
        for row in csv_rows(archive, "Aggregate_Positions.csv"):
            key = int(row["year"]), row["investor"]
            assert key not in positions
            positions[key] = Fraction(row["share_equities"]) * Fraction(row["mns_total"])
        for basis in BASIS:
            issuer_code = "issuer_residency" if basis == "residency" else "issuer_nationality"
            for row in csv_rows(archive, f"Bilateral_Country_Shares_eqty_{basis}.csv"):
                if row["investor"] != row[issuer_code]:
                    continue
                key = (int(row["year"]), row["investor"])
                share = Fraction(row["portfolio_share"])
                assert basis not in home[key] and 0 <= share < 1
                home[key][basis] = share
    assert positions.keys() == home.keys() and all(tuple(record) == BASIS for record in home.values())
    assert all(position > 0 for position in positions.values())
    return positions, home


def max_covered(requirements):
    """Largest number of caps whose minimum benchmark weights fit in one unit."""
    order = sorted(requirements)
    size = sum(total <= 1 for total in accumulate(order))
    answer = len(order) - size
    assert sum(order[:size]) <= 1
    assert not answer or sum(order[:size+1]) > 1

    # Independent subset replay. For these cohorts n≤9.
    exhaustive = max(
        size for size in range(len(order) + 1)
        if any(sum(subset) <= 1 for subset in combinations(order, size))
    )
    assert exhaustive == size
    return answer


def strict_positive(x):
    return max(Fraction(0), x)


def calculate(shares, positions):
    """Build sharp lower bounds and exhibit benchmark weights attaining them."""
    by_share = sorted(shares, reverse=True)
    prefixes = list(accumulate(by_share))
    absolute = max(Fraction(0), *((s - 1) / k for k, s in enumerate(prefixes, 1)))
    normalized = max(Fraction(0), *((s - 1) / (k - 1) for k, s in enumerate(prefixes, 1) if k > 1))
    allocation1 = [strict_positive(h - absolute) for h in shares]
    allocation2 = [strict_positive((h - normalized) / (1 - normalized)) for h in shares]
    assert sum(allocation1) <= 1 and max(h - w for h, w in zip(shares, allocation1)) == absolute
    assert sum(allocation2) <= 1 and max(
        (h - w) / (1 - w) for h, w in zip(shares, allocation2)
    ) == normalized

    remaining = Fraction(1)
    unmatched_notional = Fraction(0)
    weights = [Fraction(0)] * len(shares)
    for i in sorted(range(len(shares)), key=lambda j: positions[j], reverse=True):
        w = min(remaining, shares[i])
        weights[i] = w
        remaining -= w
        unmatched_notional += positions[i] * (shares[i] - w)
    assert sum(weights) <= 1
    assert all(0 <= w <= h for w, h in zip(weights, shares))
    # Independently certify the optimum with the linear program's dual.
    # At an optimum the shadow price is the largest position with unmet share.
    dual_price = max((p for p, h, w in zip(positions, shares, weights) if h > w), default=Fraction(0))
    unallocated = sum(p * h for p, h in zip(positions, shares))
    upper_on_allocated = dual_price + sum(
        h * strict_positive(p - dual_price) for h, p in zip(shares, positions)
    )
    assert unmatched_notional == unallocated - upper_on_allocated

    return {
        "sum_domestic_shares": float(prefixes[-1]),
        "minimum_overweight_groups": max_covered(shares),
        "minimum_groups_overweight_by_more_than_10pp": max_covered([strict_positive(h - Fraction(1, 10)) for h in shares]),
        "minimum_possible_largest_gap_pp": float(100 * absolute),
        "minimum_possible_largest_normalized_bias": {"value": float(normalized), "exact": str(normalized)},
        "minimum_positive_domestic_excess_usd_millions": float(unmatched_notional),
        "minimum_excess_as_share_of_all_sample_equity": float(unmatched_notional / sum(positions)),
    }


def panel_results(path):
    assets, home = read_panel(path)
    rows = defaultdict(set)
    for year, group in home:
        rows[year].add(group)
    assert sorted(rows) == list(range(2005, 2021))
    balanced = sorted(set.intersection(*rows.values()))
    assert balanced == ["CAN", "CHE", "DNK", "EMU", "GBR", "NOR", "USA"]

    years = {}
    for year, available in sorted(rows.items()):
        records = {}
        for scope, groups in (("balanced", balanced), ("available", sorted(available))):
            input_shares = {basis: [home[year, country][basis] for country in groups] for basis in BASIS}
            envelope = [min(member) for member in zip(*input_shares.values())]
            equity = [assets[year, country] for country in groups]
            cases = {basis: calculate(series, equity) for basis, series in input_shares.items()}
            cases["lower_envelope"] = calculate(envelope, equity)
            cases["envelope_minus_one_ppm"] = calculate(
                [strict_positive(value - Fraction(1, 10**6)) for value in envelope], equity
            )
            records[scope] = {
                "cohorts": groups,
                "equity_assets_usd_millions": float(sum(equity)),
                "minimum_home_shares": [float(x) for x in envelope],
                "bounds": cases,
            }
        years[year] = records
    return {"matched_group_years": len(home), "balanced_groups": balanced, "years": years}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    args = parser.parse_args()
    if not __debug__:
        parser.error("Enable Python assertions")
    print(json.dumps(panel_results(args.archive), indent=2))
