#!/usr/bin/env python3
"""Replay exact count agreement and membership disagreement in the WCSI ERA5 table."""

import argparse
from collections import Counter
from fractions import Fraction
import hashlib
from itertools import combinations
import json
from pathlib import Path
import tempfile
from urllib.request import urlretrieve

import pandas as pd

SOURCE = "https://zenodo.org/api/records/19825153/files/WCSI_summary_all.parquet/content"
SHA256 = "8818d235a0d59c2455ec8b06d74cfeeb43fc3be81846c542ca6c94cd2e0c095e"
FLAGS = ("WCS", "WCSI", "H2017-nolat", "H2017")


def encode(bits):
    return sum(1 << i for i, yes in enumerate(bits) if yes)


def label(rule):
    # Pick a concise upward extension from observed profiles to all possible profiles.
    allowed = [m for m in range(1, 16) if any(m & p == m for p in rule)]
    expressions = []
    for size in range(1, len(allowed) + 1):
        for terms in combinations(allowed, size):
            if frozenset(p for p in MASKS if any(p & m == m for m in terms)) == rule:
                expressions.append((
                    sum(m.bit_count() for m in terms),
                    " OR ".join("(" + " AND ".join(
                        name for i, name in enumerate(FLAGS) if m & 1 << i
                    ) + ")" for m in terms),
                ))
        if expressions:
            return min(expressions)[1]
    raise AssertionError("No monotone expression")


MASKS = (0, 1, 3, 4, 5, 7, 12, 13, 15)
LABELS = {}


def rules():
    direct = set()
    for bits in range(1 << len(MASKS)):
        yes = frozenset(p for i, p in enumerate(MASKS) if bits & 1 << i)
        if 0 not in yes and 15 in yes and all(
            q in yes for p in yes for q in MASKS if p & q == p
        ):
            direct.add(yes)
    # Full truth tables, then identify rules that agree on all observed profiles.
    from_full_cube = set()
    full_count = 0
    for table in range(1 << 16):
        if table & 1 or not table & (1 << 15):
            continue
        if all(
            not table & (1 << p) or table & (1 << q)
            for p in range(16) for q in range(16) if p & q == p
        ):
            full_count += 1
            from_full_cube.add(frozenset(p for p in MASKS if table & (1 << p)))
    assert full_count == 166
    assert direct == from_full_cube and len(direct) == 18
    LABELS.update((r, label(r)) for r in direct)
    return sorted(direct, key=lambda r: tuple(sorted(r)))


def read_table(path):
    with path.open("rb") as stream:
        assert hashlib.file_digest(stream, "sha256").hexdigest() == SHA256
    original = pd.read_parquet(
        path, columns=["id_era5", "storm_start", *FLAGS, "id_ibtracs",
                       "weak_match", "ibtracs_short", "ibtracs_nature"]
    )
    rows = original.loc[original.id_era5.ge(0) & original.storm_start.dt.year.between(1980, 2023)]
    record = rows[["id_era5", "storm_start", *FLAGS]].drop_duplicates()
    assert record.id_era5.is_unique
    track_links = set(rows.loc[
        rows.id_ibtracs.ne("") & ~rows.weak_match
        & ~rows.ibtracs_short & rows.ibtracs_nature.eq("TS"), "id_era5"
    ])
    profile = [encode(bits) for bits in record[list(FLAGS)].itertuples(index=False, name=None)]
    assert tuple(sorted(set(profile))) == MASKS
    return [
        (int(track), int(year), mask, track in track_links)
        for track, year, mask in zip(record.id_era5, record.storm_start.dt.year, profile, strict=True)
    ]


def slope(years, counts):
    n = len(years)
    return Fraction(
        10 * (n * sum(x * y for x, y in zip(years, counts, strict=True)) - sum(years) * sum(counts)),
        n * sum(y * y for y in years) - sum(years) ** 2,
    )


def calculate(tracks, expressions):
    outcome = {"track_count": len(tracks), "flag_order": FLAGS, "observed_profiles": MASKS,
               "all_monotone_rules": [sorted(r) for r in expressions], "windows": {}}
    wcs = frozenset(p for p in MASKS if p & 1)
    wcsi = frozenset(p for p in MASKS if p & 2)
    h2017 = frozenset(p for p in MASKS if p & 8)
    assert wcsi in expressions and wcs in expressions and h2017 in expressions
    for start, stop in ((1980, 2023), (1980, 2001), (2002, 2023), (1990, 2023)):
        years = tuple(range(start, stop + 1))
        subset = [record for record in tracks if start <= record[1] <= stop]
        census = Counter((year, mask) for _, year, mask, _ in subset)
        by_profile = Counter(mask for _, _, mask, _ in subset)
        by_linked_profile = Counter(mask for _, _, mask, linked in subset if linked)
        totals = {r: sum(by_profile[m] for m in r) for r in expressions}
        linked_totals = {r: sum(by_linked_profile[m] for m in r) for r in expressions}
        annual = {r: tuple(sum(census[year, m] for m in r) for year in years) for r in expressions}
        slopes = {r: slope(years, annual[r]) for r in expressions}
        comparisons = []

        for a, b in combinations(expressions, 2):
            common = sum(by_profile[m] for m in a & b)
            union = totals[a] + totals[b] - common
            comparisons.append((
                Fraction(common, union), abs(totals[a] - totals[b]), a, b
            ))

        def details(pair):
            if pair is None:
                return None
            similarity, difference, a, b = pair
            a_only, b_only, both = (
                {track for track, _, m, _ in subset if m in group}
                for group in (a - b, b - a, a & b)
            )
            assert len(a_only) + len(both) == totals[a]
            assert len(b_only) + len(both) == totals[b]
            assert similarity == Fraction(len(both), len(a_only) + len(both) + len(b_only))
            linked = {track for track, _, _, yes in subset if yes}
            assert len(linked & (a_only | both)) == linked_totals[a]
            assert len(linked & (b_only | both)) == linked_totals[b]
            loo = {
                r: [slope(years[:i] + years[i+1:], annual[r][:i] + annual[r][i+1:])
                    for i in range(len(years))]
                for r in (a, b)
            }
            return {
                "rules": [LABELS[a], LABELS[b]], "profiles": [sorted(a), sorted(b)],
                "accepted": [totals[a], totals[b]], "mean_count_gap": str(Fraction(difference, len(years))),
                "strong_linked_counts": [linked_totals[a], linked_totals[b]],
                "only_a_both_only_b": [len(a_only), len(both), len(b_only)],
                "strong_linked_only_a_both_only_b": [len(linked & group) for group in (a_only, both, b_only)],
                "jaccard": str(similarity),
                "slopes_tracks_per_decade": [str(slopes[a]), str(slopes[b])],
                "leave_one_year_out_slope_ranges": [[str(min(loo[r])), str(max(loo[r]))] for r in (a,b)],
                "maximum_annual_count_difference": max(abs(x-y) for x, y in zip(annual[a], annual[b], strict=True)),
                "annual_counts": [annual[a], annual[b]],
            }

        def select(predicate):
            return details(next(iter(sorted(
                (row for row in comparisons if predicate(row)),
                key=lambda row: (row[0], row[1], sorted(row[2]), sorted(row[3])),
            )), None))

        minimum = [
            select(lambda row: row[1] <= tolerance * len(years))
            for tolerance in (Fraction(1, 4), Fraction(1, 2), 1, 2, 5)
        ]
        calibrated = select(lambda row: row[1] <= len(years) and
                            abs(linked_totals[row[2]] - linked_totals[row[3]]) <= len(years))
        anchor = select(lambda row: row[1] <= len(years) and wcsi in row[2:])
        opposite = [row for row in comparisons if row[1] <= len(years)
                    and slopes[row[2]] * slopes[row[3]] < 0]
        opposite_cases = [details(row) for row in opposite]
        named = select(lambda row: frozenset(row[2:]) == frozenset((wcs, h2017)))
        outcome["windows"][f"{start}-{stop}"] = {
            "years": years, "tracks": len(subset),
            "profile_census": {str(m): [by_profile[m], by_linked_profile[m]] for m in MASKS},
            "least_overlap_by_tolerance": dict(zip(("0.25", "0.5", "1", "2", "5"), minimum)),
            "least_overlap_with_both_totals_within_one_per_year": calibrated,
            "least_overlap_with_WCSI_within_one_per_year": anchor,
            "opposite_sign_pairs_within_one_per_year": opposite_cases,
            "WCS_H2017": named,
        }
    return outcome


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--parquet", type=Path)
    parser.add_argument("--write-results", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        path = args.parquet or Path(folder) / "summary.parquet"
        if not args.parquet:
            urlretrieve(SOURCE, path)
        outcome = calculate(read_table(path), rules())
    serialized = json.dumps(outcome, indent=2) + "\n"
    if args.write_results:
        args.write_results.write_text(serialized)
    else:
        assert serialized == Path(__file__).with_name("results.json").read_text()
        print("PASS: two complete rule enumerations and exact ERA5 track-set checks")


if __name__ == "__main__":
    main()
