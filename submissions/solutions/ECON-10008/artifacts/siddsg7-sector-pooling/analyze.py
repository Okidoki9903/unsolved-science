#!/usr/bin/env python3
"""Enumerate two-industry reversals in ITPD-E R2025 on complete quartets."""

import argparse
from collections import Counter
import csv
from dataclasses import dataclass
from decimal import Decimal, localcontext
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import re
from zipfile import ZipFile


COUNTRIES = tuple("AUT BEL DEU DNK ESP FIN FRA ITA NLD POL PRT SWE".split())
YEARS = range(2018, 2024)
MEMBER = "ITPD_E_R2025_no_names.csv"
ARCHIVE_HASH = "71fb03a3220afdba93d2d8ba730a187705f4e64a86871c0acba36a718fa85240"
SELECTED_HASH = "6c8c9e96e7fe21e4dfd37f2c6f515bae0930c37a7b41722182a3ced4aca2f264"
HEADER = ("exporter_iso3,exporter_iso3_dynamic,importer_iso3,importer_iso3_dynamic,"
          "broad_sector,industry_id,year,trade,flag_mirror,flag_zero")
SCALE = 10**19


@dataclass(frozen=True)
class Quartet:
    industry: int
    sector: str
    values: tuple
    cross_flags: tuple

    def products(self):
        return products(self.values)


def products(values):
    domestic_a, domestic_b, trade_ab, trade_ba = values
    return domestic_a * domestic_b, trade_ab * trade_ba


def digest(path):
    hashed = sha256()
    with path.open("rb") as handle:
        for block in iter(lambda: handle.read(1024 * 1024), b""):
            hashed.update(block)
    return hashed.hexdigest()


def project(archive_path, output):
    if digest(archive_path) != ARCHIVE_HASH:
        raise ValueError("Unexpected archive fingerprint")
    countries = "|".join(COUNTRIES)
    pattern = re.compile(
        rf"^(?:{countries}),[^,]*,(?:{countries}),[^,]*,[^,]*,[0-9]+,"
        rf"(?:{'|'.join(map(str, YEARS))}),".encode()
    )
    with ZipFile(archive_path) as archive, archive.open(MEMBER) as handle, output.open("wb") as out:
        header = handle.readline()
        if header.decode("utf-8").strip() != HEADER:
            raise ValueError("Unexpected header")
        out.write(header)
        for line in handle:
            if pattern.match(line):
                out.write(line)


def read_flows(selected):
    if digest(selected) != SELECTED_HASH:
        raise ValueError("Unexpected projection fingerprint")
    flows = {}
    with selected.open(newline="") as handle:
        for row in csv.DictReader(handle):
            trade = Decimal(row["trade"])
            fixed = int(trade * SCALE)
            assert Decimal(fixed) / SCALE == trade and trade >= 0
            key = (int(row["year"]), int(row["industry_id"]),
                   row["exporter_iso3"], row["importer_iso3"])
            assert key not in flows
            flows[key] = (fixed, row["flag_mirror"], row["flag_zero"], row["broad_sector"])
    return flows


def get_quartets(flows, year, country_a, country_b):
    pairs = ((country_a, country_a), (country_b, country_b),
             (country_a, country_b), (country_b, country_a))
    for industry in range(1, 171):
        rows = [flows.get((year, industry, a, b)) for a, b in pairs]
        if any(row is None or row[0] == 0 for row in rows):
            continue
        assert all(row[2] == "p" and row[3] == rows[0][3] for row in rows)
        yield Quartet(industry, rows[0][3], tuple(row[0] for row in rows),
                       (rows[2][1], rows[3][1]))


def direction(values):
    domestic, foreign = products(values)
    return (domestic > foreign) - (domestic < foreign)


def sign_robust_to_one_percent(values, sign):
    domestic, foreign = products(values)
    small, large = (foreign, domestic) if sign > 0 else (domestic, foreign)
    return large * 99**2 > small * 101**2


def ratio(values):
    home, cross = products(values)
    return (Decimal(home) / cross).sqrt()


def example(year, countries, first, second, pool):
    decimals = lambda values: [str(Decimal(value) / SCALE) for value in values]
    with localcontext() as ctx:
        ctx.prec = 45
        home_roots, cross_roots = map(sum, zip(*(
            (Decimal(h).sqrt(), Decimal(x).sqrt())
            for h, x in (first.products(), second.products()))))
        home, cross = products(pool)
        decomposition = {
            "cross_geometric_weighted_industry_ratio": f"{home_roots / cross_roots:.10f}",
            "rho_home": f"{Decimal(home).sqrt() / home_roots:.10f}",
            "rho_cross": f"{Decimal(cross).sqrt() / cross_roots:.10f}",
        }
        return {
            "year": year, "countries": countries, "industries": [first.industry, second.industry],
            "broad_sectors": [first.sector, second.sector],
            "first": decimals(first.values), "second": decimals(second.values),
            "pooled": decimals(pool), "cross_flags": [first.cross_flags, second.cross_flags],
            "ratios": [f"{ratio(q):.10f}" for q in (first.values, second.values, pool)],
            "decomposition": decomposition,
        }


def analyze(flows):
    by_year = {}
    examples = []
    distinct_reversal_cases = set()
    for year in YEARS:
        counts = Counter()
        for countries in combinations(COUNTRIES, 2):
            quartets = list(get_quartets(flows, year, *countries))
            counts["country_pairs"] += 1
            counts["country_pairs_with_support"] += bool(quartets)
            counts["complete_quartets"] += len(quartets)
            counts["positive_home_quartets"] += sum(direction(q.values) > 0 for q in quartets)
            counts["negative_home_quartets"] += sum(direction(q.values) < 0 for q in quartets)

            for sign, key in ((1, "positive"), (-1, "negative")):
                peers = [q for q in quartets if direction(q.values) == sign]
                counts[key + "_eligible"] += len(peers) * (len(peers) - 1) // 2
                for left, right in combinations(peers, 2):
                    pool = tuple(a + b for a, b in zip(left.values, right.values))
                    pooled_sign = direction(pool)
                    counts[key + "_pooled_tie"] += pooled_sign == 0
                    if pooled_sign == -sign:
                        counts[key + "_reversal"] += 1
                        counts[key + "_reversal_same_broad_sector"] += left.sector == right.sector
                        counts[key + "_reversal_cross_flags_zero"] += (
                            left.cross_flags == right.cross_flags == ("0", "0"))
                        counts[key + "_reversal_robust_at_one_percent"] += all(
                            sign_robust_to_one_percent(values, direction(values))
                            for values in (left.values, right.values, pool))
                        distinct_reversal_cases.add((year, countries))
                        examples.append(example(year, countries, left, right, pool))
        by_year[year] = dict(counts)
    return by_year, examples, len(distinct_reversal_cases)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path)
    parser.add_argument("--selection", type=Path, required=True)
    args = parser.parse_args()
    if args.archive:
        project(args.archive, args.selection)
    flows = read_flows(args.selection)
    assert len(flows) == 137370
    by_year, examples, country_pair_years = analyze(flows)
    total = sum((Counter(counts) for counts in by_year.values()), Counter())
    assert total["positive_eligible"] == 582296 and total["positive_reversal"] == 0
    assert total["negative_eligible"] == 157 and total["negative_reversal"] == 36
    assert total["negative_reversal_robust_at_one_percent"] == 33
    assert direction((12, 12, 100, 1)) == direction((12, 12, 1, 100)) == 1
    assert direction((24, 24, 101, 101)) == -1
    assert any(case["year"] == 2022 and case["countries"] == ("DEU", "NLD")
               and case["industries"] == [56, 69] for case in examples)
    print(json.dumps({"source_rows": len(flows), "countries": COUNTRIES,
                      "totals": dict(total), "by_year": by_year,
                      "distinct_country_pair_years_with_reversal": country_pair_years,
                      "exact_reversals": examples}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
