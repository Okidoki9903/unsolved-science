"""Compare Monarch Watch recovery reports and WWF–CONANP winter survey areas."""

import argparse
import csv
import hashlib
import json
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path


RECOVERY_SHA256 = "42baa3ee015126e4c3ba990789d4970470c9d8fc3ae75af45cada860ceb52a67"
PALOMAS_LABELS = ("Palomas", "Las Palomas", "San Antonio Albarranes")


def recoveries(path):
    if hashlib.sha256(path.read_bytes()).hexdigest() != RECOVERY_SHA256:
        raise ValueError("Recovery CSV differs from the pinned 22 April 2026 release")
    by_year = defaultdict(Counter)
    tags = defaultdict(set)
    with path.open(encoding="utf-8-sig", newline="") as stream:
        reader = csv.DictReader(stream)
        assert reader.fieldnames == ["Tag Code", "Report Season", "Location"]
        for row in reader:
            year = int(row["Report Season"])
            site = row["Location"].strip()
            code = row["Tag Code"].strip()
            by_year[year][site] += 1
            tags[code].add((year, site))
    return by_year, tags


def percent(value):
    return round(float(100 * value), 4)


def compare(by_year):
    area_path = Path(__file__).with_name("survey_areas.csv")
    results = []
    with area_path.open(newline="") as stream:
        for row in csv.DictReader(stream):
            year = int(row["season"])
            counts = by_year[year]
            total_count = sum(counts.values())
            rosario_count = counts["El Rosario"]
            area_total = Fraction(row["regional_total_ha"])
            area_share = Fraction(row["el_rosario_ha"]) / area_total
            recovery_share = Fraction(rosario_count, total_count)
            gap = recovery_share - area_share
            results.append({
                "report_season": year,
                "winter_survey": f"{year}-{year + 1}",
                "report_rows": total_count,
                "el_rosario_report_rows": rosario_count,
                "el_rosario_report_percent": percent(recovery_share),
                "el_rosario_survey_area_percent": percent(area_share),
                "gap_percentage_points": percent(gap),
                "gap_exact_fraction": str(gap),
                "palomas_report_rows_under_listed_labels": sum(
                    counts[label] for label in PALOMAS_LABELS
                ),
                "palomas_survey_area_percent": percent(Fraction(row["palomas_ha"]) / area_total),
            })
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("recovery_csv", type=Path)
    args = parser.parse_args()
    by_year, tags = recoveries(args.recovery_csv)
    report_rows = sum(sum(counts.values()) for counts in by_year.values())
    published_old_tag = tags["TR416"]
    assert published_old_tag == {(2025, "El Rosario")}
    result = {
        "archive_sha256": RECOVERY_SHA256,
        "archive_report_seasons": [min(by_year), max(by_year)],
        "report_rows": report_rows,
        "literal_unique_tag_codes": len(tags),
        "tag_codes_in_multiple_report_seasons": sum(
            len({year for year, _ in reports}) > 1 for reports in tags.values()
        ),
        "documented_old_tag": {
            "tagging_year_reported_by_monarch_watch": 1997,
            "physical_recovery_year_reported_by_monarch_watch": 2026,
            "public_spreadsheet_report_season": 2025,
            "site": "El Rosario",
        },
        "comparisons": compare(by_year),
    }
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
