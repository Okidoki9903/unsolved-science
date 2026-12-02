"""Compare seven-day gaps in complete USGS daily mean discharge series."""

import argparse
import csv
import gzip
import hashlib
import io
import json
from collections import Counter, defaultdict
from datetime import date, timedelta
from decimal import Decimal
from fractions import Fraction
from pathlib import Path
from statistics import median
from urllib.parse import urlencode
from urllib.request import urlopen


SOURCE = "https://api.waterdata.usgs.gov/ogcapi/v1/collections/daily/items"
STATIONS = {
    "01013500": "Fish River near Fort Kent, ME",
    "01491000": "Choptank River near Greensboro, MD",
    "01646500": "Potomac River at Little Falls, MD",
    "08155200": "Barton Creek at SH 71 near Oak Hill, TX",
    "11266500": "Merced River at Pohono Bridge, CA",
    "12189500": "Sauk River near Sauk, WA",
}
WATER_YEARS = range(2001, 2025)
FIRST_TEST_YEAR = 2013
GAP = 7
SNAPSHOT = Path(__file__).with_name("siddsg7-streamflow-gap-timing-data.csv.gz")


def source_url(station):
    return SOURCE + "?" + urlencode({
        "f": "csv",
        "monitoring_location_id": f"USGS-{station}",
        "parameter_code": "00060",
        "statistic_id": "00003",
        "time": "2000-10-01/2024-09-30",
        "limit": 12000,
    })


def make_snapshot(input_directory):
    """Validate the raw service records and freeze just the analysis fields."""
    output = io.StringIO(newline="")
    writer = csv.writer(output, lineterminator="\n")
    writer.writerow(("station", "date", "approved_daily_mean_cfs", "qualifier"))
    for station in STATIONS:
        if input_directory is None:
            with urlopen(source_url(station), timeout=60) as response:
                body = response.read().decode("utf-8-sig")
        else:
            body = (input_directory / f"{station}.csv").read_text(encoding="utf-8-sig")
        rows = sorted(csv.DictReader(io.StringIO(body)), key=lambda row: row["time"])
        for row in rows:
            assert row["monitoring_location_id"] == f"USGS-{station}"
            assert (row["parameter_code"], row["statistic_id"]) == ("00060", "00003")
            assert (row["unit_of_measure"], row["approval_status"]) == ("ft^3/s", "Approved")
            writer.writerow((station, row["time"], row["value"], row["qualifier"]))
    return output.getvalue().encode()


def load_years(data):
    years = defaultdict(list)
    qualifiers = Counter()
    for row in csv.DictReader(io.StringIO(data.decode())):
        day = date.fromisoformat(row["date"])
        station = row["station"]
        water_year = day.year + int(day.month >= 10)
        flow = Decimal(row["approved_daily_mean_cfs"])
        assert flow.is_finite() and flow >= 0
        years[station, water_year].append((day, flow, row["qualifier"]))
        qualifiers[row["qualifier"] or "unmarked"] += 1

    assert set(years) == {(station, year) for station in STATIONS for year in WATER_YEARS}
    for (_, water_year), rows in years.items():
        start = date(water_year - 1, 10, 1)
        days = (date(water_year, 10, 1) - start).days
        assert [row[0] for row in rows] == [start + timedelta(days=i) for i in range(days)]
    return years, qualifiers


def gap_maxima(flows):
    prefix = [Decimal(0)]
    suffix = [Decimal(0)]
    for flow in flows:
        prefix.append(max(prefix[-1], flow))
    for flow in reversed(flows):
        suffix.append(max(suffix[-1], flow))
    return [max(prefix[i], suffix[len(flows) - (i + GAP)]) for i in range(len(flows) - GAP + 1)]


def assess_year(rows, training_peak_month):
    dates, flows, qualifiers = zip(*rows, strict=True)
    full = max(flows)
    assert full > 0
    peak = flows.index(full)
    maxima = gap_maxima(flows)
    peak_start = min(max(peak - GAP // 2, 0), len(maxima) - 1)
    retained_peak = maxima[peak_start]
    retained_peak_index = next(
        i for i, flow in enumerate(flows)
        if flow == retained_peak and (i < peak_start or i >= peak_start + GAP)
    )
    peak_months = Counter(day.month for day in dates[peak_start:peak_start + GAP])
    matched = [
        retained for i, retained in enumerate(maxima)
        if Counter(day.month for day in dates[i:i + GAP]) == peak_months
    ]
    seasonal = [
        retained for i, retained in enumerate(maxima)
        if dates[i].month == dates[i + GAP - 1].month == training_peak_month
    ]
    # Independently check every retained maximum by deleting the observations.
    assert maxima == [max(flows[:i] + flows[i + GAP:]) for i in range(len(maxima))]
    return {
        "full": full,
        "peak_date": dates[peak],
        "peak_qualifier": qualifiers[peak],
        "peak_gap_start": dates[peak_start],
        "peak_gap": retained_peak,
        "peak_gap_retained_date": dates[retained_peak_index],
        "peak_gap_retained_qualifier": qualifiers[retained_peak_index],
        "uniform_windows": len(maxima),
        "uniform_lower": sum(retained < full for retained in maxima),
        "uniform_lower_by_10pct": sum(10 * retained <= 9 * full for retained in maxima),
        "month_matched_windows": len(matched),
        "month_matched_lower": sum(retained < full for retained in matched),
        "month_matched_lower_by_10pct": sum(10 * retained <= 9 * full for retained in matched),
        "month_matched_range_cfs": [min(matched), max(matched)],
        "training_month_windows": len(seasonal),
        "training_month_lower": sum(retained < full for retained in seasonal),
        "training_month_lower_by_10pct": sum(10 * retained <= 9 * full for retained in seasonal),
    }


def percent(ratio):
    return round(float(ratio * 100), 6)


def summarize(rows, include_training_month=False):
    stats = {}
    variants = ["uniform", "month_matched"]
    if include_training_month:
        variants.append("training_month")
    for variant in variants:
        for loss in ("lower", "lower_by_10pct"):
            probabilities = [Fraction(row[f"{variant}_{loss}"], row[f"{variant}_windows"]) for row in rows]
            stats[f"{variant}_probability_{loss}_percent"] = percent(sum(probabilities) / len(rows))
    losses = [1 - Fraction(row["peak_gap"]) / Fraction(row["full"]) for row in rows]
    stats["peak_gap_lower_years"] = sum(loss > 0 for loss in losses)
    stats["peak_gap_lower_by_10pct_years"] = sum(loss >= Fraction(1, 10) for loss in losses)
    stats["peak_gap_median_loss_percent"] = percent(median(losses))
    stats["peak_gap_max_loss_percent"] = percent(max(losses))
    unmarked = [
        loss for row, loss in zip(rows, losses, strict=True)
        if not row["peak_qualifier"] and not row["peak_gap_retained_qualifier"]
    ]
    stats["unmarked_full_and_retained_maxima_years"] = len(unmarked)
    stats["unmarked_full_and_retained_maxima_lower_by_10pct_years"] = sum(
        loss >= Fraction(1, 10) for loss in unmarked
    )
    return stats


def training_peak_months(years):
    peak_months = {}
    for station in STATIONS:
        counts = Counter()
        for year in range(WATER_YEARS.start, FIRST_TEST_YEAR):
            peak_date, _, _ = max(years[station, year], key=lambda row: row[1])
            counts[peak_date.month] += 1
        # Ties go to the earliest month of the October–September water year.
        peak_months[station] = max(range(1, 13), key=lambda month: (counts[month], -((month - 10) % 12)))
    return peak_months


def stringify(value):
    if isinstance(value, (date, Decimal)):
        return str(value)
    raise TypeError(f"Cannot encode {type(value)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    inputs = parser.add_mutually_exclusive_group()
    inputs.add_argument("--refresh", action="store_true", help="download and validate fresh USGS records")
    inputs.add_argument("--source-directory", type=Path, help="use previously downloaded USGS CSV files")
    parser.add_argument("--write-snapshot", type=Path, help="also store the validated input as gzip CSV")
    arguments = parser.parse_args()
    if arguments.refresh or arguments.source_directory is not None:
        data = make_snapshot(arguments.source_directory)
    else:
        data = gzip.decompress(SNAPSHOT.read_bytes())
    years, qualifiers = load_years(data)
    if arguments.write_snapshot:
        arguments.write_snapshot.write_bytes(gzip.compress(data, mtime=0))

    fixed_months = training_peak_months(years)
    assessed = {key: assess_year(rows, fixed_months[key[0]]) for key, rows in years.items()}
    test_rows = [row for (_, year), row in assessed.items() if year >= FIRST_TEST_YEAR]
    output = {
        "first_water_year": WATER_YEARS.start,
        "last_water_year": WATER_YEARS.stop - 1,
        "first_test_year_for_training_month_control": FIRST_TEST_YEAR,
        "days_removed_per_year": GAP,
        "station_years": len(years),
        "total_daily_observations": sum(map(len, years.values())),
        "snapshot_uncompressed_sha256": hashlib.sha256(data).hexdigest(),
        "qualifiers_including_unmarked": qualifiers,
        "all_stations": summarize(list(assessed.values())),
        "all_stations_test_period": summarize(test_rows, include_training_month=True),
        "stations": {},
    }
    for station, name in STATIONS.items():
        station_years = {year: assessed[station, year] for year in WATER_YEARS}
        output["stations"][station] = {
            "name": name,
            "source": source_url(station),
            "training_peak_month": fixed_months[station],
            "test_period_summary": summarize(
                [row for year, row in station_years.items() if year >= FIRST_TEST_YEAR],
                include_training_month=True,
            ),
            "years": station_years,
        }
    print(json.dumps(output, indent=2, default=stringify))


if __name__ == "__main__":
    main()
