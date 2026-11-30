"""Compare Chandler harmonic fits with explicitly resolved seasonal terms."""

import argparse
import csv
import gzip
import hashlib
import io
import json
from collections import defaultdict
from cmath import exp, phase
from datetime import date, timedelta
from math import degrees, sqrt, tau
from pathlib import Path


SNAPSHOT = Path(__file__).with_name("siddsg7-chandler-annual-leakage-data.csv.gz")
START = date(2001, 1, 1)
END = date(2026, 11, 1)
ANNUAL = 365.25
CHANDLER = 433.0
LATEST = "20u24"
OLDER = "20"
SOURCES = {
    LATEST: "https://datacenter.iers.org/products/eop/long-term/c04_20u24/csv/eopc04_20u24.1962-now.csv",
    OLDER: "https://datacenter.iers.org/products/eop/long-term/c04_20/csv/eopc04_20.1962-now.csv",
}
CALENDAR_WINDOWS = [(date(year, 1, 1), date(year + 4, 1, 1)) for year in range(2001, 2022, 4)]
RECENT_WINDOWS = [(date(2026 - years, 11, 1), END) for years in (3, 4, 5, 6)]
BASIC = ("offset", "trend", "chandler_prograde", "chandler_retrograde")
SEASONAL = ("annual_prograde", "annual_retrograde", "semiannual_prograde", "semiannual_retrograde")
ANNUAL_DRIFT = ("annual_prograde_drift", "annual_retrograde_drift")


def parse_raw(directory):
    output = io.StringIO(newline="")
    writer = csv.writer(output, lineterminator="\n")
    writer.writerow(("product", "date", "mjd", "x_arcsec", "y_arcsec"))
    for product in SOURCES:
        with (directory / f"iers-{product}.csv").open(newline="") as source:
            for row in csv.DictReader(source, delimiter=";"):
                day = date(int(row["Year"]), int(row["Month"]), int(row["Day"]))
                if START <= day < END:
                    mjd = float(row["MJD"])
                    assert mjd.is_integer()
                    writer.writerow((product, day.isoformat(), int(mjd), row["x_pole"], row["y_pole"]))
    return output.getvalue().encode()


def load(data):
    products = defaultdict(dict)
    for row in csv.DictReader(io.StringIO(data.decode())):
        product, day = row["product"], date.fromisoformat(row["date"])
        assert day not in products[product]
        assert int(row["mjd"]) == (day - date(1858, 11, 17)).days
        products[product][day] = 1000 * complex(float(row["x_arcsec"]), -float(row["y_arcsec"]))
    return products


def design(n, period=CHANDLER):
    days = [i - (n - 1) / 2 for i in range(n)]
    columns = {
        "offset": [1] * n,
        "trend": [day / ANNUAL for day in days],
    }
    for label, days_per_cycle in (("chandler", period), ("annual", ANNUAL), ("semiannual", ANNUAL / 2)):
        forward = [exp(1j * tau * day / days_per_cycle) for day in days]
        columns[f"{label}_prograde"] = forward
        columns[f"{label}_retrograde"] = [value.conjugate() for value in forward]
    for label in ("annual_prograde", "annual_retrograde"):
        columns[f"{label}_drift"] = [value * trend for value, trend in zip(columns[label], columns["trend"], strict=True)]
    return columns


def inner(left, right):
    return sum(x.conjugate() * y for x, y in zip(left, right, strict=True))


def fit(columns, values, terms):
    """Complex least squares via reorthogonalized Gram–Schmidt and backsolve."""
    orthonormal = []
    triangular = [[0j] * len(terms) for _ in terms]
    for j, term in enumerate(terms):
        column = columns[term]
        for _ in range(2):
            for i, basis in enumerate(orthonormal):
                projection = inner(basis, column)
                triangular[i][j] += projection
                column = [x - projection * q for x, q in zip(column, basis, strict=True)]
        scale = sqrt(inner(column, column).real)
        assert scale > 1e-10
        triangular[j][j] = scale
        orthonormal.append([x / scale for x in column])
    coordinates = [inner(q, values) for q in orthonormal]
    coefficients = [0j] * len(terms)
    for i in reversed(range(len(terms))):
        upper = sum(triangular[i][j] * coefficients[j] for j in range(i + 1, len(terms)))
        coefficients[i] = (coordinates[i] - upper) / triangular[i][i]
    return dict(zip(terms, coefficients, strict=True))


def predict(columns, coefficients):
    relevant = [columns[key] for key in coefficients]
    return [sum(coef * value for coef, value in zip(coefficients.values(), row, strict=True)) for row in zip(*relevant, strict=True)]


def component(value):
    return {
        "real_mas": round(value.real, 6),
        "imaginary_mas": round(value.imag, 6),
        "radius_mas": round(abs(value), 6),
        "phase_deg_at_window_midpoint": round(degrees(phase(value)), 6),
    }


def assess(days, start, end):
    n = (end - start).days
    values = [days[start + timedelta(days=i)] for i in range(n)]
    columns = design(n)
    unadjusted = fit(columns, values, BASIC)
    joint = fit(columns, values, BASIC + SEASONAL)
    drifting_annual = fit(columns, values, BASIC + SEASONAL + ANNUAL_DRIFT)
    seasonal = predict(columns, {term: joint[term] for term in SEASONAL})
    leakage = fit(columns, seasonal, BASIC)
    term = "chandler_prograde"
    assert abs(unadjusted[term] - joint[term] - leakage[term]) < 1e-8

    # An annual-only signal supplies a direct leakage and recovery check.
    control = predict(columns, {"annual_prograde": 100 + 0j})
    false_fit = fit(columns, control, BASIC)[term]
    assert abs(fit(columns, control, BASIC + SEASONAL)[term]) < 1e-8

    residuals = [y - fitted for y, fitted in zip(values, predict(columns, joint), strict=True)]
    assert all(abs(inner(columns[name], residuals)) / n < 1e-8 for name in BASIC + SEASONAL)
    return {
        "start_inclusive": start.isoformat(),
        "end_exclusive": end.isoformat(),
        "daily_observations": n,
        "chandler_without_seasonal_terms": component(unadjusted[term]),
        "joint_chandler": component(joint[term]),
        "joint_chandler_with_drifting_annual_envelope": component(drifting_annual[term]),
        "joint_annual": component(joint["annual_prograde"]),
        "seasonal_leakage_into_unadjusted_chandler": component(leakage[term]),
        "annual_only_100_mas_control_apparent_chandler": component(false_fit),
        "joint_chandler_radius_by_period_days": {
            period: round(abs(fit(design(n, period), values, BASIC + SEASONAL)[term]), 6)
            for period in (430, 431, 432, 433, 434)
        },
        "joint_residual_rms_mas": round(sqrt(sum(abs(item) ** 2 for item in residuals) / n), 6),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input-directory", type=Path, help="directory with both original IERS CSV files")
    parser.add_argument("--write-snapshot", type=Path, help="store the frozen projection as gzip CSV")
    args = parser.parse_args()
    data = parse_raw(args.input_directory) if args.input_directory else gzip.decompress(SNAPSHOT.read_bytes())
    products = load(data)
    assert set(products) == set(SOURCES)
    if args.write_snapshot:
        args.write_snapshot.write_bytes(gzip.compress(data, mtime=0))
    latest, older = products[LATEST], products[OLDER]
    result = {
        "source_urls": SOURCES,
        "last_date_per_snapshot": {name: max(rows).isoformat() for name, rows in products.items()},
        "snapshot_uncompressed_sha256": hashlib.sha256(data).hexdigest(),
        "annual_period_days": ANNUAL,
        "chandler_period_days": CHANDLER,
        "beat_period_years": CHANDLER / (CHANDLER - ANNUAL),
        "latest_fixed_calendar_windows": [assess(latest, start, end) for start, end in CALENDAR_WINDOWS],
        "older_fixed_calendar_windows": [assess(older, start, end) for start, end in CALENDAR_WINDOWS],
        "latest_recent_window_sensitivity": [assess(latest, start, end) for start, end in RECENT_WINDOWS],
    }
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
