"""Reconstruct matched examination pairs with exhaustive SQL joins and scalar sums."""

import argparse
from collections import Counter, defaultdict
import csv
from datetime import date
from hashlib import sha256
from itertools import product
import json
import math
from pathlib import Path
import sqlite3
from statistics import median


EXPECTED = "711fcbb5d5726fdf80d69fc3f96e42d9321da0cdb26240e027684ca56ceb71ef"
YEAR = 365.2425


def compare(actual, expected):
    if expected is None:
        assert actual is None
    else:
        assert math.isclose(actual, expected, rel_tol=2e-10, abs_tol=2e-10), (
            actual,
            expected,
        )


def quantile(values, probability):
    pos = (len(values) - 1) * probability
    i = int(pos)
    fraction = pos - i
    return values[i] * (1 - fraction) + values[min(i + 1, len(values) - 1)] * fraction


def load(path):
    assert sha256(path.read_bytes()).hexdigest() == EXPECTED
    db = sqlite3.connect(":memory:")
    db.execute("""CREATE TABLE visits(person TEXT, doctor TEXT, method INT, season INT, age TEXT,
                day INT, month INT, yearmonth TEXT, temp REAL, ambient REAL)""")
    with path.open(newline="") as stream:
        for row in csv.DictReader(stream):
            t = date.fromisoformat(row["date"].replace("/", "-"))
            db.execute(
                "INSERT INTO visits VALUES (?,?,?,?,?,?,?,?,?,?)",
                (
                    row["subject_id"],
                    row["doctor_id"],
                    int(row["method_bin"]),
                    int(row["season_bin"]),
                    row["age"],
                    t.toordinal(),
                    t.month,
                    t.strftime("%Y-%m"),
                    float(row["temp"]),
                    float(row["ambient_temp"]),
                ),
            )
    db.execute("""CREATE TEMP TABLE eligible AS SELECT v.* FROM visits v JOIN
                 (SELECT person, day FROM visits GROUP BY person,day HAVING count(*)=1) u
                 USING(person,day)""")
    db.execute("CREATE INDEX encounter_person ON eligible(person,day)")
    return db


def pairs(db, fields, minimum):
    # The column names below are fixed study specifications. Compare all chronological pairs.
    constraints = " AND ".join("a." + k + "=b." + k for k in fields)
    sql = f"""WITH options AS (
              SELECT a.person, a.doctor, b.doctor, a.method, b.method, a.day, b.day,
                     a.temp, b.temp, a.ambient, b.ambient,
                     row_number() OVER(PARTITION BY a.person ORDER BY
                           (b.day-a.day) DESC, a.day ASC, b.day ASC) AS rank
              FROM eligible a JOIN eligible b ON a.person=b.person
              WHERE b.day-a.day>=? AND {constraints}
              ) SELECT * FROM options WHERE rank=1 ORDER BY person"""
    return db.execute(sql, (minimum,)).fetchall()


def verify_pairs(rows, ref):
    assert len(rows) == ref["participants"]
    if not rows:
        return None
    assert len({r[0] for r in rows}) == len(rows)
    weights, products, by = [], [], defaultdict(list)
    first, last, years, delta, outside = [], [], [], [], []
    for _, doc, _, _, _, day0, day1, t0, t1, a0, a1, _ in rows:
        h = (day1 - day0) / YEAR
        d = t1 - t0
        weights.append(h * h)
        products.append(h * d)
        first.append(t0)
        last.append(t1)
        years.append(h)
        delta.append(d)
        outside.append(a1 - a0)
        by[doc].append((h * h, h * d))
    sw, sn = math.fsum(weights), math.fsum(products)
    span = sorted(years)
    for ix, probability in enumerate((0.25, 0.50, 0.75)):
        compare(quantile(span, probability), ref["span_years_quartiles"][ix])
    checked = {
        "interval_weighted_slope_c_per_decade": 10 * sn / sw,
        "elapsed_squared_years_sum": sw,
        "elapsed_years_times_temp_change_sum": sn,
        "mean_change_c": math.fsum(delta) / len(rows),
        "mean_first_c": math.fsum(first) / len(rows),
        "mean_last_c": math.fsum(last) / len(rows),
        "equal_person_slope_c_per_decade": math.fsum(
            10 * d / h for d, h in zip(delta, years)
        )
        / len(rows),
        "median_person_slope_c_per_decade": median(
            10 * d / h for d, h in zip(delta, years)
        ),
        "same_doctor_pairs": sum(r[1] == r[2] for r in rows),
        "tympanic_pairs": sum(r[3] == r[4] == 0 for r in rows),
        "oral_pairs": sum(r[3] == r[4] == 1 for r in rows),
    }
    ha = math.fsum(h * a for h, a in zip(years, outside))
    aa = math.fsum(a * a for a in outside)
    ad = math.fsum(a * d for a, d in zip(outside, delta))
    determinant = sw * aa - ha * ha
    if determinant:
        checked["ambient_adjusted_slope_c_per_decade"] = (
            10 * (sn * aa - ad * ha) / determinant
        )
        checked["ambient_difference_coefficient"] = (sw * ad - ha * sn) / determinant
    for name, value in checked.items():
        compare(value, ref[name])
    if checked["same_doctor_pairs"] != len(rows):
        assert ref["matched_doctors"] is None and ref["observer_concentration"] is None
        return None
    assert len(by) == ref["matched_doctors"]
    groups = [
        (math.fsum(x[0] for x in v), math.fsum(x[1] for x in v), len(v))
        for v in by.values()
    ]
    largest = max(groups, key=lambda x: x[0])
    concentration = ref["observer_concentration"]
    compare(largest[0] / sw, concentration["largest_elapsed_squared_weight_fraction"])
    compare(largest[2], concentration["people_in_largest_weight_group"])
    compare(
        max(x[2] for x in groups) / len(rows),
        concentration["largest_participant_fraction"],
    )
    if len(groups) > 1:
        estimates = [10 * (sn - n) / (sw - w) for w, n, _ in groups]
        compare(min(estimates), ref["leave_one_doctor_out_slope_range"][0])
        compare(max(estimates), ref["leave_one_doctor_out_slope_range"][1])
        compare(
            10 * (sn - largest[1]) / (sw - largest[0]),
            concentration["slope_excluding_largest_weight_observer"],
        )
    return groups


def exact_clinician_bootstrap(groups):
    # Every ordered draw of k equally likely clinician groups has mass k**(-k).
    k = len(groups)
    assert k == 6
    draws = []
    for assignment in product(groups, repeat=k):
        draws.append(
            10
            * math.fsum(x[1] for x in assignment)
            / math.fsum(x[0] for x in assignment)
        )
    draws.sort()
    return dict(
        ordered_draws=len(draws),
        probability_largest_group_absent=((k - 1) / k) ** k,
        exact_percentile_95=[quantile(draws, 0.025), quantile(draws, 0.975)],
        fraction_negative=sum(v < 0 for v in draws) / len(draws),
    )


def main(path, folder):
    target = json.loads((folder / "results.json").read_text())
    db = load(path)

    def scalar(query):
        return db.execute(query).fetchone()[0]

    for query, key in [
        ("SELECT count(*) FROM visits", "visits"),
        ("SELECT count(*) FROM eligible", "eligible_visits"),
        ("SELECT count(DISTINCT person) FROM visits", "participants"),
        ("SELECT count(DISTINCT doctor) FROM visits", "observers"),
    ]:
        assert scalar(query) == target[key]
    for group, key in [
        ("day", "dates_with_both_methods"),
        ("yearmonth", "year_months_with_both_methods"),
        ("person", "subjects_observed_by_both_methods"),
    ]:
        assert (
            scalar(
                f"SELECT count(*) FROM (SELECT {group} FROM visits GROUP BY {group} HAVING count(DISTINCT method)=2)"
            )
            == target[key]
        )
    for m, mn, mx, n, p, d in db.execute(
        "SELECT method,min(day),max(day),count(*),count(DISTINCT person), count(DISTINCT doctor) FROM visits GROUP BY method"
    ):
        key = "tympanic" if m == 0 else "oral"
        assert target["original_method_coverage"][key] == dict(
            visit_count=n,
            earliest=date.fromordinal(mn).isoformat(),
            latest=date.fromordinal(mx).isoformat(),
            people=p,
            observers=d,
        )
    primary = ["doctor", "method", "season"]
    specifications = {
        "primary": (primary, 365),
        "allow_different_observers": (["method", "season"], 365),
        "same_five_year_age_band": (primary + ["age"], 365),
        "same_calendar_month": (["doctor", "method", "month"], 365),
        "minimum_two_years": (primary, 731),
    }
    chosen = {k: pairs(db, *opts) for k, opts in specifications.items()}
    chosen["primary_tympanic"] = [r for r in chosen["primary"] if r[3] == r[4] == 0]
    chosen["primary_oral"] = [r for r in chosen["primary"] if r[3] == r[4] == 1]
    by = {k: verify_pairs(rows, target["paired"][k]) for k, rows in chosen.items()}
    all_visits = list(db.execute("SELECT day,method,temp FROM visits"))
    for name, add_method in [
        ("linear_trend", False),
        ("linear_trend_plus_method", True),
    ]:
        # Subtract method-specific means to remove the fitted group intercepts.
        categories = defaultdict(list)
        for day, method, temp in all_visits:
            categories[method if add_method else 0].append((day / YEAR, temp))
        xx, xy = [], []
        for group in categories.values():
            mean_x = math.fsum(x for x, _ in group) / len(group)
            mean_y = math.fsum(y for _, y in group) / len(group)
            xx.extend((x - mean_x) ** 2 for x, _ in group)
            xy.extend((x - mean_x) * (y - mean_y) for x, y in group)
        compare(
            10 * math.fsum(xy) / math.fsum(xx),
            target["all_visits"][name]["slope_c_per_decade"],
        )
    receipt = dict(
        source_sha256=EXPECTED,
        original_visits=target["visits"],
        nonunique_person_date_rows=target["visits"] - target["eligible_visits"],
        reconstructed_subject_counts={k: len(r) for k, r in chosen.items()},
        all_visits_regression_slopes_checked=2,
        method_calendar_support_checked=True,
        primary_exact_clinician_bootstrap=exact_clinician_bootstrap(by["primary"]),
    )
    (folder / "verification.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source", type=Path)
    p.add_argument("folder", type=Path)
    args = p.parse_args()
    main(args.source, args.folder)
