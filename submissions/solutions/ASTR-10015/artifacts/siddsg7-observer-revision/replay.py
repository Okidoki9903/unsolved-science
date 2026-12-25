"""Compare historical sunspot counts, sampled days and observer coverage."""
import argparse
import csv
import hashlib
import json
from collections import Counter, defaultdict
from datetime import date
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent
YEARS = range(1716, 1727)
NAMES = {"ROST": 127, "ALISCHER": 131, "WURZELBAU": 76, "HAUSEN": 144}
REMOVE = {127, 131, 144, 145}
SOURCES = {
    "vaquero.csv": "b2e8ac30b2643018490298e68ffe22f0c98a12da4921418a44b478edb49a4028",
    "carrasco-mrt.txt": "e7403a6171a4de3ed65a757d7b36d033279ba96b96927ed055119a96dc87b72f",
}
# Carrasco et al. (2024), Table 4. Old and revised active and spotless day counts.
PUBLISHED = (
    (169, 143, 169, 143), (202, 63, 202, 63), (77, 66, 77, 67),
    (221, 25, 225, 43), (188, 54, 188, 72), (137, 57, 137, 90),
    (53, 19, 53, 6), (4, 1, 4, 1), (9, 1, 9, 1), (63, 32, 51, 32),
    (250, 9, 253, 8),
)


def project(folder, destination):
    sources = {name: folder / name for name in SOURCES}
    for name, path in sources.items():
        assert hashlib.sha256(path.read_bytes()).hexdigest() == SOURCES[name], path
    with destination.open("w", newline="", encoding="utf-8") as output:
        writer = csv.writer(output, lineterminator="\n")
        writer.writerow(["archive", "date", "station", "groups", "group_limit", "spots", "spot_limit"])
        with sources["vaquero.csv"].open(encoding="utf-8") as stream:
            data = (line for line in stream if line[:4].isdigit())
            for row in csv.reader(data):
                year, month, day, station, available, groups = map(int, row)
                if year in YEARS and station > 0 and available == 1 and groups >= 0:
                    writer.writerow(("V16", date(year, month, day), station, groups, "", "", ""))
        with sources["carrasco-mrt.txt"].open(encoding="utf-8") as stream:
            for line in stream:
                if not line[:4].isdigit():
                    continue
                year, month, day = (int(line[0:4]), int(line[5:7]), int(line[8:10]))
                assert year in YEARS
                writer.writerow((
                    "C24", date(year, month, day), NAMES[line[20:29].strip()],
                    line[12:14].strip(), line[11].strip(), line[16:19].strip(), line[15].strip(),
                ))


def observations(path):
    records = {"V16": {}, "C24": {}}
    with path.open(newline="", encoding="utf-8") as stream:
        for row in csv.DictReader(stream):
            key = date.fromisoformat(row["date"]), int(row["station"])
            values = records[row["archive"]]
            assert key not in values and key[0].year in YEARS
            group = int(row["groups"]) if row["groups"] else None
            spot = int(row["spots"]) if row["spots"] else None
            assert row["group_limit"] in {"", ">"} and row["spot_limit"] in {"", ">"}
            activity = ((group or 0) > 0 or (spot or 0) > 0
                        or row["group_limit"] == ">" or row["spot_limit"] == ">")
            quantified = group is not None and row["group_limit"] == ""
            values[key] = (group, activity, quantified)
    assert tuple(map(len, records.values())) == (2458, 916)
    return records["V16"], records["C24"]


def daily(records):
    by_day = defaultdict(dict)
    for (day, station), (_, active, _) in records.items():
        by_day[day][station] = active
    return by_day


def day_states(daily_records):
    return {day: "active" if any(stations.values()) else "spotless"
            for day, stations in daily_records.items()}


def state_changes(first, second, year):
    days = sorted(day for day in first.keys() | second.keys() if day.year == year)
    for day in days:
        old, new = first.get(day, "missing"), second.get(day, "missing")
        if old != new:
            yield str(day), old, new


def annual(states, year):
    counts = Counter(state for day, state in states.items() if day.year == year)
    active, spotless = counts["active"], counts["spotless"]
    return {"active": active, "spotless": spotless, "observed": active + spotless,
            "active_fraction": str(Fraction(active, active + spotless))}


def matched_group_totals(old, revision):
    output = {}
    for observer in ("ROST", "ALISCHER"):
        station = NAMES[observer]
        keys = sorted(key for key in old.keys() & revision.keys()
                      if key[1] == station and revision[key][2])
        output[observer] = {
            "days": len(keys),
            "v16_group_total": sum(old[key][0] for key in keys),
            "revised_group_total": sum(revision[key][0] for key in keys),
            "binary_activity_changes": [str(key[0]) for key in keys if old[key][1] != revision[key][1]],
        }
    return output


def sole_quiet(counts):
    station = NAMES["ALISCHER"]
    return Counter(day.year for day, records in counts.items() if records == {station: False})


def alischer_sensitivity(v16_daily, quantified_daily, quantified_states, revision):
    paired = Counter()
    for (day, station), (_, active, quantified) in revision.items():
        if station == 131 and quantified and not active:
            rost = revision.get((day, 127))
            if rost is not None and rost[2]:
                paired[rost[1]] += 1
    assert (paired[True], paired[False]) == (17, 11)
    v16_sole, revised_sole = sole_quiet(v16_daily), sole_quiet(quantified_daily)
    per_year = {}
    for year in (1719, 1720, 1721):
        totals = annual(quantified_states, year)
        active, observed, sole = totals["active"], totals["observed"], revised_sole[year]
        per_year[year] = {
            "v16_alischer_only_spotless_days": v16_sole[year],
            "revised_alischer_only_spotless_days": sole,
            "revised_rost_days_with_exact_group_count": sum(
                key[0].year == year and key[1] == 127 and value[2] for key, value in revision.items()
            ),
            "alischer_only_status_sensitivity": [
                str(Fraction(active, observed)), str(Fraction(active + sole, observed)),
            ],
        }
    return {"paired_exact_group_count_days_when_alischer_spotless": sum(paired.values()),
            "rost_active_on_those_days": paired[True], "by_year": per_year}


def replay(path):
    old, revision = observations(path)
    retained = {key: value for key, value in old.items() if key[1] not in REMOVE}
    quantified_revision = {key: value for key, value in revision.items() if value[2]}
    v16_daily = daily(old)
    quantified_daily = daily(retained | quantified_revision)
    states_v16 = day_states(v16_daily)
    states_quantified = day_states(quantified_daily)
    states_inclusive = day_states(daily(retained | revision))

    series = {}
    for year, published in zip(YEARS, PUBLISHED):
        old_result = annual(states_v16, year)
        quantified_result = annual(states_quantified, year)
        inclusive_result = annual(states_inclusive, year)
        assert (old_result["active"], old_result["spotless"]) == published[:2]
        series[year] = {
            "v16": old_result, "revised_quantified_only": quantified_result,
            "revised_including_presence_reports": inclusive_result,
            "paper_revised": {"active": published[2], "spotless": published[3]},
        }

    assert series[1719]["revised_quantified_only"]["active"] == 225
    assert series[1719]["revised_including_presence_reports"]["active"] == 230
    assert series[1725]["revised_including_presence_reports"]["spotless"] == 33
    disputed = date(1725, 6, 5)
    assert v16_daily[disputed] == {143: False, 145: True}
    assert quantified_daily[disputed] == {143: False}
    return {
        "input_records": {"v16": len(old), "c24": len(revision)},
        "annual": series,
        "matched_observer_and_date_group_totals": matched_group_totals(old, revision),
        "alischer_sensitivity": alischer_sensitivity(v16_daily, quantified_daily, states_quantified, revision),
        "1719_dates_changed_by_including_presence_reports": list(
            state_changes(states_quantified, states_inclusive, 1719)
        ),
        "1725_june_5_v16_observers": v16_daily[disputed],
        "1725_june_5_reconstructed_observers": quantified_daily[disputed],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project-from", type=Path, metavar="DIRECTORY")
    parser.add_argument("--projection", type=Path, default=ROOT / "observations.csv")
    args = parser.parse_args()
    if args.project_from:
        project(args.project_from, args.projection)
    print(json.dumps(replay(args.projection), indent=2))


if __name__ == "__main__":
    main()
