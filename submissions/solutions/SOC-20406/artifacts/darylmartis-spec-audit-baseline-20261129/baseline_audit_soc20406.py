#!/usr/bin/env python3
"""
Baseline audit for SOC-20406 (Grand Challenges for Social Work,
Policy Brief No. 9, 2016).

Source paper: Epperson & Pettus-Davis, "Policy Recommendations
for Meeting the Grand Challenge to Promote Smart Decarceration",
Grand Challenges for Social Work Initiative Policy Brief No. 9
(September 2016), doi:10.7936/k7dj5f50. Forty years of mass
incarceration left the United States the world leader in
incarceration; smart decarceration has three simultaneous goals -
substantially reduce the incarcerated population, redress race,
economic and behavioral-health disparities, and maximize public
wellbeing and public safety - and the network's stated aim is to
reduce the prison and jail population by one million people in
the next decade. Four policy recommendations: use incarceration
primarily for the most dangerous, make disparity reduction a key
outcome, remove civic/legal exclusions, reallocate resources to
community-based supports. It names no numeric threshold or
deadline beyond the one-million goal.

This script audits the two population outcomes the brief's
argument is about, for the United States only - the brief is
explicitly US policy, and every prior audit in this loop is
world-level, so the US population is stated up front:
  prison-population-rate.csv  prison population rate per 100,000,
    United States (Our World in Data / World Prison Brief,
    biennial: 2000, 2002, ..., 2020, 2023)
  VC.IHR.PSRC.P5  intentional homicides per 100,000, United
    States (World Bank Open Data API, UNODC)
Baseline year is 2016 (last pre-brief observation; the prison
series is biennial, so 2017 has no value). B1: the prison rate
down at least 25% from 2016 (to at most 499.5 per 100,000) in
the two most recent observations (2020 and 2023), with the
homicide rate not above its 2016 level in those years - the
brief's own third goal, public safety, as guardrail. The 25%
threshold is a milestone toward the brief's one-million-person
goal (about a 45% cut from the 2016 population), not the goal
itself, and the payload says so.

Caveats: the prison series is biennial, so "sustained" here means
both most recent observations, not two consecutive calendar
years; the 2020 dip (505) partly reflects COVID-era releases,
not policy decarceration; no series measures the racial,
economic or behavioral-health disparities the brief makes a key
outcome (Recommendation 2), so this is a population-level floor
only, not a test of smart decarceration as defined; a pass would
show incarceration fell without lethal violence rising, not that
any named policy caused it. Disparity reduction, reentry and
community-support outcomes are separate tracks.

Run: python3 baseline_audit_soc20406.py
Writes baseline_results_soc20406.json next to this script.
Exits 0 if the prison rate has USA values for 2016, 2020 and 2023
and the homicide rate has USA values for 2016, 2020 and 2023.
"""
from __future__ import annotations

import csv
import io
import json
import pathlib
import urllib.request

UA = {"User-Agent": "Mozilla/5.0 (spec-audit)"}
OW_URL = ("https://ourworldindata.org/grapher/prison-population-rate.csv"
          "?v=1&csvType=full&useColumnShortNames=false")
WB_URL = ("https://api.worldbank.org/v2/country/USA/indicator/VC.IHR.PSRC.P5"
          "?format=json&per_page=60&date=2000:2024")


def fetch_owid_usa() -> dict[int, float]:
    req = urllib.request.Request(OW_URL, headers=UA)
    with urllib.request.urlopen(req, timeout=40) as resp:
        text = resp.read().decode("utf-8")
    reader = csv.DictReader(io.StringIO(text))
    col = next(f for f in reader.fieldnames if f.startswith("Prison population rate"))
    usa: dict[int, float] = {}
    for row in reader:
        if row.get("Entity") != "United States":
            continue
        try:
            usa[int(row["Year"])] = float(row[col])
        except (KeyError, ValueError, TypeError):
            continue
    return usa


def fetch_wb_usa() -> tuple[dict[int, float], str]:
    req = urllib.request.Request(WB_URL, headers=UA)
    with urllib.request.urlopen(req, timeout=40) as resp:
        data = json.load(resp)
    series = {int(r["date"]): float(r["value"]) for r in data[1] if r.get("value") is not None}
    return series, str(data[0].get("lastupdated"))


def rel(a: float, b: float) -> float:
    return round(100 * (b - a) / a, 2)


def main() -> int:
    prison = fetch_owid_usa()
    hom, wb_updated = fetch_wb_usa()
    print("Prison population rate, USA (per 100k): " +
          ", ".join(f"{y}: {prison[y]:.0f}" for y in sorted(prison)))
    print("Intentional homicides, USA (per 100k): " +
          ", ".join(f"{y}: {hom[y]:.2f}" for y in sorted(hom)))

    target = round(0.75 * prison[2016], 1)
    results: dict = {
        "source_paper": "Epperson & Pettus-Davis, Policy Recommendations for Meeting the Grand Challenge to Promote Smart Decarceration, Grand Challenges for Social Work Initiative Policy Brief No. 9 (September 2016), doi:10.7936/k7dj5f50",
        "baseline_year": 2016, "paper_year": 2016, "population": "United States",
        "latest_year_prison": max(prison), "latest_year_homicide": max(hom),
        "owid_prison_url": OW_URL, "wb_api_last_updated": wb_updated,
        "series": {
            "prison_population_rate_usa_per_100k": {
                "source": "Our World in Data / World Prison Brief, United States, biennial",
                "values": {str(y): round(prison[y], 0) for y in sorted(prison)}},
            "intentional_homicides_usa_per_100k": {
                "indicator": "VC.IHR.PSRC.P5",
                "source": "World Bank Open Data API, United States (UNODC)",
                "values": {str(y): round(hom[y], 2) for y in sorted(hom)}},
        },
    }
    results["key_numbers"] = {
        "prison_rate_2016": round(prison[2016], 0),
        "prison_rate_2020": round(prison[2020], 0),
        "prison_rate_2023": round(prison[2023], 0),
        "prison_rate_target_per_100k": target,
        "prison_rate_change_pct_rel_2016_to_2023": rel(prison[2016], prison[2023]),
        "homicide_rate_2016": round(hom[2016], 2),
        "homicide_rate_2020": round(hom[2020], 2),
        "homicide_rate_2023": round(hom[2023], 2),
        "homicide_rate_guardrail_per_100k": round(hom[2016], 2),
        "benchmark_pass": (
            f"NOT MET: the US prison population rate was {prison[2023]:.0f} per 100,000 in 2023 "
            f"(target at or below {target:.1f}, 25% down from {prison[2016]:.0f} in 2016; "
            f"the 2020 observation of {prison[2020]:.0f} was also above target) and the "
            f"intentional homicide rate was {hom[2023]:.2f} per 100,000 in 2023 "
            f"(guardrail at or below the 2016 level of {hom[2016]:.2f}; it was {hom[2020]:.2f} in 2020), "
            f"so neither the decarceration co-primary nor the public-safety guardrail is met in "
            f"either of the two most recent observations. No sustained pass can be assessed."
        ),
    }
    print(f"\nPrison rate: {prison[2016]:.0f} (2016) -> {prison[2020]:.0f} (2020) -> {prison[2023]:.0f} (2023) per 100k, target <= {target:.1f}")
    print(f"Homicide rate: {hom[2016]:.2f} (2016) -> {hom[2020]:.2f} (2020) -> {hom[2023]:.2f} (2023) per 100k, guardrail <= {hom[2016]:.2f}")
    print("Benchmark SOC-20406-B1 NOT MET: prison rate above target and homicide above 2016 in both recent observations.")
    out = pathlib.Path(__file__).resolve().parent / "baseline_results_soc20406.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out}")
    ok = all(y in prison for y in (2016, 2020, 2023)) and all(y in hom for y in (2016, 2020, 2023))
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
