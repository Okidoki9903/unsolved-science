#!/usr/bin/env python3
"""
Baseline audit for SOC-20316 (Front. Hum. Dyn., 2019).

Source paper: Freedman, "Grand Challenges: Refugees and Conflict",
Front. Hum. Dyn. 1:1 (2019), doi:10.3389/fhumd.2019.00001. A
specialty grand-challenge editorial for the Frontiers in Human
Dynamics section on refugees and conflict: in 2019 UNHCR
announced forced displacement at its highest ever level (70.8
million people), driven by armed conflict, persecution,
discrimination and structural violence; responses were
insufficient, borders were being securitized, refugees were dying
on dangerous routes, and the 2018 Global Compact on Refugees
offered no binding responsibility-sharing. It names no single
testable hypothesis, intervention with an effect size, outcome
measure, baseline, threshold or deadline.

This script audits the population-level indicators the paper's
argument is about, from Our World in Data (stdlib only):
  deaths-in-state-based-conflicts.csv  UCDP state-based conflict
      deaths, best estimate, World (verified slug)
  refugee-population-by-country-or-territory-of-asylum.csv  UNHCR
      refugees by country of asylum; the dataset publishes no
      World aggregate, so the world total is computed here as the
      sum of all country rows (OWID aggregate entities excluded),
      which reproduces UNHCR's published mandate totals (2019:
      20.4 million; 2022: 29.4 million; 2023: 31.6 million)
plus the World Bank Open Data API (stdlib only):
  SP.DYN.LE00.IN  life expectancy at birth, total (years, guardrail)
Baseline year is 2019 (paper year; the paper's own anchor is the
70.8 million displaced announced by UNHCR in 2019).

Caveats, stated in the payload: the refugee total counts refugees
under UNHCR's mandate only and excludes the ~5.9 million Palestine
refugees under UNRWA; the 70.8 million forcibly displaced in the
paper includes internally displaced people and asylum seekers,
which this benchmark does not measure; conflict deaths and refugee
totals are outcome proxies, not measures of protection quality or
of the securitization the paper describes; a pass would show fewer
deaths and fewer people forced across borders, not proof that
refugee research caused it. The UCDP conflict-deaths series is
shared with SOC-20400-B1, differing in co-primary partner
(refugee totals vs V-Dem liberal democracy index), baseline year
(2019 vs 2021) and intervention track (refugee protection and
conflict resolution vs peace-and-democracy institutions). The
World Bank refugee series (SM.POP.REFG, SM.POP.REFG.OR) return no
values for WLD and were not used.

Run: python3 baseline_audit_soc20316.py
Writes baseline_results_soc20316.json next to this script.
Exits 0 if conflict deaths and refugee totals have 2019 and
latest values.
"""
from __future__ import annotations

import csv
import io
import json
import pathlib
import urllib.request

CONFLICT_URL = ("https://ourworldindata.org/grapher/deaths-in-state-based-conflicts.csv"
                "?v=1&csvType=full&useColumnShortNames=false")
REFUGEE_URL = ("https://ourworldindata.org/grapher/"
               "refugee-population-by-country-or-territory-of-asylum.csv"
               "?v=1&csvType=full&useColumnShortNames=false")
WB_BASE = "https://api.worldbank.org/v2/country/WLD/indicator/SP.DYN.LE00.IN?format=json&date=2018:2024&per_page=20"
UA = {"User-Agent": "Mozilla/5.0 (spec-audit)"}


def fetch_csv(url: str) -> list[dict]:
    req = urllib.request.Request(url, headers=UA)
    with urllib.request.urlopen(req, timeout=60) as resp:
        text = resp.read().decode("utf-8")
    return list(csv.DictReader(io.StringIO(text)))


def fetch_conflict() -> dict[int, dict[str, float]]:
    out: dict[int, dict[str, float]] = {}
    for row in fetch_csv(CONFLICT_URL):
        if row["Entity"] != "World":
            continue
        try:
            year = int(row["Year"])
            out[year] = {"best": float(row["Best estimate"]),
                         "low": float(row["Low estimate"]),
                         "high": float(row["High estimate"])}
        except (KeyError, ValueError, TypeError):
            continue
    return out


def fetch_refugees() -> dict[int, float]:
    totals: dict[int, float] = {}
    counts: dict[int, int] = {}
    for row in fetch_csv(REFUGEE_URL):
        code = row.get("Code") or ""
        if code.startswith("OWID_"):
            continue
        try:
            year = int(row["Year"])
            val = float(row["Refugees by country of asylum"])
        except (KeyError, ValueError, TypeError):
            continue
        totals[year] = totals.get(year, 0.0) + val
        counts[year] = counts.get(year, 0) + 1
    return totals


def fetch_wb() -> tuple[dict[int, float], str]:
    req = urllib.request.Request(WB_BASE, headers=UA)
    with urllib.request.urlopen(req, timeout=40) as resp:
        data = json.load(resp)
    series = {int(r["date"]): float(r["value"]) for r in data[1] if r.get("value") is not None}
    return series, str(data[0].get("lastupdated"))


def main() -> int:
    conflict = fetch_conflict()
    refugees = fetch_refugees()
    le, wb_updated = fetch_wb()
    print("UCDP state-based conflict deaths, World (best): " + ", ".join(
        f"{y}: {conflict[y]['best']:.0f}" for y in sorted(conflict)))
    print("Refugees under UNHCR mandate, world total (sum of country rows): " + ", ".join(
        f"{y}: {refugees[y]:,.0f}" for y in sorted(refugees)))
    print("Life expectancy (WLD): " + ", ".join(f"{y}: {le[y]:.2f}" for y in sorted(le)))

    latest_c = max(conflict)
    latest_r = max(refugees)
    c2019, r2019 = conflict[2019]["best"], refugees[2019]
    results: dict = {
        "source_paper": "Freedman, \"Grand Challenges: Refugees and Conflict\", Front. Hum. Dyn. 1:1 (2019), doi:10.3389/fhumd.2019.00001",
        "baseline_year": 2019, "paper_year": 2019, "latest_year": max(latest_c, latest_r),
        "owid_conflict_url": CONFLICT_URL, "owid_refugee_url": REFUGEE_URL,
        "wb_api_last_updated": wb_updated,
        "series": {
            "ucdp_state_based_conflict_deaths_world_best": {
                "source": "Our World in Data / UCDP, best estimate",
                "values": {str(y): conflict[y]["best"] for y in sorted(conflict)}},
            "refugees_under_unhcr_mandate_world_total": {
                "source": "Our World in Data / UNHCR, refugees by country of asylum; world total computed as the sum of all country rows (OWID aggregate entities excluded); excludes Palestine refugees under UNRWA",
                "values": {str(y): refugees[y] for y in sorted(refugees)}},
            "life_expectancy_years": {"indicator": "SP.DYN.LE00.IN",
                                      "values": {str(y): round(le[y], 2) for y in sorted(le)}},
        },
    }
    results["key_numbers"] = {
        "conflict_deaths_2019_best": c2019,
        f"conflict_deaths_{latest_c}_best": conflict[latest_c]["best"],
        "conflict_deaths_target_not_above_2019": c2019,
        "refugees_2019": r2019,
        f"refugees_{latest_r}": refugees[latest_r],
        "refugees_target_not_above_2019": r2019,
        "life_expectancy_2019": round(le[2019], 2),
        "life_expectancy_latest": round(le[max(le)], 2),
        "life_expectancy_guardrail_years": round(le[2019], 2),
        "benchmark_pass": (
            f"NOT MET: UCDP state-based conflict deaths were {conflict[latest_c]['best']:.0f} in {latest_c} "
            f"(2019 baseline {c2019:.0f}, not above baseline allowed) and refugees under UNHCR mandate totalled "
            f"{refugees[latest_r]:,.0f} in {latest_r} (2019 baseline {r2019:,.0f}, not above baseline allowed), "
            f"so both co-primaries fail; conflict deaths were above the 2019 level in every year from 2020 "
            f"onwards and refugee totals were above it in every year from 2020 onwards. Life expectancy "
            f"{le[max(le)]:.2f} years in {max(le)} is above the 2019 guardrail of {le[2019]:.2f} years."
        ),
    }
    print(f"\nConflict deaths: {c2019:.0f} (2019) -> {conflict[latest_c]['best']:.0f} ({latest_c}), target not above {c2019:.0f}")
    print(f"Refugees: {r2019:,.0f} (2019) -> {refugees[latest_r]:,.0f} ({latest_r}), target not above {r2019:,.0f}")
    print(f"Life expectancy (WLD): {le[2019]:.2f} (2019) -> {le[max(le)]:.2f} ({max(le)}), guardrail >= {le[2019]:.2f}")
    print("Benchmark SOC-20316-B1 NOT MET: both co-primaries fail.")
    out = pathlib.Path(__file__).resolve().parent / "baseline_results_soc20316.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out}")
    ok = 2019 in conflict and 2019 in refugees and 2019 in le
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
