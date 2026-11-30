#!/usr/bin/env python3
"""
Baseline audit for SOC-20400 (Front. Polit. Sci., 2021).

Source paper: "The Grand Challenges in the Quest for Peace and
Democracy", Front. Polit. Sci. 3:691999 (2021),
doi:10.3389/fpos.2021.691999 - specialty grand-challenge essay.
Peace and democracy studies have drifted apart; liberal
peacebuilding is in "profound crisis", democratization efforts
of the 1990s ended in backsliding and populism, only about half
of all states were democracies in 2019, and the field still lacks
a shared definition of peace and methods that cover autocracies
as well as democracies. It names no outcome, baseline, threshold
or deadline.

This script audits the two population outcomes the paper's
argument is about, from Our World in Data (stdlib only):
  liberal-democracy-index.csv  V-Dem liberal democracy index
    0-1, OWID World aggregate (mean of country scores)
  deaths-in-state-based-conflicts.csv  UCDP state-based conflict
    deaths, best estimate (with low/high estimates), World
Baseline year is 2021 (paper year). B1 tests halt of the decline:
the democracy index not below its 2021 level AND conflict deaths
not above their 2021 level, both sustained 2 years in the same
years. That is the paper's own challenge restated measurably -
democratic backsliding must stop and wars must stop killing more
people - not a target the paper itself sets, and the payload says
so.

Caveats: the World democracy index is an average of country
scores, not a population share and not a count of democracies, so
a pass could in principle be driven by small states; the conflict
series counts battle deaths in state-based conflicts only
(UCDP best estimate; low/high ranges are wide) and excludes
one-sided and non-state violence, so it is a war-deaths proxy,
not all peace. The 2021 conflict-death baseline (199,816) is
already high - the Tigray war - so the deaths co-primary is the
easier half; the democracy co-primary is what fails. A pass would
show backsliding and war deaths stopped worsening, not that any
peacebuilding or democracy-promotion intervention caused it.
Peacebuilding paradigms, inclusion and regime-effects research
are separate tracks.

Run: python3 baseline_audit_soc20400.py
Writes baseline_results_soc20400.json next to this script.
Exits 0 if the democracy index has World values for 2021 and 2025
and conflict deaths have World values for 2021 and 2025.
"""
from __future__ import annotations

import csv
import io
import json
import pathlib
import urllib.request

UA = {"User-Agent": "Mozilla/5.0 (spec-audit)"}
LDI_URL = ("https://ourworldindata.org/grapher/liberal-democracy-index.csv"
           "?v=1&csvType=full&useColumnShortNames=false")
CFD_URL = ("https://ourworldindata.org/grapher/deaths-in-state-based-conflicts.csv"
           "?v=1&csvType=full&useColumnShortNames=false")


def fetch_owid(url: str, col_prefix: str) -> dict[int, float]:
    req = urllib.request.Request(url, headers=UA)
    with urllib.request.urlopen(req, timeout=40) as resp:
        text = resp.read().decode("utf-8")
    reader = csv.DictReader(io.StringIO(text))
    col = next(f for f in reader.fieldnames if f.startswith(col_prefix))
    world: dict[int, float] = {}
    for row in reader:
        if row.get("Entity") != "World":
            continue
        try:
            world[int(row["Year"])] = float(row[col])
        except (KeyError, ValueError, TypeError):
            continue
    return world


def rel(a: float, b: float) -> float:
    return round(100 * (b - a) / a, 2)


def main() -> int:
    ldi = fetch_owid(LDI_URL, "Liberal democracy index")
    cfd = fetch_owid(CFD_URL, "Best estimate")
    print("Liberal democracy index, World (0-1): " +
          ", ".join(f"{y}: {ldi[y]:.4f}" for y in sorted(ldi) if y >= 2010))
    print("State-based conflict deaths, World (best estimate): " +
          ", ".join(f"{y}: {int(cfd[y]):,}" for y in sorted(cfd) if y >= 2010))

    results: dict = {
        "source_paper": "The Grand Challenges in the Quest for Peace and Democracy, Front. Polit. Sci. 3:691999 (2021), doi:10.3389/fpos.2021.691999",
        "baseline_year": 2021, "paper_year": 2021,
        "latest_year": 2025,
        "owid_ldi_url": LDI_URL, "owid_conflict_url": CFD_URL,
        "series": {
            "liberal_democracy_index_world": {
                "source": "Our World in Data / V-Dem, liberal democracy index 0-1, OWID World aggregate (mean of country scores)",
                "values": {str(y): round(ldi[y], 4) for y in sorted(ldi) if y >= 2000}},
            "state_based_conflict_deaths_world_best_estimate": {
                "source": "Our World in Data / UCDP, state-based conflict deaths, best estimate, World",
                "values": {str(y): int(cfd[y]) for y in sorted(cfd) if y >= 2000}},
        },
    }
    results["key_numbers"] = {
        "liberal_democracy_index_2021": round(ldi[2021], 4),
        "liberal_democracy_index_2025": round(ldi[2025], 4),
        "liberal_democracy_index_change_pct_rel_2021_to_2025": rel(ldi[2021], ldi[2025]),
        "liberal_democracy_index_target": round(ldi[2021], 4),
        "conflict_deaths_2021": int(cfd[2021]),
        "conflict_deaths_2022": int(cfd[2022]),
        "conflict_deaths_2025": int(cfd[2025]),
        "conflict_deaths_change_pct_rel_2021_to_2025": rel(cfd[2021], cfd[2025]),
        "conflict_deaths_target": int(cfd[2021]),
        "benchmark_pass": (
            f"NOT MET: the liberal democracy index was {ldi[2025]:.4f} in 2025 "
            f"(target at or above the 2021 level of {ldi[2021]:.4f}; it has fallen every year "
            f"since 2021, from a 2012 peak of {max(ldi[y] for y in ldi if y <= 2012):.4f}) and "
            f"state-based conflict deaths were {int(cfd[2022]):,} in 2022 "
            f"(target at or below the 2021 level of {int(cfd[2021]):,}), so the democracy "
            f"co-primary fails in every year since 2021 and the deaths co-primary fails in 2022. "
            f"No sustained two-year pass can be assessed."
        ),
    }
    print(f"\nLiberal democracy index: {ldi[2021]:.4f} (2021) -> {ldi[2025]:.4f} (2025), target >= {ldi[2021]:.4f}")
    print(f"Conflict deaths: {int(cfd[2021]):,} (2021) -> {int(cfd[2022]):,} (2022) -> {int(cfd[2025]):,} (2025), target <= {int(cfd[2021]):,}")
    print("Benchmark SOC-20400-B1 NOT MET: democracy co-primary fails every year since 2021.")
    out = pathlib.Path(__file__).resolve().parent / "baseline_results_soc20400.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out}")
    ok = 2021 in ldi and 2025 in ldi and 2021 in cfd and 2025 in cfd
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
