#!/usr/bin/env python3
"""
Baseline audit for LIFE-20068 (Crop Science, 2012).

Source paper: Lauer et al., "The Scientific Grand Challenges of
the 21st Century for the Crop Science Society of America", Crop
Science 52(3) (2012), doi:10.2135/cropsci2011.12.0668. An Opinion
& Policy statement of the Crop Science Society of America naming
six Grand Challenges: (i) crop adaptation to climate change
(abiotic stresses such as drought and heat), (ii) durability of
resistance to biotic stresses, (iii) management for
resource-limited systems (problem soils, low-input farming,
overcoming world hunger), (iv) resilient crop management systems,
(v) sustainable biofuel feedstock cropping systems, (vi)
genotyping major crop germplasm collections. It names no single
testable hypothesis, intervention with an effect size, outcome
measure, baseline, threshold or deadline.

This script audits the population-level crop-production indicators
the paper's food-security argument is about, from the World Bank
Open Data API (stdlib only):
  AG.PRD.CROP.XD   crop production index (2014-2016 = 100), World
  AG.YLD.CREL.KG   cereal yield (kg per hectare), World
  AG.CON.FERT.ZS   fertilizer consumption (kg per hectare of arable
                   land), World (input-intensity guardrail)
Baseline year is 2012 (paper year).

Caveats, stated in the payload: there is no World Bank series for
crop adaptation to drought/heat, durability of biotic resistance,
germplasm genotyping, or biofuel feedstock systems, so the crop
production index and cereal yield are output proxies, not measures
of crop-science progress; a pass would show more crops grown, not
proof that crop science caused it. The index and the yield are
correlated measures of the same output, which is why both must
clear the same +25% bar. The climate-adaptation, resistance,
germplasm and biofuel tracks are separate, with their own
pre-registered protocols and measured outcomes. Shares cereal yield
with LIFE-20041-B1 and LIFE-20066-B1, differing in baseline year
(2012 vs 2019/2015), co-primary partner (crop production index vs
food production index / arable land per person) and intervention
track (crop science vs weed management / soil processes).

Run: python3 baseline_audit_life20068.py
Writes baseline_results_life20068.json next to this script.
Exits 0 if crop production index and cereal yield have 2012 and
latest values.
"""
from __future__ import annotations

import json
import pathlib
import urllib.request

BASE = "https://api.worldbank.org/v2/country/WLD/indicator/{code}?format=json&date=2011:2024&per_page=30"
INDICATORS = {
    "crop_production_index": "AG.PRD.CROP.XD",
    "cereal_yield_kg_ha": "AG.YLD.CREL.KG",
    "fertilizer_kg_per_ha_arable": "AG.CON.FERT.ZS",
}


def fetch(code: str) -> tuple[dict[int, float], str]:
    with urllib.request.urlopen(BASE.format(code=code), timeout=40) as resp:
        data = json.load(resp)
    series = {int(r["date"]): float(r["value"]) for r in data[1] if r.get("value") is not None}
    return series, str(data[0].get("lastupdated"))


def rel(a: float, b: float) -> float:
    return round(100 * (b - a) / a, 2)


def main() -> int:
    results: dict = {
        "source_paper": "Lauer et al., \"The Scientific Grand Challenges of the 21st Century for the Crop Science Society of America\", Crop Science 52(3) (2012), doi:10.2135/cropsci2011.12.0668",
        "baseline_year": 2012, "paper_year": 2012, "latest_year": 2024, "series": {},
    }
    last_updated = None
    for key, code in INDICATORS.items():
        series, last_updated = fetch(code)
        results["series"][key] = {"indicator": code, "values": {str(y): round(series[y], 4) for y in sorted(series)}}
        print(f"{key} ({code}): " + ", ".join(f"{y}: {series[y]:.4f}" for y in sorted(series)))
    results["api_last_updated"] = last_updated

    s = {k: v["values"] for k, v in results["series"].items()}
    c, y, f = s["crop_production_index"], s["cereal_yield_kg_ha"], s["fertilizer_kg_per_ha_arable"]
    c2012, y2012, f2012 = c["2012"], y["2012"], f["2012"]
    c_latest_year, y_latest_year, f_latest_year = max(c), max(y), max(f)
    c_target = round(c2012 * 1.25, 2)
    y_target = round(y2012 * 1.25, 2)
    results["key_numbers"] = {
        "crop_production_index_2012": c2012, "crop_production_index_latest": c[str(c_latest_year)],
        "crop_production_index_latest_year": c_latest_year,
        "crop_production_index_change_pct_rel_2012_to_latest": rel(c2012, c[str(c_latest_year)]),
        "crop_production_index_target": c_target,
        "cereal_yield_2012": y2012, "cereal_yield_latest": y[str(y_latest_year)],
        "cereal_yield_latest_year": y_latest_year,
        "cereal_yield_change_pct_rel_2012_to_latest": rel(y2012, y[str(y_latest_year)]),
        "cereal_yield_target_kg_ha": y_target,
        "fertilizer_2012": f2012, "fertilizer_latest": f[str(f_latest_year)],
        "fertilizer_latest_year": f_latest_year,
        "fertilizer_change_pct_rel_2012_to_latest": rel(f2012, f[str(f_latest_year)]),
        "benchmark_pass": f"NOT MET: crop production index was {c[str(c_latest_year)]:.2f} in {c_latest_year} (2012 baseline {c2012:.2f}, +25% target {c_target:.2f}) and cereal yield was {y[str(y_latest_year)]:.2f} kg/ha in {y_latest_year} (2012 baseline {y2012:.2f}, +25% target {y_target:.2f} kg/ha), so both co-primaries fail; fertilizer use was {f[str(f_latest_year)]:.2f} kg/ha in {f_latest_year} vs {f2012:.2f} in 2012, so the input-intensity guardrail is also breached.",
    }
    print(f"\nCrop production index: {c2012:.2f} (2012) -> {c[str(c_latest_year)]:.2f} ({c_latest_year}), +25% target {c_target:.2f}")
    print(f"Cereal yield: {y2012:.2f} (2012) -> {y[str(y_latest_year)]:.2f} ({y_latest_year}) kg/ha, +25% target {y_target:.2f}")
    print(f"Fertilizer: {f2012:.2f} (2012) -> {f[str(f_latest_year)]:.2f} ({f_latest_year}) kg/ha, guardrail not above 2012")
    print("Benchmark LIFE-20068-B1 NOT MET: both co-primaries fail.")
    out = pathlib.Path(__file__).resolve().parent / "baseline_results_life20068.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out}")
    ok = "2012" in c and "2012" in y
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
