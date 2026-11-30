#!/usr/bin/env python3
"""Fetch World Bank female population by 5-year age group (UN WPP based), 1990-2024, all countries.
Writes wb_female_pop.json: {"ISO3": {"name": ..., "years": {"2019": {"0": n, "5": n, ..., "80": n}}}}"""
import json, sys, time, urllib.request
CODES = ["0004","0509","1014","1519","2024","2529","3034","3539","4044","4549","5054","5559","6064","6569","7074","7579","80UP"]
out = {}
for c in CODES:
    url = f"https://api.worldbank.org/v2/country/all/indicator/SP.POP.{c}.FE?format=json&date=1990:2024&per_page=20000"
    for attempt in range(4):
        try:
            data = json.load(urllib.request.urlopen(url, timeout=120))
            break
        except Exception as e:
            print("retry", c, e); time.sleep(5)
    start = 80 if c == "80UP" else int(c[:2])
    for rec in data[1]:
        iso = rec["countryiso3code"]
        if not iso or rec["value"] is None:
            continue
        d = out.setdefault(iso, {"name": rec["country"]["value"], "years": {}})
        d["years"].setdefault(rec["date"], {})[str(start)] = int(rec["value"])
    print(c, len(data[1]))
json.dump(out, open(sys.argv[1], "w", encoding="utf-8"), sort_keys=True)
