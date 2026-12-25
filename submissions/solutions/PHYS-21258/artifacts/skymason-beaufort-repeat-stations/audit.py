"""Recreate neighborhood matching and both slopes from the public cast-level derivatives."""
import json
from pathlib import Path
from replay import YEARS,neighborhood
d=json.loads((Path(__file__).parent/"results.json").read_text())
profiles={v["year"]:v["casts"] for v in d["sources"]}
assert sum(len(v) for v in profiles.values())==124
for s in d["sources"]:
    assert s["filesRead"]==s["retainedCasts"]+sum(s["excluded"].values())
for v in d["neighborhood"]:
    result=neighborhood(v["years"],profiles,v["radiusKm"])
    assert json.loads(json.dumps(result))==v
p=next(v for v in d["neighborhood"] if v["years"]==YEARS and v["radiusKm"]==50)
years=[v["year"] for v in p["annual"]];mean=sum(years)/len(years)
den=sum((y-mean)**2 for y in years)
for key,out in (("allM","allMPerYear"),("repeatM","repeatMPerYear")):
    slope=sum((y-mean)*q[key] for y,q in zip(years,p["annual"]))/den
    assert abs(slope-p[out])<5.1e-8
print("All matched-station designs and the five-survey slopes reproduced")
