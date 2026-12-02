"""Independent reconstruction of phase sensitivity summaries from unrounded peaks."""
import json,statistics
from pathlib import Path
r=json.loads((Path(__file__).parent/"results.json").read_text());rows=r["events"]
assert len(rows)+sum(r["excluded"].values())==r["listedIDs"]
for name,a in [("all",rows),("under20min",[e for e in rows if e["durationMinutes"]<20]),("atLeast20min",[e for e in rows if e["durationMinutes"]>=20]),("completeWindowsOnly",[e for e in rows if e["completeWindow"]])]:
    assert len(a)==r[name]["n"]
    q=[100*(e["highestPhasePeak"]-e["lowestPhasePeak"])/e["highestPhasePeak"] for e in a]
    loss=[100*(1-e["highestPhasePeak"]/e["oneSecondPeak"]) for e in a]
    assert abs(statistics.median(q)-r[name]["medianPhaseRangePct"])<1.1e-7
    assert abs(statistics.median(loss)-r[name]["medianSuppressionPct"])<1.1e-7
print("Flare totals and all four median comparisons verified")
