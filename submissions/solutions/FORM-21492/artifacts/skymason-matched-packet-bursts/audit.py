"""Audit every loss mask, score contrast and published ranking from archived scores."""
import json
from pathlib import Path
import statistics
d=json.loads((Path(__file__).parent/"results.json").read_text());assert len(d["cases"])==32
delta=lambda c,p:c["conditions"][p]["scores"]["repeat"]["plcmos"]-c["conditions"][p]["scores"]["zero"]["plcmos"]
for pattern in ("isolated","burst"):
    for row in d["cases"]:
        indices=sorted(row["conditions"][pattern]["lostIndices"]);assert len(set(indices))==32 and indices[0]>0 and indices[-1]<320
        groups=[]
        for i in indices:
            if not groups or i!=groups[-1][-1]+1:groups.append([])
            groups[-1].append(i)
        assert set(map(len,groups))=={1 if pattern=="isolated" else 4}
    diffs=[delta(r,pattern) for r in d["cases"]];s=d["stats"][pattern]
    assert abs(statistics.mean(diffs)-s["meanRepeatMinusZero"])<5.1e-7
    assert abs(statistics.median(diffs)-s["medianRepeatMinusZero"])<5.1e-7
    assert sum(x>0 for x in diffs)==s["repeatWins"]
assert sum(delta(r,"isolated")*delta(r,"burst")<0 for r in d["cases"])==d["strictRankingFlips"]
print("32 matched speech clips and both scoring conditions verified")
