"""Check the stored maps, legal moves, shortest distances and both outcomes without weights."""
import json,re
from collections import deque
from pathlib import Path
d=json.loads((Path(__file__).parent/"results.json").read_text())
tot={"familiar":0,"invented":0,"both":0}
for row in d["pairs"]:
    adj=row["adj"]; start=row["start"]; goal=row["goal"]
    dist={start:0}; q=deque([start])
    while q:
        v=q.popleft()
        for u in adj[v].values():
            if u not in dist:dist[u]=dist[v]+1;q.append(u)
    assert len(dist)==9 and dist[goal]==row["optimal"]
    for arm in ("familiar","invented"):
        v=start;r=row[arm]
        for s in r["trace"]:
            assert s["at"]==v
            m=re.match(r"^[\s*`]*(?:go\s+)?(north|east|south|west)\b",s["raw"],re.I)
            action=m.group(1).lower() if m else None
            assert s["action"]==action and s["valid"]==(action in adj[v])
            v=adj[v].get(action,v);assert v==s["to"]
        assert r["steps"]==len(r["trace"]) and r["won"]==(v==goal)
        assert r["excessIfWon"]==(r["steps"]-dist[goal] if r["won"] else None)
        tot[arm]+=r["won"]
    tot["both"]+=row["familiar"]["won"] and row["invented"]["won"]
assert len(d["pairs"])==8 and d["totals"]==tot
print("All 16 trajectories, goals and shortest paths reproduced")
