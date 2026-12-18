"""Independent source joins, exact order-count bounds, and held-date prediction rescore."""
from collections import Counter,defaultdict
from csv import DictReader
from fractions import Fraction as F
import json
from pathlib import Path
import re
import sys
from zipfile import ZipFile


def audit(source,folder):
    raw=defaultdict(lambda:defaultdict(set))
    meta={}
    with ZipFile(source) as z:
        for name in z.namelist():
            text=z.read(name).decode().splitlines()
            if name.endswith("Positions.csv"):
                for line in text:
                    dt,position,_,_,note,oxygen,temp,step,_=line.split("\t")
                    if position and note!="Ps" and temp in {"17.5","22.5","27.5"}:
                        dt=dt.zfill(6)
                        eid=f"{dt[:2]}-{dt[2:4]}-{dt[4:]}_Pos{position}"
                        meta[eid]=(int(oxygen.split("%")[0]),float(temp),int(step[1:]))
            else:
                for line in text:
                    if not re.match(r"^\d",line):continue
                    condition,event,key,tick,step=line.split("\t")
                    if tick!="NaN":
                        raw[key][event].add((int(tick),int(step)))
    rows={r["id"]:r for r in DictReader((folder/"embryos.csv").open())}
    assert set(meta)==set(rows)
    cond=defaultdict(Counter)
    for key,(oxygen,temp,dt) in meta.items():
        found=raw.get(key,{})
        hs=found.get("clypeolabrum_ventral_lobe_even",set())
        gs=found.get("heart-shaped_midgut",set())
        head=next(iter(hs)) if len(hs)==1 else None
        gut=next(iter(gs)) if len(gs)==1 else None
        if head is None or gut is None:
            sign="missing"
            assert rows[key]["gap_frames"]==""
        else:
            assert head[1]==gut[1]==dt
            # Test nonoverlap of two closed one-frame uncertainty intervals.
            sign="head_first" if head[0]+1<gut[0]-1 else "gut_first" if gut[0]+1<head[0]-1 else "unresolved"
            assert int(rows[key]["gap_minutes"])==dt*(gut[0]-head[0])
        cond[oxygen,temp][sign]+=1
    total=Counter()
    for x in cond.values():total.update(x)
    result=json.loads((folder/"results.json").read_text())
    assert all(result["primary"][k]==v for k,v in total.items())
    exact=0
    for row in DictReader((folder/"conditions.csv").open()):
        c=cond[int(row["oxygen_percent"]),float(row["temperature_c"])]
        n=c.total();exact+=min(c["head_first"],c["gut_first"])
        lo=F(c["head_first"],n);hi=1-F(c["gut_first"],n)
        assert abs(float(lo)-float(row["head_first_fraction_lower"]))<1e-12
        assert abs(float(hi)-float(row["head_first_fraction_upper"]))<1e-12
    assert exact==result["minimum_contradictions_given_condition"]
    score=defaultdict(lambda:defaultdict(list))
    for row in DictReader((folder/"predictions.csv").open()):
        truth=int(row["true_head_first"]);pred=int(row["predicted_head_first"])
        score[row["arm"]][truth].append(pred==truth)
    for arm,s in score.items():
        acc=sum(F(sum(v),len(v)) for v in s.values())/2
        assert abs(float(acc)-result["held_date_scores"][arm]["balanced_accuracy"])<1e-12
    print(f"Verified {len(meta)} roster identities, {len(cond)} condition bounds, universal and condition-specific contradiction counts, and all held-date predictions.")


if __name__=="__main__":
    audit(Path(sys.argv[1]),Path(sys.argv[2]))
