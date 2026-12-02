"""Recover paired embryo landmark times and evaluate date-held-out order predictions."""
import argparse
from collections import Counter,defaultdict
import csv
from datetime import datetime
from hashlib import sha256
import io
import json
from pathlib import Path
import re
import zipfile

import numpy as np
from sklearn.linear_model import LogisticRegression
from sklearn.preprocessing import StandardScaler

from fetch import EVENTS,META,ROOT

EXPECTED="da27a0d3a86e7649afd00532c2fd25a7a81f23fa3d31981982279f5f236e1b83"
TEMPERATURES=(17.5,22.5,27.5)
OXYGEN=(10,14,17,21,25,29)


def text_rows(z,name):
    return list(csv.reader(io.StringIO(z.read(name).decode("utf-8-sig")),delimiter="\t"))


def roster(z):
    result={}
    excluded=Counter()
    for raw in text_rows(z,ROOT+META):
        day,pos,_,_,note,gas,temp,rate,_=raw
        if not pos:
            continue
        stamp=datetime.strptime(day.zfill(6),"%m%d%y").strftime("%m-%d-%y")
        eid=stamp+"_Pos"+pos
        if eid in result:
            raise ValueError(f"Duplicate roster identity {eid}")
        assert (note=="Ps")==gas.endswith("Ps") and note in ("Ps","FTH","")
        oxygen=int(gas.split("%")[0])
        t=float(temp)
        eligible=(note!="Ps" and t in TEMPERATURES and oxygen in OXYGEN)
        if not eligible:
            excluded["other_species" if note=="Ps" else "outside_temperature"]+=1
        result[eid]=dict(id=eid,date=stamp,oxygen=oxygen,temp=t,minutes=int(rate.removeprefix("X")),
                         hatch_failure=int(note=="FTH"),eligible=eligible)
    return result,dict(excluded)


def annotations(z,event):
    result={}
    raw_rows=0
    headerless_files=0
    dup=Counter()
    for name in sorted(z.namelist()):
        if not name.startswith(ROOT+event+"/"):continue
        rows=text_rows(z,name)
        if rows[0]==["conditions","event","date/position","finalTimepoint","dilation"]:
            rows=rows[1:]
        else:
            headerless_files+=1
        for condition,mark,eid,frame,rate in rows:
            raw_rows+=1
            split=re.fullmatch(r"(17\.5|22\.5|27\.5)(10|14|17|21|25|29)%O2",condition)
            if not split or event!=mark:raise ValueError((name,eid,condition,mark))
            temp,gas=split.groups()
            if f"_{gas}%O2_{temp}.txt" not in name:raise ValueError("Header and filename disagree")
            value=None if frame=="NaN" else int(frame)
            payload=(int(gas),float(temp),int(rate),value)
            if eid in result:
                dup["duplicate_identical" if result[eid]==payload else "duplicate_conflict"]+=1
                if result[eid]!=payload:result[eid]=None
            else:result[eid]=payload
    return result,{"source_rows":raw_rows,"unique_position_ids":len(result),"headerless_files":headerless_files,**dup}


def reconcile(members,marks):
    rows=[]
    issues=[]
    for event,entries in marks.items():
        for eid,entry in entries.items():
            if eid not in members or not members[eid]["eligible"]:
                issues.append((eid,event,"outside eligible roster"))
    for eid,r in sorted(members.items()):
        if not r["eligible"]:continue
        row={k:v for k,v in r.items() if k!="eligible"}
        row["date_iso"]=datetime.strptime(r["date"],"%m-%d-%y").date().isoformat()
        for event,field in zip(EVENTS,["head_frame","gut_frame"],strict=True):
            val=marks[event].get(eid)
            row[field]=None
            if val is None:continue
            gas,temp,dt,tick=val
            if (gas,temp,dt)!=(r["oxygen"],r["temp"],r["minutes"]):
                issues.append((eid,event,"condition or frame interval disagrees with roster"))
                continue
            row[field]=tick
        row["gap_frames"]=None
        row["gap_minutes"]=None
        if row["head_frame"] is not None and row["gut_frame"] is not None:
            row["gap_frames"]=row["gut_frame"]-row["head_frame"]
            row["gap_minutes"]=row["gap_frames"]*row["minutes"]
        rows.append(row)
    return rows,issues


def order(r,error=1):
    d=r["gap_frames"]
    if d is None:return "missing"
    if d>2*error:return "head_first"
    if d< -2*error:return "gut_first"
    return "unresolved"


def tabulate(group,error=1):
    c=Counter(order(r,error) for r in group)
    n=len(group)
    gaps=[r["gap_minutes"] for r in group if r["gap_minutes"] is not None]
    return {"roster":n,"paired":len(gaps),"head_first":c["head_first"],"gut_first":c["gut_first"],
            "unresolved":c["unresolved"],"missing":c["missing"],
            "minimum_order_contradictions":min(c["head_first"],c["gut_first"]),
            "median_paired_gap_minutes":float(np.median(gaps)) if gaps else None,
            "head_first_fraction_lower":c["head_first"]/n if n else None,
            "head_first_fraction_upper":1-c["gut_first"]/n if n else None}


def evaluate(rows):
    robust=[r for r in rows if order(r) in ("head_first","gut_first")]
    dates=np.array([r["date_iso"] for r in robust])
    y=np.array([int(order(r)=="head_first") for r in robust])
    gas=np.array([r["oxygen"] for r in robust],dtype=float)
    temp=np.array([r["temp"] for r in robust],dtype=float)
    arms=["constant","oxygen","oxygen_temperature_interaction"]
    predictions=[]
    for date in sorted(set(dates)):
        train=dates!=date;test=~train
        if not train.any():raise ValueError("No other filming dates")
        train_cells=set(zip(gas[train],temp[train],strict=True))
        for arm in arms:
            if arm=="constant" or len(set(y[train]))<2:
                guesses=np.full(test.sum(),int(y[train].mean()>=.5))
            else:
                x=gas[:,None]
                if arm=="oxygen_temperature_interaction":
                    # Center the physical product around the archived experimental midpoints.
                    x=np.column_stack((gas,temp,(gas-21)*(temp-22.5)))
                scaler=StandardScaler().fit(x[train])
                mod=LogisticRegression(C=1,solver="lbfgs",max_iter=2000)
                mod.fit(scaler.transform(x[train]),y[train])
                if mod.n_iter_.max()>=2000:raise ArithmeticError("Fit failed to converge")
                guesses=mod.predict(scaler.transform(x[test]))
            for i,pred in zip(np.flatnonzero(test),guesses,strict=True):
                predictions.append(dict(embryo=robust[i]["id"],date=date,arm=arm,true_head_first=int(y[i]),
                                        predicted_head_first=int(pred),new_condition=(gas[i],temp[i]) not in train_cells))
    summary={}
    for arm in arms:
        g=[d for d in predictions if d["arm"]==arm]
        matrix=[[sum(d["true_head_first"]==t and d["predicted_head_first"]==p for d in g) for p in [0,1]] for t in [0,1]]
        recalls=[row[k]/sum(row) for k,row in enumerate(matrix)]
        summary[arm]={"confusion_true_gut_head_by_predicted_gut_head":matrix,"balanced_accuracy":sum(recalls)/2,"class_recalls_gut_head":recalls}
    coverage=[d for d in predictions if d["arm"]=="constant"]
    return predictions,summary,{"held_dates":len(set(dates)),"robust_embryos":len(robust),
                                "held_dates_with_unseen_cells":len({d["date"] for d in coverage if d["new_condition"]}),
                                "robust_embryos_in_unseen_cells":sum(int(d["new_condition"]) for d in coverage)}


def csv_out(path,rows):
    if not rows:raise ValueError(path)
    with path.open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]),lineterminator="\n");w.writeheader();w.writerows(rows)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("source",type=Path);p.add_argument("output",type=Path);args=p.parse_args()
    assert sha256(args.source.read_bytes()).hexdigest()==EXPECTED
    with zipfile.ZipFile(args.source) as z:
        members,roster_excluded=roster(z);marks={};annot={}
        for event in EVENTS:marks[event],annot[event]=annotations(z,event)
    rows,issues=reconcile(members,marks)
    cells=[dict(oxygen_percent=gas,temperature_c=temp,**tabulate([r for r in rows if r["oxygen"]==gas and r["temp"]==temp]))
           for temp in TEMPERATURES for gas in OXYGEN]
    dates=[]
    for date in sorted({r["date_iso"] for r in rows}):
        sel=[r for r in rows if r["date_iso"]==date]
        cells_on_day=sorted({f"{r['oxygen']}%/{r['temp']}" for r in sel})
        dates.append(dict(date=date,conditions="|".join(cells_on_day),**tabulate(sel)))
    pred,cv,test=evaluate(rows)
    result={"source_roster":len(members),"roster_exclusions":roster_excluded,"annotations":annot,"matching_issues":issues,
            "primary":tabulate(rows),"sensitivity":{str(e):tabulate(rows,e) for e in [0,1,2,3]},
            "minimum_contradictions_given_condition":sum(d["minimum_order_contradictions"] for d in cells),
            "minimum_contradictions_given_date":sum(d["minimum_order_contradictions"] for d in dates),
            "filming_dates":len(dates),"dates_with_both_robust_orders":sum(min(d["head_first"],d["gut_first"])>0 for d in dates),
            "dates_with_multiple_conditions":sum("|" in d["conditions"] for d in dates),
            "hatch_failure_roster":sum(r["hatch_failure"] for r in rows),"hatch_failure_pairs":sum(r["hatch_failure"] and r["gap_frames"] is not None for r in rows),
            "held_date_scores":cv,"held_date_coverage":test}
    args.output.mkdir(exist_ok=True,parents=True)
    csv_out(args.output/"embryos.csv",rows);csv_out(args.output/"conditions.csv",cells);csv_out(args.output/"dates.csv",dates);csv_out(args.output/"predictions.csv",pred)
    (args.output/"results.json").write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps({k:result[k] for k in ["source_roster","roster_exclusions","primary","dates_with_both_robust_orders","held_date_scores","held_date_coverage"]}))


if __name__=="__main__":
    main()
