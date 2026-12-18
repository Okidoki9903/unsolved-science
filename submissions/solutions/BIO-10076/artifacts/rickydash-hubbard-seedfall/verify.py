"""Independent numerical check from field-graph tooltips and daily weather."""
import argparse
import csv
import datetime as dt
import hashlib
import io
import json
import math
import re
import statistics
import zipfile
from pathlib import Path

HERE = Path(__file__).resolve().parent


def graph_tooltips(text):
    payloads = re.findall(r'<script\b[^>]*type="application/json"[^>]*>(.*?)</script>', text, re.S)
    selected = {}
    for payload in payloads:
        model = json.loads(payload)
        for trace in model.get("x", {}).get("data", []):
            if trace.get("type") != "bar":
                continue
            for label in trace.get("text", []):
                value=re.fullmatch(r"YEAR: *(\d{4})<br />((?:ACSA|FAGR))annm2mean: *([0-9.eE+-]+)",label)
                if value:
                    yr,sp,n=value.groups()
                    key=(int(yr),sp)
                    if key in selected:
                        raise ValueError("Duplicate tooltip")
                    selected[key]=float(n)
    return selected


def weather(contents):
    from collections import defaultdict
    lines = contents.decode().splitlines()
    i = next(i for i,line in enumerate(lines) if line.startswith("year,yday"))
    temps = defaultdict(list)
    for row in csv.DictReader(lines[i:]):
        d=dt.datetime.strptime(row["year"]+"-"+row["yday"], "%Y-%j")
        if 6<=d.month<=8:
            temps[d.year,d.month].append((float(row["tmax (deg c)"])+float(row["tmin (deg c)"]))/2)
    return {y:sum(statistics.mean(temps[y,m]) for m in (6,7,8)) for y in range(1995,2024)}


def ls_predict(x, y, new):
    if not x[0]:
        return statistics.mean(y)
    xmean = [statistics.mean(c) for c in zip(*x)]
    ymean = statistics.mean(y)
    a = [[v-m for v,m in zip(row,xmean)] for row in x]
    z = [v-ymean for v in y]
    dot=lambda s,t:math.fsum(i*j for i,j in zip(s,t))
    cols=list(zip(*a))
    u=cols[0]
    if len(cols)==1:
        slopes=[dot(u,z)/dot(u,u)]
    else:
        v=cols[1]
        uu,uv,vv=dot(u,u),dot(u,v),dot(v,v)
        uz,vz=dot(u,z),dot(v,z)
        det=uu*vv-uv**2
        slopes=[(vv*uz-uv*vz)/det,(uu*vz-uv*uz)/det]
    return ymean+sum(b*(q-m) for b,q,m in zip(slopes,new,xmean))


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--raw-dir",type=Path,help="verify against full original plot HTML and daily CSVs")
    args=p.parse_args()
    if args.raw_dir:
        src=json.loads((HERE/"sources.json").read_text())
        blobs={r["id"]:(args.raw_dir/r["local_name"]).read_bytes() for r in src}
        assert all(hashlib.sha256(blobs[r["id"]]).hexdigest()==r["sha256"] for r in src)
        observed=graph_tooltips(blobs["graph"].decode())
        climates=[weather(blobs[s]) for s in ("STA_1","STA_6")]
    else:
        with zipfile.ZipFile(HERE/"field-and-weather.zip") as archive:
            observed={(int(r["year"]),r["species"]):float(r["tooltip_seeds_m2"]) for r in
                      csv.DictReader(io.StringIO(archive.read("field_tooltips.csv").decode()))}
            climates=[weather(archive.read(s+".csv")) for s in ("STA_1","STA_6")]
    assert len(observed)==64
    full=list(csv.DictReader((HERE/"annual.csv").open()))
    for r in full:
        y=int(r["year"])
        for sp in ("ACSA","FAGR"):
            assert abs(float(r[sp+"_seeds_m2"])-observed[y,sp])<0.00006
        if 1995<=y<=2023:
            for idx,s in enumerate(("STA_1","STA_6")):
                assert abs(float(r[s+"_JJA_sum_degC"])-climates[idx][y])<1e-10
    sums={y:(climates[0][y]+climates[1][y])/2 for y in climates[0]}
    predicted=list(csv.DictReader((HERE/"predictions.csv").open()))
    assert len(predicted)==16
    checked={}
    for r in predicted:
        sp=r["species"]
        year=int(r["year"])
        def features(y,n):
            delta=sums[y-1]-sums[y-2]
            lag=math.log1p(observed[y-1,sp])
            return {"mean":[],"lag":[lag],"delta":[delta],"delta_lag":[delta,lag]}[n]
        z=[math.log1p(observed[t,sp]) for t in range(1998,2017)]
        for m in ("mean","delta","lag","delta_lag","median","persistence"):
            if m=="median":
                f=statistics.median(z)
            elif m=="persistence":
                f=math.log1p(observed[year-1,sp])
            else:
                f=ls_predict([features(t,m) for t in range(1998,2017)],z,features(year,m))
            assert abs(f-float(r[m]))<1e-5,(sp,year,m,f,r[m])
            checked.setdefault((sp,m),[]).append(abs(f-math.log1p(observed[year,sp])))
    metrics=json.loads((HERE/"metrics.json").read_text())
    for (sp,m),errors in checked.items():
        assert abs(statistics.mean(errors)-metrics[sp]["primary"]["models"][m]["mae"])<1e-5
    print("64 field values, 58 station summers, 96 predictions and 12 held-out errors verified.")


if __name__=="__main__":
    main()
