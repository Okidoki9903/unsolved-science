"""Retrospective time transfer of a published temperature cue for field seedfall."""
import argparse
import csv
import json
import math
from pathlib import Path
from statistics import mean, median

import numpy as np

HERE = Path(__file__).resolve().parent
SPECIES = ("ACSA","FAGR")
TRAIN = tuple(range(1998,2017))
TEST = tuple(range(2017,2025))


def annual_data(path):
    with path.open() as f:
        rows = list(csv.DictReader(f))
    assert [int(r["year"]) for r in rows] == list(range(1993,2025))
    return {int(r["year"]): r for r in rows}


def rank(x):
    return np.array([1+sum(y<v for y in x)+(sum(y==v for y in x)-1)/2 for v in x])


def fit_models(annual, sp, station="both", raw=False):
    response = {y:float(r[sp+"_seeds_m2"]) for y,r in annual.items()}
    transform = (lambda x:x) if raw else math.log1p
    summer = {}
    cells = ("STA_1","STA_6") if station=="both" else (station,)
    for y in range(1995,2024):
        summer[y] = mean(float(annual[y][c+"_JJA_sum_degC"]) for c in cells)
    delta = {y:summer[y-1]-summer[y-2] for y in TRAIN+TEST}
    lag = {y:transform(response[y-1]) for y in TRAIN+TEST}
    target = np.array([transform(response[y]) for y in TRAIN])
    obs = np.array([transform(response[y]) for y in TEST])
    models = {}
    for name,cols in (("mean",()),("delta",(delta,)),("lag",(lag,)),("delta_lag",(delta,lag))):
        def design(years):
            return np.array([[1]+[c[y] for c in cols] for y in years])
        beta,_,full_rank,_ = np.linalg.lstsq(design(TRAIN), target, rcond=None)
        assert full_rank == len(cols)+1
        models[name] = {"coef": beta.tolist(),"fitted":design(TEST)@beta}
    models["median"] = {"fitted":np.full(len(TEST),median(target))}
    models["persistence"] = {"fitted":np.array([lag[y] for y in TEST])}
    for m in models.values():
        exact = m["fitted"]
        m["mae"] = np.abs(exact-obs).mean().item()
        m["natural_mae"] = np.abs(np.maximum(0,exact if raw else np.expm1(exact))-np.array([response[y] for y in TEST])).mean().item()
        m["fitted"] = exact.tolist()
    best_form = "delta" if sp=="ACSA" else "delta_lag"
    err = np.abs(np.array(models[best_form]["fitted"])-obs)-np.abs(np.array(models["mean"]["fitted"])-obs)
    crop_ranks = rank([response[y] for y in TEST])
    temperature_ranks = rank([delta[y] for y in TEST])
    diagnostics = {"selected":best_form,"mae_minus_mean":err.mean().item(),
        "omit_one_year_delta_mae":[np.delete(err,i).mean().item() for i in range(len(TEST))],
        "years_lower_absolute_error_than_mean":int(sum(err<0)),"heldout_delta_crop_spearman":np.corrcoef(temperature_ranks,crop_ranks)[0,1].item()}
    return models,diagnostics,[dict(species=sp,year=y,observed_seeds_m2=response[y],previous_seeds_m2=response[y-1],
        summer_delta=delta[y],observed_log1p=transform(response[y]),**{n:m["fitted"][i] for n,m in models.items()}) for i,y in enumerate(TEST)]


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data",type=Path,default=HERE/"annual.csv")
    parser.add_argument("--out-dir",type=Path,default=Path.cwd())
    args=parser.parse_args()
    args.out_dir.mkdir(exist_ok=True,parents=True)
    data=annual_data(args.data)
    results = {}
    predictions = []
    for sp in SPECIES:
        result={}
        for name,station,raw in [("primary","both",False),("single_STA_1","STA_1",False),
                                 ("single_STA_6","STA_6",False),("raw_scale","both",True)]:
            models,checks,rows=fit_models(data,sp,station,raw)
            result[name]={"models":{n:{k:v for k,v in m.items() if k!="fitted"} for n,m in models.items()},"checks":checks}
            if name=="primary":
                predictions.extend(rows)
        results[sp]=result
    with (args.out_dir/"predictions.csv").open("w",newline="") as f:
        w=csv.DictWriter(f,list(predictions[0]),lineterminator="\n");w.writeheader();w.writerows(predictions)
    (args.out_dir/"metrics.json").write_text(json.dumps(results,indent=2)+"\n")
    for sp,result in results.items():
        m=result["primary"];name=m["checks"]["selected"]
        print(sp,name,m["models"][name]["mae"],m["models"]["mean"]["mae"],m["checks"]["heldout_delta_crop_spearman"])


if __name__=="__main__":
    main()
