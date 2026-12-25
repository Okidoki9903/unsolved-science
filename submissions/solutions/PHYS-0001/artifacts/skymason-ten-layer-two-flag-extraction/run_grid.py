"""Run a fixed independent-schedule study and resume completed cells."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
D=json.loads((HERE/"design.json").read_text())


def grid():
    for t in reversed(D["periods"]):
        for p in reversed(D["probabilities"]):
            for b in D["bases"]:
                for scheme in D["schedules"]:
                    yield t,b,p,scheme
                pad=D["padded_secondary"]
                if t==pad["period"] and p in pad["probabilities"] and b in pad["bases"]:
                    yield t,b,p,"padded"


def spec(t,b,p,scheme):
    i=D["probabilities"].index(p)
    seeds=[s+10000*t+1000*D["schedule_indices"][scheme]+100*int(b=="Z")+i for s in D["bank_offsets"]]
    prefix=D["lsd_prefix_per_bank"][i] if scheme!="padded" else D["padded_secondary"]["lsd_prefix_per_bank"]
    return seeds,D["shots_per_bank"][i],prefix


def run_one(t,b,p,scheme,path):
    from decoder import score_cell
    seeds,shots,prefix=spec(t,b,p,scheme)
    result=score_cell(t,b,p,D["rounds"],scheme,seeds,shots,prefix)
    tmp=path.with_suffix(".partial")
    tmp.write_text(json.dumps(result,separators=(",",":"))+"\n")
    tmp.replace(path)
    totals=[sum(s[j]>0 for a in result["banks"] for s in a["wrong_bits"] if len(s)>j) for j in (0,1)]
    print(t,b,p,scheme,totals,flush=True)


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--workers",type=int,default=2)
    ap.add_argument("--out",type=Path,required=True)
    ap.add_argument("--cell",nargs=4,metavar=("T","BASIS","P","SCHEME"))
    args=ap.parse_args()
    if args.cell:
        t,b,p,scheme=args.cell
        run_one(int(t),b,float(p),scheme,args.out)
    else:
        args.out.mkdir(parents=True,exist_ok=True)
        def run(cell):
            t,b,p,s=cell
            path=args.out/f"T{t:02d}-{b}-{p:g}-{s}.json"
            if path.exists():
                old=json.loads(path.read_text())
                if (old["period"],old["basis"],old["p"],old["schedule"])!=cell:
                    raise ValueError("inconsistent existing result")
                return
            env=dict(os.environ,OPENBLAS_NUM_THREADS="1",OMP_NUM_THREADS="1",MKL_NUM_THREADS="1")
            subprocess.run([sys.executable,"-B",str(HERE/"run_grid.py"),"--cell",str(t),b,str(p),s,
                            "--out",str(path)],env=env,check=True)
        with ThreadPoolExecutor(max_workers=args.workers) as pool: list(pool.map(run,grid()))
