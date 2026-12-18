"""Run independent fixed cells. Resume from complete result files."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import itertools
import json
import os
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--workers",type=int,default=2)
    ap.add_argument("--out",type=Path,default=HERE/"results")
    a=ap.parse_args()
    plan=json.loads((HERE/"design.json").read_text())
    def run(cell):
        t,b,p=cell
        out=a.out/f"T{t:02d}-{b}-{p:g}.json"
        if out.is_file():
            result=json.loads(out.read_text())
            assert (t,b,p)==(result["period"],result["basis"],result["p"])
            return
        env=dict(os.environ,OPENBLAS_NUM_THREADS="1",OMP_NUM_THREADS="1",MKL_NUM_THREADS="1")
        subprocess.run([sys.executable,"-B",str(HERE/"study.py"),"--period",str(t),
                        "--basis",b,"--p",str(p),"--out",str(out)],check=True,env=env)
    # Start the slowest high-noise sizes early. No outcome controls the queue.
    cells=itertools.product(reversed(plan["periods"]),plan["bases"],reversed(plan["probabilities"]))
    with ThreadPoolExecutor(max_workers=a.workers) as pool:
        list(pool.map(run,cells))
