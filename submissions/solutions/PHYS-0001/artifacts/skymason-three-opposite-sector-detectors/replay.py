"""Audit the stored record or regenerate all fixed physical sample banks."""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import math
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent


def read(path):
    return json.loads(path.read_bytes())


def exact_p(improved,worsened):
    n=improved+worsened
    return min(1.,2*sum(math.comb(n,i) for i in range(1+min(improved,worsened)))/2**n)


def stored():
    manifest=read(HERE/"repro.json")
    paths=set()
    for entry in manifest["files"]:
        name=Path(entry["path"])
        path=(HERE/name).resolve()
        if name.is_absolute() or ".." in name.parts or HERE not in path.parents or path in paths:
            raise ValueError("Invalid manifest path")
        paths.add(path)
        if sha256(path.read_bytes()).hexdigest()!=entry["sha256"]:
            raise ValueError(f"Hash mismatch in {name}")
    seeds=set()
    hashes=set()
    total=0
    for directory,output,arm in (("cells","results.json",1),("three-cells","three-results.json",2),
                                 ("replication","replication-results.json",2)):
        results=read(HERE/output)
        primary=[]
        for r in results["cells"]:
            name=(f"{r['basis']}.json" if directory=="replication" else f"T{r['period']}-{r['basis']}-{r['p']:g}.json")
            cell=read(HERE/directory/name)
            assert cell["n"]==r["n"] and cell["k"]==r["k"] and cell["basis"]==r["basis"]
            counts=[]
            for b in cell["banks"]:
                assert b["seed"] not in seeds and len(b["wrong_logicals"])==b["shots"]
                seeds.add(b["seed"])
                for label in ("terminal_sha256","detector_sha256","selected_sha256"):
                    assert b[label] not in hashes
                    hashes.add(b[label])
                counts+=b["wrong_logicals"]
            total+=len(counts)
            for key,i in (("matched",arm),("permuted",arm+1),("single",1)):
                if key not in r: continue
                s=r[key]
                sums=[sum(w[j]>0 for w in counts) for j in (0,i)]
                imp=sum(w[0]>0 and w[i]==0 for w in counts)
                wors=sum(w[0]==0 and w[i]>0 for w in counts)
                assert sums==[s["baseline"],s["candidate"]] and len(counts)==s["shots"]
                assert (imp,wors)==(s["improved"],s["worsened"])
                assert abs(exact_p(imp,wors)-s["paired_exact_two_sided_p"])<1e-12
            if r["p"]==.0015: primary.append(r["matched"])
        assert len(primary)==results["prespecified_primary_cells"]
        adjusted=0.
        for i,r in enumerate(sorted(primary,key=lambda s:s["paired_exact_two_sided_p"])):
            adjusted=max(adjusted,min(1.,(len(primary)-i)*exact_p(r["improved"],r["worsened"])))
            assert abs(adjusted-r["holm_adjusted_primary_p"])<1e-12
    assert total==2560 and len(seeds)==36
    print(f"Recomputed counts and paired tests on {total} distinct physical blocks in {len(seeds)} banks.")


def fresh(work, workers):
    env=dict(os.environ,OMP_NUM_THREADS="1",OPENBLAS_NUM_THREADS="1",MKL_NUM_THREADS="1")
    jobs=[]
    for folder,script in (("cells","herald.py"),("three-cells","three.py")):
        for t in (5,6):
            for basis in ("X","Z"):
                for p in (.0015,.008):
                    jobs.append((script,[str(t),basis,str(p)],HERE/folder/f"T{t}-{basis}-{p:g}.json"))
    for basis in ("X","Z"):
        jobs.append(("replicate.py",[basis],HERE/"replication"/f"{basis}.json"))
    def one(job):
        script,args,expected=job
        new=work/(expected.parent.name+"-"+expected.name)
        subprocess.run([sys.executable,"-B",str(HERE/script),*args,str(new)],env=env,check=True)
        if read(new)!=read(expected):
            raise ValueError(f"Regenerated record differs for {expected.name}. Platform-dependent Stim samples can differ.")
        print(f"Reproduced {expected.parent.name}/{expected.name}.",flush=True)
    with ThreadPoolExecutor(workers) as pool:
        list(pool.map(one,jobs))
    from controls import baseline_regression, truth_table
    from three_controls import direct
    archived=read(HERE/"three-controls.json")
    assert [direct(basis=b) for b in ("X","Z")]==archived["direct_physical_checks"]
    assert truth_table()==read(HERE/"controls.json")["joint_parity_truth_table"]
    assert baseline_regression(read(HERE/"smoke.json"))==read(HERE/"controls.json")["baseline_regression"]
    print("All 18 new physical cells and the independent modeling controls reproduced.")


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("--fresh",action="store_true")
    ap.add_argument("--workers",type=int,default=2)
    ap.add_argument("--repo",type=Path,help="Also rerun the external registered verifier and official CLI on both matrices")
    args=ap.parse_args()
    if not 1<=args.workers<=8: ap.error("--workers must be 1 to 8")
    stored()
    if args.repo:
        from native import check
        if check(args.repo.resolve())!=read(HERE/"native_reports.json"):
            raise ValueError("The current registered verifier differs from the saved reports")
        print("Both native matrices passed the official verifier and CLI.")
    if args.fresh:
        with TemporaryDirectory(prefix="phys-herald-samples-") as t:
            fresh(Path(t),args.workers)
