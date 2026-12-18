"""Recompute finite PHYS-0001 block-error comparisons and their controls.

Use --stored for a quick standard-library check of the supplied shots, statistics,
matrix payload and result hashes. With no --stored, the main grid is simulated
again, and its physical calibration and static controls are also replayed.
"""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from pair_stats import compact, summarize

HERE=Path(__file__).resolve().parent
DESIGN=json.loads((HERE/"design.json").read_text())


def read(name):
    return json.loads((HERE/name).read_text())


def verify_stored(repo):
    matrix=gzip.decompress((HERE/"solution.json.gz").read_bytes())
    controls=read("matched_controls_final.json")
    reference=next(entry for entry in controls["periods"] if entry["period"]==10)
    if hashlib.sha256(matrix).hexdigest()!=reference["payload_sha256"]:
        raise ValueError("Native matrix payload differs from the one verified by the registered CLI")
    if repo:
        with tempfile.TemporaryDirectory() as folder:
            tmp=Path(folder)/"solution.json"
            tmp.write_bytes(matrix)
            result=subprocess.run([sys.executable,str(repo/"tools/unsolved.py"),"verify","PHYS-0001",str(tmp)],
                                  check=True,capture_output=True,text=True)
            official=json.loads(result.stdout)
            if official!=reference["official"]:
                raise ValueError("Registered verifier receipt differs. Check the verifier revision.")
            print("Registered verifier accepted the 2750-qubit dense solution.json.",flush=True)
    manifest=read("repro.json")
    for item in manifest["files"]:
        if hashlib.sha256((HERE/item["path"]).read_bytes()).hexdigest()!=item["sha256"]:
            raise ValueError("File hash differs: "+item["path"])
    measured=read("measured.json")
    expected=read("summary.json")
    if summarize(measured,DESIGN)!=expected:
        raise ValueError("Paired tables differ from the shot-level evidence")
    print("Verified the bundled input, recorded shots, paired tables, confidence intervals and file hashes.",flush=True)
    return measured


def replay(repo,work,workers):
    env=dict(os.environ,OPENBLAS_NUM_THREADS="1",OMP_NUM_THREADS="1",MKL_NUM_THREADS="1")
    def run(script,*args):
        subprocess.run([sys.executable,"-B",str(HERE/script),*map(str,args)],env=env,check=True)
    outfile=work/"size_controls.json"
    run("verify_matched_sizes.py","--output",outfile,*(["--repo",repo] if repo else []))
    signature_file=work/"signatures.json"
    run("verify_models.py","--out",signature_file)
    new=json.loads(signature_file.read_text())["checks"]
    old=read("true_signature_receipt.json")["checks"]
    if [(r["sorted_signature_sha256"],r["only_forward"],r["only_backward"]) for r in new] != [
         (r["sorted_signature_sha256"],r["only_forward"],r["only_backward"]) for r in old]:
        raise ValueError("Independent circuit signatures differ")
    from quotient_audit import audit
    for r in read("quotient_checks.json"):
        cap=0 if r["audited_quotient_parities"]==r["all_quotient_parities"] else r["audited_quotient_parities"]
        audit(r["period"],r["basis"],r["p"],r["rounds"],cap,r["shot_count"])
    run("run_grid.py","--workers",workers,"--out",work/"grid")
    observed=[compact(json.loads(f.read_text())) for f in (work/"grid").glob("T*.json")]
    tables=summarize(observed,DESIGN)
    (work/"replayed_summary.json").write_text(json.dumps(tables,indent=2)+"\n")
    key=lambda r:(r["period"],r["basis"],r["p"])
    baseline={key(c):c for c in read("measured.json")}
    unchanged=sum(c["banks"]==baseline[key(c)]["banks"] for c in observed)
    shots_match=sum([b["input_sha256"] for b in c["banks"]]==[b["input_sha256"] for b in baseline[key(c)]["banks"]] for c in observed)
    print(f"Re-simulated {len(observed)} cells; {shots_match} have identical detector streams and {unchanged} match all reported outcomes.")
    if shots_match==len(observed) and unchanged!=len(observed):
        raise ValueError("Matching physical records yielded different outcomes. Check decoder and dependency versions.")
    if shots_match<len(observed):
        print("Some seeded physical streams differ on this platform. Fresh paired results are in replayed_summary.json.")


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--stored",action="store_true",help="check supplied evidence without re-simulating")
    ap.add_argument("--repo",type=Path,help="Unsolved Science checkout for the registered verifier")
    ap.add_argument("--work",type=Path,default=Path("phys0001-replay"),help="write fresh run results here")
    ap.add_argument("--workers",type=int,default=2)
    a=ap.parse_args()
    repo=a.repo.resolve() if a.repo else next((d for d in HERE.parents if (d/"verifiers/phys-0001-qldpc/verify.py").is_file()),None)
    if a.workers<1: ap.error("--workers must be positive")
    verify_stored(repo)
    if not a.stored:
        a.work.mkdir(parents=True,exist_ok=True)
        replay(repo,a.work.resolve(),a.workers)
