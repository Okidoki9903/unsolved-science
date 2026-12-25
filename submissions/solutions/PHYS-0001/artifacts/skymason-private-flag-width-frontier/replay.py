"""Verify the saved evidence or regenerate the selected finite noise measurements.

The stored check uses standard Python. For full sampling install requirements.txt.
Pass --repo to select the upstream checkout containing the registered verifier.
"""
from argparse import ArgumentParser
from hashlib import sha256
import gzip
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory, mkdtemp

HERE = Path(__file__).resolve().parent
VERIFIER = Path("verifiers/phys-0001-qldpc/verify.py")
VERIFIER_HASH = "a03b8d3e7cc970ca192944077c13d02f3926bbd092c692f3e0365bb5a43ff8f4"
NATIVE_HASH = "a44b73b127b0acb34cba10e6786328dfb881321c03ca21cbaaf8b266fc379d25"


def read(path):
    return json.loads(Path(path).read_text())


def run(script, *args):
    subprocess.run([sys.executable, "-B", str(HERE/script), *map(str,args)], cwd=HERE, check=True)


def compare(output, expected):
    if read(output) != read(HERE/expected):
        raise ValueError(f"Recomputed output differs from {expected}")


def repo_path(explicit):
    if explicit:
        path = explicit.resolve()
        if (path/VERIFIER).is_file():
            return path
        raise ValueError("No PHYS-0001 verifier at the requested checkout")
    return next((p for p in HERE.parents if (p/VERIFIER).is_file()), None)


def check_stored(repo, work):
    files = read(HERE/"repro.json")["files"]
    listed = set()
    for row in files:
        relative = Path(row["path"])
        if relative.parent != Path(".") or relative.name in listed:
            raise ValueError(f"Unexpected artifact path {relative}")
        listed.add(relative.name)
        if sha256((HERE/relative).read_bytes()).hexdigest() != row["sha256"]:
            raise ValueError(f"Checksum changed for {relative}")
    native = gzip.decompress((HERE/"solution.json.gz").read_bytes())
    if sha256(native).hexdigest() != NATIVE_HASH:
        raise ValueError("Changed native input")
    if repo:
        if sha256((repo/VERIFIER).read_bytes()).hexdigest() != VERIFIER_HASH:
            raise ValueError("Registered verifier revision differs from the one cited in STUDY.md")
        path = work/"solution.json"
        path.write_bytes(native)
        proc = subprocess.run([sys.executable, "-B", str(repo/"tools/unsolved.py"),
                              "verify","PHYS-0001",str(path)],capture_output=True,text=True,check=True)
        result = json.loads(proc.stdout)
        reference = next(x["official"] for x in read(HERE/"static_native.json")["periods"] if x["period"]==10)
        if result != reference or result["verified"] is not True:
            raise ValueError("Official matrix output changed")
        print("Registered verifier accepted the 2750-qubit matrix.",flush=True)
    else:
        print("Provide --repo for the additional registered-verifier check.",flush=True)
    target = work/"verified.json"
    run("width_certificates.py","--out",target)
    compare(target,"width_certificates.json")
    run("retimed_transfer.py","--payload",HERE/"solution.json.gz","--output",target)
    compare(target,"retimed_transfer.json")
    run("verify_pipeline.py","--out",target)
    compare(target,"pipeline_receipt.json")
    run("width_stats.py","--raw",HERE/"width_observations.json","--out",target)
    compare(target,"noise_results.json")
    print(f"Verified the bundled input, {len(listed)} file hashes, width certificates, pipeline and statistical tables.",flush=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--stored",action="store_true")
    parser.add_argument("--repo",type=Path)
    parser.add_argument("--workers",type=int,default=2)
    parser.add_argument("--work",type=Path,help="new directory for fresh grid outputs")
    opts=parser.parse_args()
    if opts.workers < 1:
        parser.error("workers must be positive")
    with TemporaryDirectory(prefix="phys0001-width-") as d:
        check_stored(repo_path(opts.repo),Path(d))
    if opts.stored:
        return
    if opts.work:
        work = opts.work.resolve()
        work.mkdir(parents=True,exist_ok=False)
    else:
        work = Path(mkdtemp(prefix="physical-width-sampling-"))
    print(f"Saving fresh physical sampling results to {work}",flush=True)
    run("width_noise.py","--workers",opts.workers,"--out",work/"grid")
    run("width_stats.py","--cells",work/"grid","--save-raw",work/"observations.json","--out",work/"results.json")
    if read(work/"observations.json") != read(HERE/"width_observations.json"):
        raise ValueError(f"Physical receipts differ. Stim streams are platform and version dependent. Fresh results are in {work}.")
    compare(work/"results.json","noise_results.json")
    print("Reproduced every finite physical shot bank and count.",flush=True)


if __name__=="__main__":
    main()
