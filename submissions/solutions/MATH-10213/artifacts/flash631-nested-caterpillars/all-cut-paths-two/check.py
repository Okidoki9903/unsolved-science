"""Replay the unrestricted cut-path theorem at orders 4m+2."""
from pathlib import Path
from runpy import run_path
from tempfile import TemporaryDirectory
from hashlib import sha256
import argparse
import gzip
import json
import os
import re
import subprocess
import sys

HERE=Path(__file__).resolve().parent

def program(folder,name,files):
    exe=folder/(name+".exe")
    if os.name=="nt":
        compiler=Path(os.environ["WINDIR"])/"Microsoft.NET/Framework64/v4.0.30319/csc.exe"
        options=[str(compiler),"/nologo","/optimize+","/out:"+str(exe)]
        cmd=[str(exe)]
    else:
        options=["mcs","-optimize+","-out:"+str(exe)]
        cmd=["mono",str(exe)]
    subprocess.run([*options,*(str(HERE/name) for name in files)],check=True)
    return cmd

def canonical(word):
    swap=str.maketrans("LR","RL")
    return min(z if z[0]=="R" else z.translate(swap) for z in (word,word[::-1]))

def finite(folder,orders):
    native=program(folder,"Census",["SmallWide.cs","HalfBridge.cs","HalfAdvanced.cs"])
    helpers=run_path(str(HERE/"small_grafts.py"))
    score=helpers["AUDIT"]
    seeds=json.loads(gzip.decompress((HERE/"startup-witnesses.json.gz").read_bytes()))
    expected=json.loads((HERE/"finite-counts.json").read_bytes())
    for m in orders:
        n=4*m+2
        table=folder/"rows.txt"
        table.write_text("\n".join(helpers["P"]["stream"](m))+"\n",encoding="ascii",newline="\n")
        job=subprocess.run([*native,str(table),*(["advanced"] if m>=9 else ["half"] if m>=5 else [])],capture_output=True,text=True,check=True)
        lines=job.stdout.splitlines()
        summary=re.fullmatch(r"n=(\d+) shapes=(\d+) unmatched=(\d+)",lines[-1])
        if not summary:raise ValueError("invalid C# output",m)
        order,tested,miss=map(int,summary.groups())
        total=(2**(n-2)+2**((n-1)//2))//2
        words=lines[:-1]
        if order!=n or miss!=len(words) or len({canonical(w) for w in words})!=miss:
            raise ValueError("truncated or repeated output",m)
        if m<5:
            if tested!=total:raise ValueError("incomplete orbit domain",m)
        else:
            data=expected[str(m)]
            counts=re.fullmatch(r"isolated=(\d+) repeated=(\d+)",job.stderr.strip())
            if (counts is None or [int(x) for x in counts.groups()]!=[data["isolated residuals"],data["repeated residuals"]]
                or tested!=data["matching input"] or tested>total or miss!=data["unmatched"]
                or total!=data["total shapes"]):
                raise ValueError("inconsistent half domain",m)
        if m<8:
            bank=seeds[str(m)]
            if {canonical(w) for w in words}!={canonical(w) for w in bank} or len(bank)!=len(words):
                raise ValueError("stored graphs do not cover matching failures",m)
            for w,g in bank.items():score(g,w)
        else:
            digest=sha256()
            for w in words:
                try:graph,_=helpers["R"]["solve"](m,w)
                except (ValueError,IndexError):graph=None
                if graph is None:graph,_=helpers["try_grafts"](m,w,1)
                if graph is None:raise ValueError("missing residual labeling",w)
                score(graph,w)
                digest.update((json.dumps([w,graph],separators=(",",":"))+"\n").encode("ascii"))
            if digest.hexdigest()!=data["witness digest"]:raise ValueError("literal graph digest",m,digest.hexdigest())
        print(f"m={m} n={n}: {total} shapes, {tested} matched or checked, {miss} literal repairs",flush=True)

def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("part",nargs="?",choices=("quick","all","proof","finite","bridge","supplement","recipes","audit","hashes"),default="quick")
    cli.add_argument("--orders",type=int,nargs="+",choices=range(13),metavar="M",help="replay only these finite orders")
    args=cli.parse_args()
    part=args.part
    if args.orders and part!="finite":cli.error("--orders applies only to finite")
    if part in ("quick","all","bridge","supplement","recipes","hashes"):
        receipt=json.loads((HERE/"receipt.json").read_bytes())
        for key,digest in receipt["sha256"].items():
            raw=(HERE/key).read_bytes()
            if not key.endswith(".gz"):raw=raw.replace(b"\r\n",b"\n")
            if sha256(raw).hexdigest()!=digest:raise ValueError("file hash",key)
        print("Input hashes verified.",flush=True)
    with TemporaryDirectory() as directory:
        folder=Path(directory)
        if part in ("quick","all","proof"):
            subprocess.run([sys.executable,"-I","-B","-O",str(HERE/"intervals.py")],check=True)
            subprocess.run(program(folder,"MaskProof",["PortfolioAudit.cs"]),check=True)
            subprocess.run([sys.executable,"-I","-B","-O",str(HERE/"proof39.py")],check=True)
            subprocess.run(program(folder,"Front39",["Front39.cs"]),check=True)
        if part in ("all","bridge"):
            subprocess.run([*program(folder,"FrontBridge",["Front39.cs"]),"bridge"],check=True)
            for name in ("isolated.py","controls.py","central_runs.py"):
                subprocess.run([sys.executable,"-I","-B","-O",str(HERE/"direct"/name)],check=True)
        if part in ("all","supplement"):
            subprocess.run([*program(folder,"FrontExtra",["Front39.cs"]),"supplement"],check=True)
            subprocess.run([sys.executable,"-I","-B","-O",str(HERE/"direct"/"supplement.py")],check=True)
        if part in ("all","recipes"):
            subprocess.run([*program(folder,"FrontRecipes",["Front39.cs"]),"recipes"],check=True)
            subprocess.run([sys.executable,"-I","-B","-O",str(HERE/"direct"/"recipes.py")],check=True)
        if part in ("all","finite"):finite(folder,args.orders or range(13))
        if part in ("quick","all","audit"):
            for name in ("direct.py","repeated_controls.py","finite_controls.py"):
                subprocess.run([sys.executable,"-I","-B","-O",str(HERE/name)],check=True)

if __name__=="__main__":main()
