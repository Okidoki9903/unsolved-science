"""Check the degree-eight bridge at orders 3 through 195."""
from argparse import ArgumentParser
from pathlib import Path
from runpy import run_path
from tempfile import TemporaryDirectory
import json
import os
import subprocess

import z3


HERE = Path(__file__).resolve().parent
problem = run_path(str(HERE / "checkpoints.py"))["problem"]


def tables(s,bases):
    n=4*s-1
    expected=[*range(1,2*n),2*n+1]
    masks=[set(),{1},*(a for g in range(2,n+1) for a in ({g},{1,g}))]
    seen=set()
    for rows in bases.values():
        if (sorted(g for w,g in rows)!=list(range(1,n+1))
                or sorted(x for w,g in rows for x in (w-n,w-n-g))!=expected):
            raise ValueError("invalid hooked source",s)
    named=list(bases.items())
    for mask in [*masks,{2,12}]:
        for name,base in named:
            if mask=={2,12} and (s!=10 or name!="shifted O"):continue
            rows=tuple(sorted(((w-g,-g) if g in mask else (w,g) for w,g in base),reverse=True))
            if rows[0][0]!=3*n+1 or len({w for w,g in rows})!=n or rows in seen:continue
            seen.add(rows)
            yield " ".join(str(x) for row in rows for x in row)


def compile_native(folder):
    exe=folder/"bridge.exe"
    if os.name=="nt":
        compiler=Path(os.environ["WINDIR"])/"Microsoft.NET/Framework64/v4.0.30319/csc.exe"
        subprocess.run([compiler,"/nologo","/optimize+","/out:"+str(exe),HERE/"Bridge.cs"],check=True)
        return [str(exe)]
    subprocess.run(["mcs","-optimize+","-out:"+str(exe),HERE/"Bridge.cs"],check=True)
    return ["mono",str(exe)]


def run_native(command,s,file,counts=None,same=False):
    args=[*command,str(s),str(file)]
    if counts is not None:
        args.append(";".join(f"{a},{b}" for a,b in counts))
        if same:args.append("same")
    output=subprocess.check_output(args,text=True).strip()
    if not output.endswith("misses=0") or "unmatched" in output:
        raise ValueError("failed graph matching",s,output[:1800])
    return output


def main():
    parser=ArgumentParser()
    parser.add_argument("--first",type=int,default=1)
    parser.add_argument("--last",type=int,default=49)
    settings=parser.parse_args()
    bins=json.loads((HERE/"count-bins.json").read_text())
    data=json.loads((HERE/"base-pairings.json").read_text())
    with TemporaryDirectory() as temp:
        directory=Path(temp)
        native=compile_native(directory) if settings.first<=14 else []
        for s in range(settings.first,settings.last+1):
            file=directory/"tables.txt"
            if s<=14:
                file.write_text("\n".join(tables(s,data[str(s)]))+"\n",encoding="ascii")
            if s<=7:
                report=run_native(native,s,file)
                length=4*s-2
                ways=[1,1,2]
                while len(ways)<=length:
                    ways.append(sum(ways[-3:]))
                if f"graphs={ways[length]} " not in report:raise ValueError("word count",report)
                print("full",report,flush=True)
                continue
            for same in (False,True):
                if s==9 and same:
                    c=2*s-1
                    interval=range(c//4,c-c//4+1)
                    print("equal",run_native(native,s,file,[(a,b) for a in interval for b in interval],True),flush=True)
                    continue
                sol,p=problem(s,same,40,extra=(s<=14))
                if s<=14 and not same:
                    c=2*s-1
                    allowed=bins[str(s)]
                    sol.add(z3.Not(z3.Or(*[z3.And(p[c]==a,p[-1]-p[c]==c-b) for a,b in allowed])))
                result=sol.check()
                if result!=z3.unsat:raise ValueError("unclosed checkpoint query",s,same,str(result))
                if s<=14 and not same:
                    print("opposite",run_native(native,s,file,allowed),flush=True)
                else:
                    print(s,"equal" if same else "opposite","UNSAT",flush=True)


if __name__=="__main__":
    main()
