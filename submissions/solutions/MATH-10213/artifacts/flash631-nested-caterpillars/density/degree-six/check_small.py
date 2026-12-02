"""Compile the one-thread finite matching replay and check the orbit counts."""
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parent


def tables(n, bases):
    top = 3*n+int(n%4>=2)
    masks = [set(), {1}]
    for gap in range(2,n+1):
        masks.extend(({gap},{1,gap}))
    expected = [*range(1,3*n),top]
    seen = set()
    for base in bases:
        if sorted(d for width,gap in base for d in (width,gap,width-gap)) != expected:
            raise ValueError("base edge inventory")
    for mask in masks:
        for base in bases:
            a = tuple(sorted(((w-g,-g) if g in mask else (w,g) for w,g in base),reverse=True))
            if a[0][0] == top and len({w for w,g in a}) == n and a not in seen:
                seen.add(a)
                yield " ".join(str(v) for pair in a for v in pair)


def fib(k):
    a,b=0,1
    for _ in range(k):
        a,b=b,a+b
    return a


def main():
    data=json.loads((root/"small_pairs.json").read_text(encoding="utf8"))
    ordinary=json.loads((root/"ordinary_pairs.json").read_text(encoding="utf8"))
    orders=[(4*s-1,data[str(s)],fib(2*s+1)) for s in range(1,11)]
    orders += [(n,ordinary[str(n)],fib(n//2)) for n in (4,8,16,20,28,32,40)]
    with TemporaryDirectory() as temp:
        work=Path(temp)
        exe=work/"Small.exe"
        if os.name=="nt":
            compiler=Path(os.environ["WINDIR"])/"Microsoft.NET/Framework64/v4.0.30319/csc.exe"
            subprocess.run([compiler,"/nologo","/optimize+","/out:"+str(exe),root/"Small.cs"],check=True)
            command=[str(exe)]
        else:
            subprocess.run(["mcs","-optimize+","-out:"+str(exe),root/"Small.cs"],check=True)
            command=["mono",str(exe)]
        for n,bases,fixed in orders:
            records=work/"rows.txt"
            records.write_text("\n".join(tables(n,bases.values()))+"\n",encoding="ascii")
            actual=subprocess.check_output([*command,str(records)],text=True).strip()
            expected=(fib(n)+fixed)//2
            if actual != f"n={n} shapes={expected} unmatched=0":
                raise ValueError(actual)
            print(actual,flush=True)


if __name__=="__main__":
    main()
