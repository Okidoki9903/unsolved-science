"""Native exact census and verification of the stored Skolem turn certificates."""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations, groupby
from pathlib import Path
from tempfile import TemporaryDirectory
from time import perf_counter
import json
import os
import re
import subprocess


HERE=Path(__file__).resolve().parent
SHAPES=(None,2,20,272,4160,65792,1049600,16781312,268451840)
HALF={
    (9,0):(1179648,515758,461621,0),
    (9,1):(1179648,1011112,960995,22),
    (10,0):(5242880,3009172,2655946,0),
    (11,0):(23068672,6305957,5214002,3),
    (12,0):(100663296,25793789,21591427,0),
    (13,0):(3561728,84917611,69077199,0),
    (14,0):(7138933,173145995,136659503,0),
    (15,0):(13673711,465271196,356445542,0),
}


def schedules(s,banks,extra_turns=False):
    n=4*s-1
    slots=list(range(1,2*n))+[2*n+1]
    masks=[set(),{1},*(a for g in range(2,n+1) for a in ({g},{1,g}))]
    for base in banks.values():
        if (sorted(g for w,g in base)!=list(range(1,n+1)) or
            sorted(x for w,g in base for x in (w-n,w-n-g))!=slots):
            raise ValueError("invalid hooked pair inventory",s)
    seen=set()
    for mask in [*masks,{2,12}]:
        for name,base in banks.items():
            if mask=={2,12} and (s!=10 or name!="shifted O"):
                continue
            rows=turned(base,mask)
            if rows[0][0]==3*n+1 and len({w for w,g in rows})==n and rows not in seen:
                seen.add(rows)
                yield rows
    if extra_turns:
        for mask in combinations(range(2,n+1),2):
            for base in banks.values():
                rows=turned(base,mask)
                if rows[0][0]==3*n+1 and len({w for w,g in rows})==n and rows not in seen:
                    seen.add(rows)
                    yield rows


def turned(base,mask):
    return tuple(sorted(((w-g,-g) if g in mask else (w,g) for w,g in base),
                        reverse=True))


def signature(word):
    return tuple(len(tuple(group)) for _,group in groupby(word))


def verify_graph(s,word,graph):
    n=4*s-1
    maximum=3*n+1
    if len(word)!=n-1 or len(graph)!=n:
        raise ValueError("graph does not have the requested size",s)
    used=set()
    joins=[]
    lengths=[]
    for i,tri in enumerate(graph):
        verts=set(tri)
        if len(verts)!=3 or any(not (0<=x<=maximum) or x==maximum-1 for x in verts):
            raise ValueError("invalid vertex label",s,i,tri)
        if i:
            common=verts&set(graph[i-1])
            if len(common)!=1 or verts&used!=common:
                raise ValueError("wrong incidence",s,i)
            joins.append(next(iter(common)))
        used.update(verts)
        lengths.extend(abs(x-y) for x,y in combinations(tri,2))
    groups=[(j,len(tuple(group))) for j,group in groupby(joins)]
    got=tuple(r for _,r in groups)
    expected=signature(word)
    if len({j for j,_ in groups})!=len(groups) or got not in (expected,expected[::-1]):
        raise ValueError("different cut path",s,got,expected)
    if sorted(lengths)!=list(range(1,maximum-1))+[maximum]:
        raise ValueError("wrong edge spectrum",s)


def verify_repairs(banks,repairs):
    tally=Counter()
    for route,cases in repairs.items():
        s,same=map(int,route.split("-"))
        c=2*s-1
        for word,entry in cases.items():
            if (word[c]!="L" or (word[c-1]=="L")!=same or len(entry["turn"])!=2
                or len(set(entry["turn"]))!=2):
                raise ValueError("wrong certificate scope",route,word)
            table=turned(banks[str(s)][entry["bank"]],entry["turn"])
            graph=entry["triangles"]
            verify_graph(s,word,graph)
            if table[0][0]!=12*s-2 or len({w for w,g in table})!=4*s-1:
                raise ValueError("illegal turn",route,word)
            for tri,(width,gap) in zip(graph,table):
                if sorted(abs(a-b) for a,b in combinations(tri,2))!=sorted((width,width-gap,abs(gap))):
                    raise ValueError("triangle does not preserve its paired differences",route,word)
            tally[route]+=1
    if dict(tally)!={"9-1":22,"11-0":3}:
        raise ValueError("residual bank coverage",dict(tally))
    return tally


def compile_native(folder,filename):
    exe=folder/(filename+".exe")
    source=str(HERE/(filename+".cs"))
    if os.name=="nt":
        compiler=Path(os.environ["WINDIR"])/"Microsoft.NET/Framework64/v4.0.30319/csc.exe"
        subprocess.run([compiler,"/nologo","/optimize+","/out:"+str(exe),source],check=True)
        return [str(exe)]
    subprocess.run(["mcs","-optimize+","-out:"+str(exe),source],check=True)
    return ["mono",str(exe)]


def run_native(sizes,same,banks,repairs):
    with TemporaryDirectory() as temp:
        folder=Path(temp)
        command=compile_native(folder,"Small" if same is None else "Bridge")
        for s in sizes:
            stamp=perf_counter()
            path=folder/"pairs.txt"
            if str(s) in banks:
                pairs=banks[str(s)]
            else:
                from runpy import run_path
                source=run_path(str(HERE.parent/"two-end"/"portfolio.py"))["pair_tables"](4*s-1)
                pairs={name:[(w,g) for w,g,_ in rows] for name,rows in source.items()}
            tables=list(schedules(s,pairs,extra_turns=(s>=13)))
            with path.open("w",encoding="ascii",newline="\n") as output:
                for table in tables:
                    output.write(" ".join(str(a) for row in table for a in row)+"\n")
            args=[*command]
            if same is None:
                args.append(str(path))
            else:
                c=2*s-1
                counts=[(a,b) for a in range(c+1) for b in range(c+1)
                        if s<13 or abs(a-b)<=2]
                args.extend((str(s),str(path),";".join(f"{a},{b}" for a,b in counts)))
                if same:
                    args.append("same")
                if s>=13:
                    args.append("prune")
            lines=subprocess.check_output(args,text=True).strip().splitlines()
            if same is None:
                expected=f"n={4*s-1} shapes={SHAPES[s]} unmatched=0"
                if lines!=[expected]:
                    raise ValueError("whole-word proof failed",s,lines[:8])
                row={"s":s,"scope":"all shapes","shapes":SHAPES[s],"misses":0}
            else:
                match=re.fullmatch(r"s=(\d+) half_visits=(\d+) compatible_pairs=(\d+) graphs=(\d+) misses=(\d+)",lines[-1])
                if not match or int(match[1])!=s or tuple(map(int,match.groups()[1:]))!=HALF[s,same]:
                    raise ValueError("half inventory mismatch",s,same,lines[-1])
                tail=HALF[s,same]
                words={"".join("L" if (v>>i)&1 else "R" for i in range(4*s-2))
                       for v in (int(line.split()[1]) for line in lines[:-1])}
                named=repairs.get(f"{s}-{same}",{})
                if len(lines)-1!=tail[-1] or len(words)!=tail[-1] or words!=set(named):
                    raise ValueError("literal residuals do not match archive",s,same,len(words))
                row={"s":s,"scope":"equal centers" if same else "opposite centers",
                     "half visits":tail[0],"compatible pairs":tail[1],"literal matches":tail[2],
                     "repaired":tail[3],"misses":0}
            row["schedules"]=len(tables)
            row["seconds"]=round(perf_counter()-stamp,3)
            print(json.dumps(row),flush=True)


def main():
    cli=ArgumentParser()
    cli.add_argument("mode",choices=("certificates","small","equal9","opposite"),nargs="?",
                     default="certificates")
    cli.add_argument("sizes",type=int,nargs="*")
    args=cli.parse_args()
    banks=json.loads((HERE/"pairings.json").read_bytes())
    repairs=json.loads((HERE/"repairs.json").read_bytes())
    print(json.dumps({"literal turn certificates":verify_repairs(banks,repairs)}),flush=True)
    if args.mode=="certificates":
        if args.sizes:cli.error("certificates mode takes no sizes")
        return
    allowed={"small":tuple(range(1,9)),"equal9":(9,),"opposite":tuple(range(9,16))}
    sizes=tuple(args.sizes) or allowed[args.mode]
    if set(sizes)-set(allowed[args.mode]):
        cli.error("sizes outside this verified mode")
    run_native(sizes,None if args.mode=="small" else int(args.mode=="equal9"),banks,repairs)


if __name__=="__main__":
    main()
