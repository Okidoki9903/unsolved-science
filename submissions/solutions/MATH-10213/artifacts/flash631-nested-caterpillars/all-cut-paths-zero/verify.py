'''Read-only verifier for the finite ordinary orders, with optional stress.'''
from argparse import ArgumentParser
from collections import Counter
from itertools import product
from pathlib import Path
from runpy import run_path
from time import perf_counter
import json

HERE=Path(__file__).resolve().parent
S=run_path(str(HERE/"small.py"))
F=S["F"]


def direct_crosscheck():
    m=4
    c=2*m-1
    full=set(F["nonisolated_residual"](m))
    checks=Counter()
    for bits in product("LR",repeat=2*c):
        word="".join(bits[:c])+"L"+"".join(bits[c:])
        a=c-len(word[:c].rstrip("L"))
        d=c-len(word[c+1:].lstrip("L"))
        if not a or a<d:
            continue
        checks["direct non-isolated profiles"]+=1
        graph,_,_=S["L"]["nonisolated_repair"](m,word)
        if graph is not None:
            continue
        if S["I"]["accepts"](S["I"]["OLD"]["table"](m,word,True),word):
            continue
        x=sum(1<<i for i,a in enumerate(word[:c]) if a=="L")
        y=sum(1<<i for i,a in enumerate(word[c+1:][::-1]) if a=="L")
        if (x,y) not in full:
            raise ValueError("finite reduction omitted literal failure",m,word)
        checks["direct failures contained in half inventory"]+=1
    return dict(checks)


def replay(large):
    start=perf_counter()
    inventory={}
    for m in range(4,12):
        stats,missing=F["try_nonisolated"](m)
        if missing:
            raise ValueError("uncovered non-isolated finite profiles",m,missing[:5],len(missing))
        inventory[m]=stats
    tiny={m:S["tiny"](m) for m in (1,2,3)}
    full={m:S["isolated_direct"](m) for m in (4,5)}
    critical={}
    for m in (6,9):
        halves,states,bad=S["isolated_critical"](m)
        if bad:
            raise ValueError("uncovered isolated finite profiles",m,bad[:5],len(bad))
        critical[m]={"halves":halves,"outcomes":states}
    if large:
        S["L"]["stress"](1)
    damaged=[list(row) for row in S["ORDER_FOUR"]["LRL"]]
    damaged[0][2]=damaged[0][1]
    if S["I"]["accepts"](damaged,"LRL"):
        raise ValueError("corrupted literal label accepted")
    stat={"small literal":tiny,"isolated complete":full,
          "rejected corruption controls":1,
          "isolated critical":critical,"non-isolated residual":inventory,
          "independent finite controls":direct_crosscheck(),
          "seconds":round(perf_counter()-start,3)}
    print(json.dumps(stat,indent=2),flush=True)


if __name__=="__main__":
    cli=ArgumentParser()
    cli.add_argument("--large",action="store_true")
    replay(cli.parse_args().large)
