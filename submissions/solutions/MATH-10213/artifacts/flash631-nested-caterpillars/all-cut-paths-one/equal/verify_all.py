'''Read-only standard-library replay of the unrestricted equal-center claim.'''
from argparse import ArgumentParser
from collections import Counter
from itertools import product
from pathlib import Path
from random import Random
from runpy import run_path
from time import perf_counter
import json

HERE = Path(__file__).resolve().parent
HALF = run_path(str(HERE / "half_inventory.py"))
A, C = HALF["A"], HALF["A"]["CORE"]


def require(test, *context):
    if not test:
        raise ValueError(context)


def literal_small(m):
    c = 2*m
    stat = Counter()
    for letters in product("LR",repeat=4*m-2):
        w = "".join(letters[:c-1])+"LL"+"".join(letters[c-1:])
        if w>w[::-1]:
            continue
        if C["original"](m,w) is not None:
            stat["original"]+=1
            continue
        graph,recipe=A["constructive"](m,w,True)
        require(graph is not None,"literal small failure",m,w)
        stat[recipe[0]]+=1
    return dict(stat)


def large_trials():
    rng = Random(688747)
    stat = Counter()
    for m in (9,10,11,12,18,31,70,127,304):
        dmax=(2*m+4)//5
        selections=set(range(1,min(dmax,8)+1))|{dmax,max(1,dmax-1),max(1,dmax//2)}
        for d in sorted(selections):
            for a in (d,d+1,d+3):
                if a+d>m+1:
                    continue
                for stray in (0,1,2,3,5,8):
                    left=["R"]*(2*m-a)
                    right=["R"]*(2*m-d)
                    locations=list(range(len(left)-1))+list(range(len(left),len(left)+len(right)-1))
                    for location in rng.sample(locations,stray):
                        if location<len(left):
                            left[location]="L"
                        else:
                            right[1+location-len(left)]="L"
                    word = "".join(left)+"L"*(a+d)+"".join(right)
                    if (a+d+stray)%2:
                        word=word[::-1]
                    if C["original"](m,word) is not None:
                        stat["original controls"]+=1
                        continue
                    graph, recipe = A["constructive"](m,word)
                    require(graph is not None, "analytic construction failed",m,a,d,word)
                    name,donors=recipe
                    stat[name+" graft controls"]+=1
                    stat["maximum donors in one control"]=max(stat["maximum donors in one control"],len(donors))
    require(stat["unequal graft controls"] and stat["symmetric graft controls"] and
            stat["maximum donors in one control"]>=100,"insufficient analytic coverage")
    return dict(stat)


def replay(max_literal):
    start=perf_counter()
    tiny = json.loads((HERE / "small.json").read_bytes())["order_five"]
    expected={min(w,w[::-1]) for w in map("".join,product("LR",repeat=4)) if w[1:3]=="LL"}
    require(set(tiny)==expected,"incomplete order-five inventory")
    for w,rows in tiny.items():
        A["BASE"]["audit"](rows,w)
    A["BASE"]["audit"]([(0,3,1)],"")
    damaged=[row[:] for row in tiny["LLLL"]]
    damaged[0][1]=damaged[0][0]
    try:
        A["BASE"]["audit"](damaged,"LLLL")
    except ValueError:
        pass
    else:
        raise ValueError("a corrupted witness passed")
    inventory={m:HALF["exact_inventory"](m) for m in range(2,9)}
    require([v["ordered profiles in the four-frame residual"] for v in inventory.values()]
            ==[4,35,346,3383,33008,328294,3313220],"inventory totals changed")
    literal={m:literal_small(m) for m in range(2,max_literal+1)}
    result={"small literal witnesses":len(tiny)+1,"rejected corrupt witness":1,
            "finite inventory":inventory,"full literal census":literal,"large tests":large_trials()}
    print(json.dumps(result,indent=2),flush=True)
    print(f"wall seconds {perf_counter()-start:.3f}",flush=True)


if __name__=="__main__":
    cli=ArgumentParser()
    cli.add_argument("--literal",type=int,choices=range(2,6),default=4)
    replay(cli.parse_args().literal)
