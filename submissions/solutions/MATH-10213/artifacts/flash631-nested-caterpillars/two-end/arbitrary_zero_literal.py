"""Compare the order-4m integer rejection rules with actual labelled graphs."""
from collections import Counter
from itertools import product
from pathlib import Path
from random import Random
from runpy import run_path
import z3


HERE = Path(__file__).resolve().parent
end = run_path(str(HERE/"zero_literal.py"))
region = run_path(str(HERE/"arbitrary_zero_symbolic.py"))["region"]
P = end["P"]


def profiles(n):
    N = n-1
    for p in range(N//2):
        for a in range(2,N-p):
            for q in range(0,N-p-a,2):
                for b in range(2,N-p-a-q+1):
                    r = N-p-a-q-b
                    if r>=max(1,p):
                        yield p,a,q,b,r


def word(params):
    p,a,q,b,r = params
    start = ("RL" if p%2 else "LR")*((p+1)//2)
    return start[:p]+"L"*a+"RL"*(q//2)+"R"*b+("LR"*((r+1)//2))[:r]


def small(n,w):
    for table in P["pair_tables"](n).values():
        for moves in (w,w[::-1]):
            for t,_ in P["schedules"](n,table,0):
                answer = P["construct"](n,moves,table,t)
                if answer:
                    P["audit"](answer,w)
                    return
    raise ValueError("no small graph",n,w)


def compare(m,params):
    w = word(params)
    p,a,q,b,r = params
    mid = w[2*m-2:2*m+1]
    totals = Counter()
    for rev,layout,v in product((False,True),("reverse","direct"),(0,1)):
        moves = w[::-1] if rev else w
        fun = end["reverse_layout" if layout=="reverse" else "original_layout"]
        graph = fun(m,moves,v)
        if graph:
            P["audit"](graph,w)
        solver,variables = region(p%2,r%2,mid,(rev,layout,v))
        solver.add(*(var==x for var,x in zip(variables,(m,*params))))
        state = solver.check()
        if state != (z3.unsat if graph else z3.sat):
            raise ValueError("mismatched rejection",m,params,rev,layout,v,state,bool(graph))
        totals["labeled" if graph else "rejected"] += 1
    if not totals["labeled"]:
        raise ValueError("no recipe",m,params)
    return totals


if __name__=="__main__":
    for m in range(1,6):
        count = 0
        for params in profiles(4*m):
            small(4*m,word(params))
            count += 1
        print("small",4*m,count,flush=True)
    rng = Random(102130)
    totals = Counter()
    for m in (6,14,39,112):
        N = 4*m-1
        for _ in range(16):
            while True:
                i,j,k,l = sorted(rng.sample(range(N-2),4))
                q = 2*((k-j)//2)
                params = (i,2+j-i,q,2+l-k,N-l-4+(k-j-q))
                if params[-1]>=max(1,i):
                    break
            totals.update(compare(m,params))
    print("per-recipe controls",dict(totals))
