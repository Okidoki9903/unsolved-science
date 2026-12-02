"""Score each accepted third-residue schedule on its actual triangle coordinates."""
from collections import Counter
from itertools import islice,product
from pathlib import Path
from random import Random
from runpy import run_path
import z3


HERE=Path(__file__).resolve().parent
END=HERE
LIB=run_path(str(END/"generic_literal.py"))
P=LIB["P"]
direct=run_path(str(END/"zero_literal.py"))["original_layout"]
ordinary=run_path(str(HERE/"arbitrary_zero_literal.py"))
solver_for=run_path(str(HERE/"arbitrary_three_symbolic.py"))["solver_for"]


def check_one(m,w,recipe):
    rev,name,v,b,k=recipe
    moves=w[::-1] if rev else w
    if name=="direct":
        return direct(m,moves,b,hooked=True,hlow=k)
    table_name={"O":"shifted O","Bang":"shifted Bang","neighbor":"shifted neighbor"}[name]
    n,c,left,table=LIB["source_shape"](table_name,m)
    moves=P["PATH"]["orient"](moves,c,"L" if left else "R")
    rows=[(width-int(v and role=="unit"),g,role) for width,g,role in table]
    visits=P["PATH"]["frame"](rows,moves)
    u=visits[c][0]
    U,R,_,_=visits[-1]
    end_lows={l+g for l,r,g,role in visits if role=="late"}
    tips={}
    for i,(l,r,g,role) in enumerate(visits):
        if role in ("early","late"):
            continue
        lo,hi=l+g,r-g
        if role=="opening":
            tips[i]=lo if moves[0]=="L" else hi
        elif role=="unit":
            tips[i]=((l-1 if moves[i-1]=="L" else r+1) if v else
                     (l+1 if moves[i]=="L" else r-1))
        elif name=="O":
            if role=="K":
                tips[i]=lo if lo>U else hi
            else:
                tips[i]=lo
        elif name=="Bang":
            if role in ("K","J"):
                tips[i]=lo
            elif role=="B" and hi==R-visits[-1][2] and moves[-1]=="L":
                tips[i]=lo
            else:
                tips[i]=hi
        else:
            tips[i]=lo if ((role=="B" and b) or (role=="K" and k)) else hi
    fixed=set(tips.values())
    if name=="O":
        K=tips[1]
        if U>=4*m-1 or u in (1,2) or (K==visits[1][1]-visits[1][2] and
                                       not (visits[c+1][1]<K<visits[c][1])):
            return None
    elif name=="Bang":
        if len(fixed)!=len(tips) or tips[1]>=R:
            return None
    else:
        first=visits[c+1][0]
        extra=moves[c+1]=="L"
        def blocked(x):
            return x<=u or (first<=x<=U and not (extra and x==first+1)) or x>=R
        if len(fixed)!=len(tips) or any(blocked(tips[h]) or tips[h] in end_lows for h in (1,c+1)):
            return None
    for i,(l,r,g,role) in enumerate(visits):
        if role=="late":
            tips[i]=r-g if name=="O" else l+g
        elif role=="early":
            lo,hi=l+g,r-g
            if name=="O":
                use_low=lo>U and lo!=tips[1]
                use_high=hi>visits[c+1][1] and hi!=tips[1]
            elif name=="Bang":
                use_low=lo<=u+2*m-5 or (U<lo<min(end_lows) and lo not in fixed)
                use_high=hi<visits[-2][1] and hi!=R and hi not in fixed
            else:
                use_low=not blocked(lo) and lo not in fixed and lo not in end_lows
                use_high=not blocked(hi) and hi not in fixed
            if not (use_low or use_high):
                return None
            tips[i]=lo if use_low else hi
    result=[(l,r,tips[i]) for i,(l,r,g,role) in enumerate(visits)]
    if moves[0]=="L":
        result=[tuple(3*n+1-x for x in block) for block in result]
    P["audit"](result,w)
    return result


def verify_small(n):
    tables=list(P["pair_tables"](n).values())
    if n==7:
        tiny=run_path(str(HERE.parent/"density"/"degree-six-two"/"pairings.py"))["tiny"]
        tables=[[(w,g,"row") for w,g in tbl] for tbl in islice(tiny(n),50)]
    count=0
    for params in ordinary["profiles"](n):
        w=ordinary["word"](params)
        for table,moves in product(tables,(w,w[::-1])):
            for turn,_ in P["schedules"](n,table,0):
                graph=P["construct"](n,moves,table,turn)
                if graph is not None:
                    P["audit"](graph,w)
                    break
            else:
                continue
            break
        else:
            raise ValueError("no small graph",n,params)
        count+=1
    return count


def compare(m,params):
    w=ordinary["word"](params)
    mid=w[2*m-3:2*m+1]
    totals=Counter()
    for rev in (0,1):
        specs=[(rev,name,v,0,0) for v in (0,1) for name in ("O","Bang")]
        specs += [(rev,"direct",0,b,k) for b,k in product((0,1),repeat=2)]
        specs += [(rev,"neighbor",v,b,k) for v,b,k in product((0,1),repeat=3)]
        for recipe in specs:
            graph=check_one(m,w,recipe)
            solver,variables=solver_for(params[0]%2,params[-1]%2,mid,True,recipe)
            solver.add(*(v==x for v,x in zip(variables,(m,*params))))
            state=solver.check()
            if state!=(z3.unsat if graph else z3.sat):
                raise ValueError("literal/symbolic disagreement",m,params,recipe,state,bool(graph))
            totals["labeled" if graph else "rejected"]+=1
    if not totals["labeled"]:
        raise ValueError("no successful recipe",m,params)
    return totals


if __name__=="__main__":
    for m in range(1,8):
        print("small",4*m-1,verify_small(4*m-1),flush=True)
    rng=Random(102133)
    cases=[(29,(0,56,38,3,17)),(23,(0,44,8,4,34)),(21,(0,40,24,6,12))]
    for m in (8,16,43,109):
        N=4*m-2
        for _ in range(6):
            while True:
                i,j,k,l=sorted(rng.sample(range(N-2),4))
                q=2*((k-j)//2)
                trial=(i,2+j-i,q,2+l-k,N-l-4+(k-j-q))
                if trial[-1]>=max(1,i):
                    break
            cases.append((m,trial))
    result=Counter()
    for m,params in cases:
        result.update(compare(m,params))
    print("individual recipes",dict(result))
