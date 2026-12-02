"""Check actual two-fan graphs and compare each symbolic failure to its recipe."""
from collections import Counter
from functools import lru_cache
from itertools import product
from pathlib import Path
from random import Random
from runpy import run_path
import z3 as z


root=Path(__file__).resolve().parent
end=root
two=run_path(str(end/"first_two_proofs.py"))
P=two["P"]
model=run_path(str(root/"arbitrary_two_symbolic.py"))["problem"]


def word(p,a,q,b,r):
    start=("RL" if p%2 else "LR")*((p+1)//2)
    return start[:p]+"L"*a+"RL"*(q//2)+"R"*b+("LR"*((r+1)//2))[:r]


def cases(m):
    N=4*m+1
    for p in range(N//2):
        for a in range(2,N-p):
            for q in range(0,N-p-a,2):
                for b in range(2,N-p-a-q+1):
                    r=N-p-a-q-b
                    if r>=max(1,p):
                        yield p,a,q,b,r


def small(n,w):
    if n==6:
        b0=[(19,3),(17,2),(14,5),(13,6),(12,4),(11,1)]
        if sorted(g for W,s in b0 for g in (s,W-s,W))!=[*range(1,18),19]:
            raise ValueError("invalid order-six pairing")
        tables=[[(W,g,"row") for W,g in b0]]
    else:
        tables=P["pair_tables"](n).values()
    for table in tables:
        for v in (w,w[::-1]):
            for t in [-1]+[j for j,(_,g,_) in enumerate(table) if g==1 and j>0]:
                graph=P["construct"](n,v,table,t)
                if graph is not None:
                    P["audit"](graph,w)
                    return
    raise ValueError(("no small graph",n,w))


@lru_cache(maxsize=36)
def region(pp,rp,middle,rev,name,turn):
    return model(pp,rp,middle,0,5000,recipe=(rev,name,turn),expose=True)


def compare(m,profile):
    p,a,q,b,r=profile
    w=word(*profile)
    middle=w[2*m-1:2*m+2]
    results=Counter()
    for rev,name,t in product((False,True),("O","H0"),(0,1)):
        trial=w[::-1] if rev else w
        graph=two["literal_hook"](m,trial,name,t)
        solver,vars_=region(p%2,r%2,middle,rev,name,t)
        solver.push()
        solver.add(*(var==v for var,v in zip(vars_,(m,*profile))))
        state=solver.check()
        solver.pop()
        if state!=(z.sat if graph is None else z.unsat):
            raise ValueError(("wrong rejection",m,profile,rev,name,t,str(state),graph is None))
        results["rejected" if graph is None else "labeled"]+=1
    if not results["labeled"]:
        raise ValueError("all recipes failed")
    return results


if __name__=="__main__":
    counts=[]
    for m in range(1,6):
        total=0
        for p in cases(m):
            small(4*m+2,word(*p))
            total+=1
        counts.append(total)
    if counts!=[1,38,215,700,1725]:raise ValueError(("finite coverage",counts))
    print("small",counts,flush=True)
    rng=Random(10213631)
    totals=Counter()
    for m in (6,12,31,89):
        for j in range(12):
            while True:
                p,a,q,b=sorted(rng.sample(range(4*m-3),4))
                row=(p,a-p+2,2*((q-a)//2),b-q+2,4*m+1-b-4+(q-a)%2)
                if row[-1]>=max(1,p):
                    break
            totals.update(compare(m,row))
    print("literal/symbolic",dict(totals))
