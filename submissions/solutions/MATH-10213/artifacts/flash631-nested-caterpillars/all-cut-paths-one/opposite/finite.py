"""Exact minority-position residual for the one- or two-donor repair."""
from pathlib import Path
from runpy import run_path
from time import perf_counter
import json
import z3

HERE=Path(__file__).resolve().parent
R=run_path(str(HERE/"repair.py"))


def works(m,x,y):
    And,Or=z3.And,z3.Or
    u=m-1+len(x)
    output=[]
    for d in range(1,min(2,m-2)+1):
        previous=[]
        for z in range(d%2,min(2*m-2,m+d-1)+1,2):
            lo=d-1+2*z
            if z<1 or not u<lo<u+2*m-1:
                continue
            j=5*m//2-z
            free=And(*(5*m-2-2*i+sum(z3.If(a<i-(m-1),1,0) for a in x)!=lo
                       for i in (j-1,j) if m+1<=i<=2*m-2))
            if z<=m:
                first=And(free,*(a!=z for a in y))
            else:
                first=z3.BoolVal(False)
            if d==1:
                output.append(first)
            else:
                second=And(free,*(a!=z-1 for a in y))
                output.append(And(Or(*previous),second))
                previous.append(first)
    return Or(*output)


def residual(m,r):
    x=[z3.Int(f"x{i}") for i in range(r)]
    y=[z3.Int(f"y{i}") for i in range(r)]
    solver=z3.SolverFor("QF_LIA")
    solver.set(threads=1,timeout=20000)
    solver.add(*(z3.And(2<=a,a<m) for a in x))
    solver.add(*(z3.And(1<=b,b<m-1) for b in y))
    solver.add(*(a<b for q in (x,y) for a,b in zip(q,q[1:])))
    back=R["mirror"](m,x,y)
    solver.add(z3.Not(works(m,x,y)),z3.Not(works(m,*back)))
    # Keep one member of each mirror pair.
    orig=x+y
    twin=list(back[0]+back[1])
    solver.add(z3.Or(z3.And(*(a==b for a,b in zip(orig,twin))),
                    *(z3.And(*(orig[j]==twin[j] for j in range(i)),orig[i]<twin[i])
                      for i in range(len(orig)))))
    found=[]
    while True:
        ans=solver.check()
        if ans==z3.unsat:
            return found
        if ans!=z3.sat:
            raise RuntimeError(m,r,ans,solver.reason_unknown(),found)
        model=solver.model()
        X=tuple(model[a].as_long() for a in x)
        Y=tuple(model[b].as_long() for b in y)
        if R["donors"](m,X,Y) or R["donors"](m,*R["mirror"](m,X,Y)):
            raise ValueError("donor predicate mismatch",m,X,Y)
        found.append([list(X),list(Y)])
        solver.add(z3.Or(*(p!=v for p,v in zip(orig,X+Y))))


if __name__=="__main__":
    start=perf_counter()
    results={}
    for m in range(1,32):
        results[m]=sorted([profile for r in range(min(2,max(0,m-2))+1) for profile in residual(m,r)])
        print(m,len(results[m]),flush=True)
    (HERE/"donor-residual.json").write_text(json.dumps(results,indent=2)+"\n",encoding="utf-8")
    print("Total",sum(map(len,results.values())),"seconds",round(perf_counter()-start,3))
