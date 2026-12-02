"""Short exact tests using the two complementary hooked pairing rules."""

from pathlib import Path
from runpy import run_path
from itertools import combinations
import z3

HERE=Path(__file__).resolve().parent
count=run_path(str(HERE/"ordinary_symbolic.py"))["count"]


def traits(s,a,b,reverse,want_left):
    n=4*s-1
    center=2*s-1
    raw=lambda i:count(i,n,a,b,reverse)
    same=raw(center+1)-raw(center)==int(want_left)
    p=lambda i:z3.If(same,raw(i),i-raw(i))
    bit=lambda i:p(i+1)-p(i)
    return n,center,p,bit


def okeefe_bad(s,a,b,rev,turn,i):
    n,c,p,bit=traits(s,a,b,rev,False)
    f=bit(0)
    gamma=bit(s-turn)
    v=p(c)+f+gamma+bit(c-1)
    U=p(n-1)+f+gamma+bit(c-1)
    top_late=v+8*s-2
    k_low=2*s-1+2*f
    k=z3.If(k_low>U,k_low,10*s-3+2*f)
    L=p(i)+f+z3.If(i>s,gamma,0)
    g=4*s-1-2*i
    w=12*s-3-i-z3.If(i>s,1,0)
    early=z3.And(2<=i,i<=2*s-2,i!=s)
    high=L+w-g
    special=z3.Or(U>=4*s-1,v==1,v==2,
                  z3.And(k_low<=U,z3.Or(k<=top_late,k>=v+10*s-4)))
    return z3.Or(special,
                 z3.And(early,z3.Or(L+g<=U,L+g==k),
                        z3.Or(high<=top_late,high==k)))


def bang_bad(s,a,b,rev,turn,i):
    n,c,p,bit=traits(s,a,b,rev,True)
    f=bit(0)
    gamma=bit(s-turn)
    v=p(c)+2*f+gamma
    z=bit(n-2)
    special_right=v+6*s+1
    b1=8*s-1+3*f
    last_right=8*s+p(n-1)-2*(1-f)-(1-gamma)-(1-bit(c+1))-2*(1-z)
    last_high=last_right-(2*s-3)
    flip=z3.And(b1==last_high,z==1)
    marks=[v+6*s-bit(c-1),special_right,v+6*s-5,
           v+6*s-6+2*bit(c+1),last_high,z3.If(flip,4*s-4+3*f,b1)]
    fixed=z3.Or(z3.And(z3.Not(flip),b1>=last_right),
                *[u==w for u,w in combinations(marks,2)])
    L=p(i)+2*f+z3.If(i>s,gamma,0)
    g=4*s-3-2*i
    W=12*s-4-i-z3.If(i>s,1,0)
    high=L+W-g
    early=z3.And(2<=i,i<=2*s-3,i!=s)
    failure=z3.And(early,L+g>v+2*s-5,z3.Or(high>=last_right,*[high==x for x in marks]))
    return z3.Or(fixed,failure)


def main():
    s,a,b=z3.Ints("s a b")
    bounds=[b<=s, z3.And(s<b,b<=2*s-2), b>=2*s-1]
    for parity in (0,1):
        for j,region in enumerate(bounds):
            if parity==0 and j<2:
                continue
            solver=z3.SolverFor("QF_LIA")
            solver.set(threads=1,timeout=12000)
            solver.add(s>=8,2<=a,a<=b,a+b<=4*s-2,a%2==parity,b%2==parity,region)
            for rev in (0,1):
                for turn in (0,1):
                    for fun in (okeefe_bad,bang_bad):
                        i=z3.Int(f"i_{rev}_{turn}_{fun.__name__}")
                        solver.add(fun(s,a,b,rev,turn,i))
            r=solver.check()
            if r!=z3.unsat:
                raise RuntimeError(parity,j,r,solver.reason_unknown())
            print(parity,j,r,
                  [solver.model()[x].as_long() for x in (s,a,b)] if r==z3.sat
                  else solver.reason_unknown() if r==z3.unknown else "",flush=True)


if __name__=="__main__":
    main()
