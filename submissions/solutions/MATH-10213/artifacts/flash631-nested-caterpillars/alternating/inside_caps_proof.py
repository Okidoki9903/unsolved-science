"""Universal separation and coverage of the six single-joint tails."""
from itertools import combinations
from pathlib import Path
from runpy import run_path
from z3 import And,If,Int,Ints,Or,SolverFor,simplify,unsat

construct=run_path(str(Path(__file__).with_name("single_joint3.py")))


def branch(ap,rp):
    s,a,r=Ints("s a r")
    heavy=(ap+rp)%2==0
    first=(ap==0)==heavy
    def count(h):
        head=(a+int(first))/2
        return If(h<=a,(h+int(first))/2,If(h<a+r,head+(h-a if heavy else 0),
                 head+(r if heavy else 0)+h/2-(a+r)/2))+int(first)
    u=(a+int(first))/2+(r if heavy else 0)+s-1-(a+r)/2+int(first)
    p=s-u
    def bad(k,recipe):
        d=len(recipe)-2
        j=Int("j"+str(k));i=Int("i"+str(k))
        lowmax=4*s-p-1-(d+1)//2
        highmin=lowmax+6*s+1+d
        jj=2*s-3-d
        last=(lowmax,lowmax+4*s-3-2*jj,highmin)
        tail=construct["cap"](s,last,recipe)
        new=[simplify(v) for _,x,y in tail for v in (x,y)]
        def rail(x):
            return Or(And(0<=x,x<=u),And(3*s-p+1<=x,x<=lowmax),And(highmin<=x,x<=12*s-2))
        def D(j):
            return 7*s-p-1+(j+1)/2-2*j-If(j>=s,2,0)
        def fix(x,j):
            return Or(rail(x),x==8*s-1,x==7*s-p,And(1<=j,j<=jj,D(j)==x))
        l=count(i);x=l+4*s-2-2*i;y=l+8*s-1+i
        lowbad=Or(fix(x,j),*(x==v for v in new))
        highbad=Or(y>=highmin,*(y==v for v in new))
        return Or(*(v==w for v,w in combinations(new,2)),*(Or(v<0,v>12*s-2,fix(v,j)) for v in new),
                  And(1<=i,i<=2*s-2,highbad,lowbad))
    solver=SolverFor("QF_LIA")
    solver.add(s>=7,s%3==1,r>=2,a>=1,a+r<=2*s-1,a%2==ap,r%2==rp)
    if heavy:solver.add(3*(a+r)<=2*s-2)
    solver.add(*(simplify(bad(k,recipe)) for k,recipe in enumerate(construct["recipes"])))
    res=solver.check()
    if res!=unsat:raise AssertionError((ap,rp,res,solver.model()))
    print(ap,rp,res,flush=True)


if __name__=="__main__":
    for ap in (0,1):
        for rp in (0,1):branch(ap,rp)
