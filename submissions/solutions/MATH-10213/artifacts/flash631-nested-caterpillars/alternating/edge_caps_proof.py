"""Unbounded integer checks for the two parity-dependent terminal caps."""
from itertools import combinations
from z3 import And, If, Ints, Or, SolverFor, unsat


def new_marks(s,p,odd):
    if odd:
        return (2*s-p+2,4*s-p+1,7*s-p+2,7*s-p+1,7*s-p-1,s-p+1)
    return (4*s-p+1,10*s-p-1,2*s-p+1,4*s-p,8*s-p+3,8*s-p-2,8*s-p-1,3*s-p-1)


def prove(odd):
    s,p,i,j,h=Ints("s p i j h")
    depth=1 if odd else 2
    fresh=new_marks(s,p,odd)
    top=12*s-2
    u=s-p
    dmax=2*s-3-depth
    lowmax=4*s-p-2
    highmin=10*s-p+depth-1
    def D(t):
        return 3*s-p+(t+1)/2+4*s-1-2*t-If(t>=s,2,0)
    def intersects_outline(x):
        return Or(And(0<=x,x<=u),And(3*s-p+1<=x,x<=lowmax),And(highmin<=x,x<=top))
    A=8*s-1;H=7*s-p
    def old(x,t):
        return Or(intersects_outline(x),x==A,x==H,And(1<=t,t<=dmax,x==D(t)))
    def blocked(x,t):
        return Or(old(x,t),*(x==v for v in fresh))
    def check(msg,claim):
        solver=SolverFor("QF_LIA")
        solver.add(s>=7,1<=p,p<=s,p%2==int(odd),p>=1 if odd else p>=6,claim)
        result=solver.check()
        if result!=unsat:raise AssertionError((msg,result,solver.model()))
    check("old privates",Or(intersects_outline(A),intersects_outline(H),A==H,
                            And(1<=j,j<=dmax,Or(intersects_outline(D(j)),D(j)==A,D(j)==H,D(j)<0,D(j)>top))))
    check("distinct D",And(1<=i,i<j,j<=dmax,D(i)<=D(j)))
    check("cap distinct",Or(*(x==y for x,y in combinations(fresh,2))))
    for x in fresh:check("cap free",Or(x<0,x>top,old(x,j)))
    l=If(i<2*p-1,0,(i-2*p+2)/2)
    low=l+4*s-2-2*i;high=l+8*s-1+i
    check("both B options blocked",And(1<=i,i<=2*s-2,blocked(low,j),blocked(high,h)))
    return 4+len(fresh)


if __name__=="__main__":
    for odd in (True,False):
        print("odd" if odd else "even",prove(odd),"UNSAT",flush=True)
