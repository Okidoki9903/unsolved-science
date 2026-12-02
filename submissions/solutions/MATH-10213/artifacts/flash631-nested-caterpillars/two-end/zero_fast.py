"""The original Skolem pairing with at most two late private switches."""

from pathlib import Path
from runpy import run_path
import sys
import z3

HERE=Path(__file__).resolve().parent
ORD=run_path(str(HERE/"ordinary_symbolic.py"))
count=ORD["count"]


def bad(m,a,b,rev,flow,i,j,h):
    flow=bool(flow)
    n=4*m
    raw=lambda i:count(i,n,a,b,rev)
    stays=raw(2*m+1)>raw(2*m)
    p=lambda k:z3.If(stays,raw(k),k-raw(k))
    last_left=p(n-1)>p(n-2)
    u=p(2*m)
    pre_l=p(n-2)+2*m
    pre_r=pre_l+6*m+2
    z_l=pre_l+z3.If(last_left,m+1,0)
    z_r=pre_r-z3.If(last_left,0,m+1)
    z_tip=z3.If(last_left,z_r-1,z_l+1)
    f_tip=u+(4*m if flow else 8*m+1)
    h_tip=u+6*m+1

    def late(k):
        left=p(2*m+1+k)+2*m
        gap=4*m-1-2*k-z3.If(k>=m,2,0)
        width=8*m-1-k
        lo,hi=left+gap,left+width-gap
        switch=z3.Or(z3.And(last_left,lo==z_l),z3.And(flow,lo==f_tip))
        return z3.And(1<=k,k<=2*m-3,switch),hi

    moved,high=late(j)
    other,other_high=late(h)
    fixed_bad=z3.If(flow,f_tip==z_l,f_tip==z_r)
    late_bad=z3.And(moved,z3.Or(high==z_r,high==f_tip))
    early_low=p(i)+4*m-2*i
    early_high=p(i)+8*m+i
    early_bad=z3.And(0<=i,i<2*m,early_low>u+2*m,
                     z3.Or(early_high>=pre_r,early_high==z_r,
                           early_high==f_tip,early_high==h_tip,early_high==z_tip,
                           z3.And(other,early_high==other_high)))
    return z3.Or(fixed_bad,late_bad,early_bad)


def davies_bad(m,a,b,rev,i,j,h):
    # In this branch both ends start with L and the central R is isolated.
    n=4*m
    p=lambda k:count(k,n,a,b,rev)
    v=p(2*m)+1

    def issued(k):
        L=p(k)+1
        early=z3.And(1<=k,k<2*m,k!=m)
        g=4*m-1-2*k+z3.If(k>m,1,0)
        high=8*m+k+L-z3.If(k>m,1,0)
        return z3.And(early,L+g>v+2*m-2),high

    first,old_high=issued(i)
    again,next_high=issued(h)
    I=z3.If(j>=m,1,0)
    L=p(2*m+1+j)+2*m-1+z3.If(j>=m,p(3*m+1)-p(3*m),0)
    late_low=L+4*m-2*j-I
    late_high=L+4*m+j
    return z3.And(first,old_high==v+8*m-1,
                  1<=j,j<=2*m-2,late_low==v+4*m-1,
                  again,next_high==late_high)


def main():
    m,a,b=z3.Ints("m a b")
    parities=((1,1),) if "--odd" in sys.argv else ((0,0),(0,1),(1,0),(1,1))
    repeat=run_path(str(HERE/"repeat_exact.py"))
    for pa,pb in parities:
        solver=z3.SolverFor("QF_LIA")
        solver.set(threads=1,timeout=13000)
        solver.add(m>=6,2<=a,a<=b,b<=2*m-1,a+b<=4*m-1,a%2==pa,b%2==pb)
        if pa==pb==1:
            solver.add(a+b<2*m,b<2*m-(4*m)/3+5)
            for rev in (0,1):
                solver.add(repeat["bad"](m,a,b,rev,z3.Int(f"oi{rev}"),z3.Int(f"oj{rev}")))
                i,j,h=z3.Ints(f"di{rev} dj{rev} dh{rev}")
                solver.add(davies_bad(m,a,b,rev,i,j,h))
        for rev in (0,1):
            for variant in (0,1):
                i,j,h=z3.Ints(f"i{rev}_{variant} j{rev}_{variant} h{rev}_{variant}")
                solver.add(bad(m,a,b,rev,variant,i,j,h),
                           ORD["skolem0_bad"](m,a,b,rev,variant,z3.Int(f"alt{rev}_{variant}")))
        r=solver.check()
        print(pa,pb,r,[solver.model()[x].as_long() for x in (m,a,b)] if r==z3.sat
              else solver.reason_unknown() if r==z3.unknown else "",flush=True)


if __name__=="__main__":
    main()
