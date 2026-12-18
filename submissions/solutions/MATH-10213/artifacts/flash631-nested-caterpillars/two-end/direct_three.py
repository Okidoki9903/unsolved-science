"""A short terminal-rotation test for the direct hooked O'Keefe frame."""

from itertools import combinations
from pathlib import Path
from runpy import run_path
import sys
import z3

HERE=Path(__file__).resolve().parent
SHORT=run_path(str(HERE/"hooked_three_fast.py"))


def bad(s,a,b,reverse,flow,i,j,h,hlow=False):
    flow=bool(flow)
    n,c,p,bit=SHORT["traits"](s,a,b,reverse,True)
    f=bit(0)
    u=p(c)+f
    last_left=bit(n-2)==1
    pre_l=p(n-2)+f+2*s-1
    pre_r=pre_l+6*s+1
    z_l=pre_l+z3.If(last_left,s+1,0)
    z_r=pre_r-z3.If(last_left,0,s+1)
    z_tip=z3.If(last_left,z_r-1,z_l+1)
    a_tip=8*s-1
    h_tip=u+(4*s-2 if hlow else 6*s)
    f_tip=u+(4*s-1 if flow else 8*s-1)

    def late(k):
        l=p(2*s+k)+f+2*s-1
        width=8*s-2-k
        gap=4*s-1-2*k-z3.If(k>=s,2,0)
        lo,hi=l+gap,l+width-gap
        change=z3.Or(z3.And(last_left,lo==z_l),z3.And(flow,lo==f_tip),z3.And(hlow,lo==h_tip))
        return z3.And(1<=k,k<=2*s-3,change),hi

    moved,high=late(j)
    other,other_high=late(h)
    fixed_bad=z3.Or(z3.If(flow,f_tip==z_l,f_tip==z_r),
                    a_tip==z_r,a_tip==z_tip,h_tip==z_l,h_tip==z_r,h_tip==z_tip,
                    *[x==y for x,y in combinations((a_tip,h_tip,f_tip),2)])
    late_bad=z3.And(moved,z3.Or(high==z_r,high==z_tip,high==f_tip,high==a_tip,high==h_tip))
    l=p(i)+f
    early_low=l+4*s-2-2*i
    early_high=l+8*s-1+i
    early_bad=z3.And(1<=i,i<=2*s-2,early_low>u+2*s-1,
                     z3.Or(early_high>=pre_r,early_high==z_r,early_high==z_tip,
                           early_high==h_tip,early_high==f_tip,
                           z3.And(other,early_high==other_high)))
    return z3.Or(fixed_bad,late_bad,early_bad)


def main():
    s,a,b=z3.Ints("s a b")
    partitions=((0,1),(1,0)) if "--equal" not in sys.argv else ((0,0),(1,1))
    for pa,pb in partitions:
        solver=z3.SolverFor("QF_LIA")
        solver.set(threads=1,timeout=18000)
        start=int(sys.argv[sys.argv.index('--min')+1]) if '--min' in sys.argv else 8
        solver.add(s>=start,2<=a,a<=b,b<=2*s-1,a+b<=4*s-2,a%2==pa,b%2==pb)
        for rev in (0,1):
            for variant in (0,1):
                for hlow in (False,True):
                    i,j,h=z3.Ints(f"i{rev}_{variant}_{hlow} j{rev}_{variant}_{hlow} h{rev}_{variant}_{hlow}")
                    solver.add(bad(s,a,b,rev,variant,i,j,h,hlow))
                for name in ("okeefe_bad","bang_bad"):
                    i=z3.Int(f"i_{rev}_{variant}_{name}")
                    solver.add(SHORT[name](s,a,b,rev,variant,i))
        answer=solver.check()
        print(pa,pb,answer,[solver.model()[x].as_long() for x in (s,a,b)] if answer==z3.sat
              else solver.reason_unknown() if answer==z3.unknown else "",flush=True)


if __name__=="__main__":
    main()
