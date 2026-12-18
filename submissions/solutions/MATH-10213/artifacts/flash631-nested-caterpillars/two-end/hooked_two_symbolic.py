"""Exact bad conditions for the standard two order-4m+2 pairings."""

from pathlib import Path
from runpy import run_path
import z3

HERE=Path(__file__).resolve().parent
ORD=run_path(str(HERE/"ordinary_symbolic.py"))
count=ORD["count"]


def bad(m,a,b,rev,turn,i,table):
    n=4*m+2
    unit=m if table=="O" else m-1
    center=2*m+1 if table=="O" else 2*m
    raw=lambda h:count(h,n,a,b,rev)
    now_r=raw(center+1)==raw(center)
    p=lambda h:z3.If(now_r,raw(h),h-raw(h))
    f=p(1)
    gamma=p(unit+1-turn)-p(unit-turn)
    def left(h):
        return p(h)+z3.If(h>0,f,0)+z3.If(h>unit,gamma,0)
    u=left(n-1)
    e=left(center)
    h=e+8*m+(3 if table=="O" else 5)
    f_private=e+4*m+1
    g=4*m+1-2*i
    w=12*m+6-i-z3.If(i>unit,1,0)
    high=left(i)+w-g
    early=z3.And(i>=1,i<=2*m-1,i!=unit)
    a_low=4*m+2 if table=="O" else 2*m+3
    a_high=8*m+5 if table=="O" else 10*m+4
    if table=="O":
        # The pre-macro E row is on index 2m.
        u_e=left(2*m)
        e_is_low=left(2*m+1)>u_e
        e_private=z3.If(e_is_low,u_e+2*m+1,h+1)
        a_is_low=z3.And(a_low>u,a_low!=f_private,a_low!=e_private)
        a_private=z3.If(a_is_low,a_low,a_high)
        special=z3.Or(z3.And(e_is_low,e_private<=u),
                      z3.And(z3.Not(a_is_low),
                             z3.Or(a_high<=h,a_high>=e+10*m+4,a_high==e_private)))
        early_bad=z3.And(early,z3.Or(left(i)+g<=u,left(i)+g==a_private,left(i)+g==e_private),
                        z3.Or(high<=h,high==a_private,high==e_private))
    else:
        a_is_low=a_low>u
        a_private=z3.If(a_is_low,a_low,a_high)
        special=z3.And(z3.Not(a_is_low),z3.Or(a_high<=h,a_high>=e+10*m+5))
        early_bad=z3.And(early,z3.Or(left(i)+g<=u,left(i)+g==a_private),
                        z3.Or(high<=h,high==a_private))
    return z3.Or(special,early_bad)


def main():
    m,a,b=z3.Ints("m a b")
    for ap,bp in ((0,1),(1,0)):
        solver=z3.SolverFor("QF_LIA")
        solver.set(threads=1,timeout=15000)
        solver.add(m>=6,2<=a,a<=b,a+b<=4*m+1,a%2==ap,b%2==bp)
        for rev in (0,1):
            for turn in (0,1):
                for table in ("O","H0"):
                    i=z3.Int(f"i_{rev}_{turn}_{table}")
                    solver.add(bad(m,a,b,rev,turn,i,table))
        r=solver.check()
        if r==z3.sat:
            sol=solver.model()
            print(ap,bp,r,[sol[x].as_long() for x in (m,a,b)],flush=True)
        else:
            print(ap,bp,r,solver.reason_unknown() if r==z3.unknown else "",flush=True)


if __name__=="__main__":
    main()
