"""Symbolic first pass for two end loads in the order-4m+1 Bang table."""

from pathlib import Path
from runpy import run_path
import z3

HERE=Path(__file__).resolve().parent
P=run_path(str(HERE/"portfolio.py"))
support=P["PATH"]


def first_count(i,n,a,b):
    middle=n-1-a-b
    return z3.If(i<=a,i,
                 z3.If(i<=a+middle,a+(i-a)/2,
                       a+middle/2+
                       z3.If(middle%2==1,i-a-middle,0)))


def count(i,n,a,b,reverse):
    if reverse:
        return first_count(n-1,n,a,b)-first_count(n-1-i,n,a,b)
    return first_count(i,n,a,b)


def bang1_bad(m,a,b,reverse,turn,i):
    n=4*m+1
    center=2*m
    linear=lambda h:count(h,n,a,b,reverse)
    already_l=linear(center+1)>linear(center)
    actual=lambda h:z3.If(already_l,linear(h),h-linear(h))
    bonus=actual(m+1-turn)-actual(m-turn)
    left=actual(i)+z3.If(i>m,bonus,0)
    u=actual(center)+bonus
    threshold=u+2*m-2
    gap=4*m-1-2*i
    width=12*m+3-i-z3.If(i>m,1,0)
    last_r=actual(n-1)+bonus+8*m+2
    return z3.And(0<=i,i<=2*m-2,i!=m,
                  left+gap>threshold,left+width-gap>=last_r)


def skolem0_bad(m,a,b,reverse,turn,i):
    n=4*m
    center=2*m-1
    linear=lambda h:count(h,n,a,b,reverse)
    already_l=linear(center+1)>linear(center)
    actual=lambda h:z3.If(already_l,linear(h),h-linear(h))
    unit=m-1
    bonus=actual(unit+1-turn)-actual(unit-turn)
    left=actual(i)+z3.If(i>unit,bonus,0)
    u=actual(center)+bonus
    theta=actual(center)-actual(center-1)
    threshold=u+2*m-2-theta
    gap=4*m-3-2*i
    width=12*m-i-z3.If(i>unit,1,0)
    high=left+width-gap
    last_r=actual(n-1)+bonus+8*m
    middle_high=u+8*m+2
    early_failure=z3.And(0<=i,i<=2*m-3,i!=unit,left+gap>threshold,
                         z3.Or(high>=last_r,z3.And(theta==0,high==middle_high)))
    return z3.Or(early_failure,z3.And(theta==0,middle_high>=last_r))


def literal(m,a,b):
    n=4*m+1
    w=P["word"](n,a,b)
    for backwards in (False,True):
        moves=w[::-1] if backwards else w
        test=support["ordinary"](m,1,moves)
        if test:
            try:support["audit"](test,moves)
            except ValueError:continue
            return True
    return False


def main():
    m,a,b=z3.Ints("m a b")
    residue=int(__import__('sys').argv[1]) if len(__import__('sys').argv)>1 else 1
    chosen=bang1_bad if residue else skolem0_bad
    for unit_modes in ((0,), (0,1)):
        fail=[]
        for rev in (0,1):
            for turn in unit_modes:
                i=z3.Int(f"i_{rev}_{turn}")
                fail.append(chosen(m,a,b,rev,turn,i))
        for a_parity,b_parity in ((0,0),(0,1),(1,0),(1,1)):
            s=z3.SolverFor("QF_LIA")
            s.set(threads=1, timeout=12000)
            s.add(m>=2,2<=a,a<=b,a+b<=4*m+residue-1,a%2==a_parity,b%2==b_parity,*fail)
            status=s.check()
            if status==z3.sat:
                model=s.model()
                values=[model[x].as_long() for x in (m,a,b)]
                print(unit_modes,a_parity,b_parity,status,values,"default graph",literal(*values) if residue else "not classified",flush=True)
            else:
                print(unit_modes,a_parity,b_parity,status,s.reason_unknown() if status==z3.unknown else "",flush=True)


if __name__=="__main__":
    main()
