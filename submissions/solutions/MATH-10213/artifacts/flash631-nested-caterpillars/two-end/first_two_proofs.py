"""Verified residue 1 and residue 2 terminal fan recipes."""

from collections import Counter
from pathlib import Path
from random import Random
from runpy import run_path

import z3

HERE=Path(__file__).resolve().parent
ORD=run_path(str(HERE/"ordinary_symbolic.py"))
TWO=run_path(str(HERE/"hooked_two_symbolic.py"))
P=ORD["P"]


def prove_applies(n):
    m,a,b=z3.Ints("m a b")
    for pa,pb in ((0,0),(0,1),(1,0),(1,1)) if n==1 else ((0,1),(1,0)):
        solver=z3.SolverFor("QF_LIA")
        solver.set(threads=1,timeout=18000)
        solver.add(m>=(2 if n==1 else 6),2<=a,a<=b,a+b<=4*m+n-1,a%2==pa,b%2==pb)
        for rev in (0,1):
            for turn in (0,1):
                if n==1:
                    i=z3.Int(f"i_{rev}_{turn}")
                    solver.add(ORD["bang1_bad"](m,a,b,rev,turn,i))
                else:
                    for table in ("O","H0"):
                        i=z3.Int(f"i_{rev}_{turn}_{table}")
                        solver.add(TWO["bad"](m,a,b,rev,turn,i,table))
        if solver.check()!=z3.unsat:
            raise RuntimeError(n,pa,pb,solver.reason_unknown())
        print("UNSAT",n,pa,pb,flush=True)


def l_frame(n,moves,name,unit,turn,norm,macro):
    rows=P["pair_tables"](n)[name]
    w=P["PATH"]["orient"](moves,macro,norm)
    if turn:
        rows=[(width-(i==unit),gap,tag) for i,(width,gap,tag) in enumerate(rows)]
    return w,P["PATH"]["frame"](rows,w)


def literal_bang(m, moves, turn):
    n=4*m+1
    u=m
    w,visits=l_frame(n,moves,"reverse Bang",u,turn,"L",2*m)
    left_late=visits[2*m+1][0]
    end_right=visits[-1][1]
    labels=[]
    for i,(l,r,g,kind) in enumerate(visits):
        if kind=="early":
            tip=l+g if l+g<=left_late-2 else r-g
            if tip==r-g and tip>=end_right:
                return None
        elif kind=="unit":
            tip=(l-1 if w[i-1]=="L" else r+1) if turn else (l+1 if w[i]=="L" else r-1)
        elif kind=="large":
            tip=r-g
        else:
            tip=l+g
        labels.append((l,r,tip))
    P["audit"](labels,w)
    return labels


def literal_hook(m,moves,name,turn):
    n=4*m+2
    is_o=name=="O"
    unit=m if is_o else m-1
    macro=2*m+1 if is_o else 2*m
    w,visits=l_frame(n,moves,name,unit,turn,"R",macro)
    e=visits[macro][0]
    last_left=visits[-1][0]
    right_shelf=visits[macro+1][1]
    f=e+4*m+1
    elo=visits[2*m][0]
    if is_o:
        e_private=elo+2*m+1 if w[2*m]=="L" else right_shelf+1
        a_private=4*m+2
        if a_private<=last_left or a_private in (f,e_private):
            a_private=8*m+5
            if not right_shelf<a_private<visits[macro][1] or a_private==e_private:
                return None
        if e_private<=last_left:
            return None
        setup={0:a_private,2*m:e_private,macro:f}
    else:
        a_private=2*m+3 if last_left<=2*m+2 else 10*m+4
        if a_private==10*m+4 and not right_shelf<a_private<visits[macro][1]:
            return None
        setup={0:a_private,macro:f}
    record=[]
    for i,(l,r,g,kind) in enumerate(visits):
        if i in setup:
            tip=setup[i]
        elif i==unit:
            tip=(l-1 if w[i-1]=="L" else r+1) if turn else (l+1 if w[i]=="L" else r-1)
        elif i>macro:
            tip=r-g
        else:
            tip=l+g
            if tip<=last_left or tip in setup.values():
                tip=r-g
                if tip<=right_shelf or tip in setup.values():
                    return None
        record.append((l,r,tip))
    if w[0]=="L":
        record=[tuple(3*n+1-x for x in row) for row in record]
    P["audit"](record,w)
    return record


def controls():
    rng=Random(78317)
    counts=Counter()
    for residue in (1,2):
        for m in (*range(2 if residue==1 else 6,17),25,104,251):
            n=4*m+residue
            orders=[(a,b) for a in range(2,(n-1)//2+1) for b in range(a,n-a)
                    if residue==1 or (a-b)%2]
            if m>17:
                orders=rng.sample(orders,64)
            for a,b in orders:
                w=P["word"](n,a,b)
                for v,turn in ((w,0),(w[::-1],0),(w,1),(w[::-1],1)):
                    if residue==1:
                        found=literal_bang(m,v,turn)
                    else:
                        found=literal_hook(m,v,"O",turn) or literal_hook(m,v,"H0",turn)
                    if found:
                        break
                else:
                    raise ValueError("failed proved integer recipe",n,a,b)
                counts[residue,turn]+=1
    print("literal controls by (residue, unit turn)",dict(counts),flush=True)


if __name__=="__main__":
    prove_applies(1)
    prove_applies(2)
    controls()
