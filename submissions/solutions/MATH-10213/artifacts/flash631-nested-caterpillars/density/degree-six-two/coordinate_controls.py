"""Compare tied rail formulas to literal tables, then replay the donor proof."""
from itertools import accumulate
from pathlib import Path
from random import Random
from runpy import run_path
import z3

HERE=Path(__file__).resolve().parent
T=run_path(str(HERE/"transport.py"))
R=run_path(str(HERE/"pairings.py"))
PATH=R["SINGLE"]["TABLE"]["base"]


def numeric_coordinates():
    rng=Random(642012)
    cases=0
    for m in (22,34,61):
        c,k=2*m,(2*m-1)//3
        for family,high in (("O",False),("O",True)):
            for turn in (False,True):
                for agree in (False,True):
                    for p in (k-7,k+5,m-5,m-2,m,m+1):
                        raw=[rng.choice("LR") for _ in range(4*m+1)]
                        raw[c-1:c+3]="RLRR" if agree else "LRLR"
                        raw[p:p+2]="LL" if high else "RR"
                        original="".join(raw)
                        reduced=original[:p]+original[p+1:]
                        z=rng.randint(m//2,3*m//2)
                        rows,unit,cap=R["table"](m,family,turn,z+(family=="O"))
                        frame=PATH["frame"]([(*row,None) for row in rows],reduced)
                        F=T["Frame"](high)
                        u=frame[c+(family=="O")][0]
                        observed=[(F.u,u),
                                  (F.front_left(F.p),frame[p][0]),
                                  (F.hub_width(),rows[p][0])]
                        width,gap=cap
                        if high:
                            anchor=frame[p][1]-u
                            tips=anchor-width,anchor-gap
                        else:
                            anchor=frame[p][0]-u
                            tips=anchor+(gap if family=="H" else width-gap),anchor+width
                        observed.extend(zip(F.graft(),tips,strict=True))
                        early=next(i for i in (p-1,p,p+1) if i!=unit)
                        l,r,g,_=frame[early]
                        observed.extend(zip(F.early(early),(l+g-u,r-g-u),strict=True))
                        for late in (0,z-1,z+1,2*m-1):
                            i=c+2+late-(late>z)
                            l,r,g,_=frame[i]
                            observed.extend(zip(F.late(late),(l-u,r-u,l+g-u,r-g-u),strict=True))
                        binding=list(zip((F.m,F.k,F.p,F.z,F.turn,F.agreed),
                            (z3.IntVal(m),z3.IntVal(k),z3.IntVal(p),z3.IntVal(z),
                             z3.BoolVal(turn),z3.BoolVal(agree)),strict=True))
                        q=(0,*accumulate(ch=="L" for ch in original))
                        for index,val in F.qs.values():
                            key=z3.simplify(z3.substitute(index,*binding)).as_long()
                            binding.append((val,z3.IntVal(q[key])))
                        for calc,target in observed:
                            value=z3.simplify(z3.substitute(calc,*binding)).as_long()
                            if value!=target:
                                raise ValueError(family,high,m,p,z,turn,agree,calc,value,target)
                            cases+=1
    return cases
