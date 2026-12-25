"""Literal audit of the frozen endpoint and private-label formulas."""

from collections import Counter
from pathlib import Path
from random import Random
from runpy import run_path

import z3

HERE=Path(__file__).resolve().parent
LIB=run_path(str(HERE/"general_symbolic.py"))
P=run_path(str(HERE/"portfolio.py"))


def as_int(x):
    return x if isinstance(x,int) else z3.simplify(x).as_long()


def source_shape(name,m):
    name_map={"reverse":"reverse Skolem","original":"Skolem"}
    n0,center,left,pieces=LIB["shapes"](m,name)
    table=[]
    for lo,hi,role,w,dw,g,dg in pieces:
        if len(table)!=lo:
            raise ValueError("missing or duplicate row index",name,m,lo)
        table.extend((w-dw*(i-lo),g-dg*(i-lo),role) for i in range(lo,hi+1))
    reference=P["pair_tables"](n0)[name_map.get(name,name)]
    if [(w,g) for w,g,_ in table] != [(w,g) for w,g,_ in reference]:
        raise ValueError("symbolic table does not match named pairing",name,m)
    return n0,center,left,table


def literal(m,a,b,recipe,check_symbol=False):
    name,rev,turn,side,mode=recipe
    n,center,left,table=source_shape(name,m)
    w=P["word"](n,a,b)
    if rev:
        w=w[::-1]
    w=P["PATH"]["orient"](w,center,"L" if left else "R")
    visits=P["PATH"]["frame"]([(W-int(turn and role=="unit"),g,role) for W,g,role in table],w)
    final_r=visits[-1][1]
    U=visits[-1][0]
    maximum=3*n+(n%4>=2)
    hole=(1 if w[0]=="L" else maximum-1) if n%4>=2 else -1
    used={v for l,r,_,_ in visits for v in (l,r)}
    if hole in used:
        return None
    used.add(hole)
    fixed=[]
    for i,(l,r,g,role) in enumerate(visits):
        low,high=l+g,r-g
        if role in ("early","late"):
            continue
        if role=="unit":
            tip=(l-1 if w[i-1]=="L" else r+1) if turn else (l+1 if w[i]=="L" else r-1)
        elif role=="opening":
            tip=g if w[0]=="L" else maximum-g
        elif name=="reverse" and role=="H":
            tip=low if w[i]=="L" else high
        elif name=="shifted O":
            tip=(low if low>U else high) if role=="K" else high if role=="A" and mode&1 else low
        elif name=="shifted Bang":
            if role=="Z":
                tip=low if mode&1 else high
            elif role=="B":
                tip=low if mode&8 or (high==final_r-visits[-1][2] and w[-1]=="L" and not mode&1) else high
            elif role in ("K","J") or (role=="H" and mode&4) or (role=="F" and mode&2):
                tip=low
            else:
                tip=high
        elif role=="Z":
            tip=low if (w[i-1]=="R")!=bool(mode&1) else high
        elif (role=="F" and mode&2) or (role=="K" and mode&4):
            tip=low
        else:
            tip=high
        fixed.append((i,tip))
    if check_symbol:
        symbol=LIB["Frame"](z3.IntVal(m),z3.IntVal(a),z3.IntVal(b),name,rev,turn)
        if [tip for _,tip in fixed]!=[as_int(x) for x in symbol.reserved(turn,mode)]:
            raise ValueError("symbolic special marks mismatch",m,a,b,recipe)
        for i in (0,1,center,center+1,n-2,n-1):
            if tuple(map(as_int,symbol.row(i)))!=visits[i][:3]:
                raise ValueError("symbolic interval geometry mismatch",m,a,b,recipe,i)
        literal_rails={v for l,r,_,_ in visits for v in (l,r)}|{hole}
        modelled_rails={as_int(symbol.hole)}
        for lo,ll,rr,hi in symbol.rails:
            modelled_rails.update(range(as_int(lo),as_int(ll)+1))
            modelled_rails.update(range(as_int(rr),as_int(hi)+1))
        if modelled_rails!=literal_rails:
            raise ValueError("symbolic endpoint sets mismatch",m,a,b,recipe)
    assigned=dict(fixed)
    for i,(l,r,g,role) in enumerate(visits):
        if role=="late":
            assigned[i]=l+g if side else r-g
    if len(set(assigned.values()))!=len(assigned) or any(x in used or x<0 or x>maximum for x in assigned.values()):
        return None
    used.update(assigned.values())
    early=[]
    for i,(l,r,g,role) in enumerate(visits):
        if role!="early":
            continue
        early.extend((l+g,r-g))
        tip=l+g if l+g not in used else r-g
        if tip in used:
            return None
        assigned[i]=tip
    if len(set(early))!=len(early):
        raise ValueError("ordinary early streams are not disjoint",m,a,b,recipe)
    graph=[(l,r,assigned[i]) for i,(l,r,_,_) in enumerate(visits)]
    if n%4>=2 and w[0]=="L":
        graph=[tuple(maximum-x for x in row) for row in graph]
    P["audit"](graph,w)
    return graph


def audit_formulas():
    for name in ("reverse","original","Davies","shifted O","shifted Bang","shifted neighbor","direct O"):
        for m in (8,9,22,61):
            source_shape(name,m)
        for m,a,b in ((8,3,6),(9,4,8),(8,2,22)):
            for rev in (0,1):
                literal(m,a,b,(name,rev,0,(name!="shifted O"),0),True)
    print("28 exact formula inventories and 42 endpoint/rail/special-mark models agree",flush=True)


def third_controls():
    rng=Random(24676)
    choices=list(LIB["tried"](3))
    choices += [(name,rev,turn,side,mode)
                for name,side,mode in (("shifted Bang",True,1),("shifted O",False,1),("shifted O",True,1),
                                       ("shifted Bang",True,12),("shifted Bang",True,14),("shifted neighbor",True,6))
                for rev in (0,1) for turn in (0,1)]
    tally=Counter()
    for s in (*range(8,16),33,103,205):
        n=4*s-1
        if s<=15:
            instances=[(a,b) for a in range(2,(n-1)//2+1) for b in range(a,n-a)]
        else:
            instances=[]
            for _ in range(80):
                a=rng.randrange(2,(n-1)//2+1)
                instances.append((a,rng.randrange(a,n-a)))
        for a,b in instances:
            for item in choices:
                if literal(s,a,b,item) is not None:
                    tally[item[0]]+=1
                    break
            else:
                raise ValueError("a proved third-residue shape was not constructed",s,a,b)
    print("third-residue literal geometries",sum(tally.values()),dict(tally),flush=True)


if __name__=="__main__":
    audit_formulas()
    third_controls()
