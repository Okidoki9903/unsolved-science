"""Pairing inventories shared by both finite checks."""
from itertools import islice
from pathlib import Path
from runpy import run_path

SINGLE=run_path(str(Path(__file__).resolve().parent.parent/"relocated_two.py"))


def raw(m,family):
    if family=="O":
        return [(w,g) for w,g,_ in SINGLE["source_rows"](m,"O")],m
    if family == "H0":
        pairs = [(8*m+5,2*m+3)]
        pairs += [(8*m+4-i,4*m+1-2*i) for i in range(1,m-1)]
        unit = m-1
        pairs += [(7*m+5,1)]
        pairs += [(8*m+3-i,4*m+1-2*i) for i in range(m,2*m)]
        pairs += [(6*m+3,4*m+1)]
        pairs += [(4*m+3-j,4*m+2-2*j) for j in range(2*m+1)]
        return [(4*m+2+q,g) for q,g in pairs], unit
    rows = [(w,g) for w,g,_ in SINGLE["source_rows"](m,"H")]
    if family in ("cycle+", "cycle-"):
        order = [1,*range(2,m+1,2),*range(m if m%2 else m-1,2,-2)]
        next_one = dict(zip(order, order[1:]+order[:1]))
        if family == "cycle-":
            next_one = {q:p for p,q in next_one.items()}
        for i, gap in zip((2*m-1,2*m,2*m+1),(4*m,4*m+1,2*m+2)):
            rows[i] = rows[i][0],gap
        for j,p in next_one.items():
            i=2*m+2+j
            rows[i] = rows[i][0],4*m+2-j-p
    return rows, m-2



def inventory(m,family):
    rows,_=raw(m,family)
    SINGLE["inventory"](m,[(*row,None) for row in rows])


def table(m,family,turn,donor=None):
    rows,unit=raw(m,family)
    if donor is None:
        cap=None
    else:
        cap=rows.pop(2*m+(1 if family=="O" else 2)+donor)
    if turn:
        w,g=rows[unit]
        rows[unit]=w-1,g
    return rows,unit,cap


def tiny(n):
    free=set(range(1,2*n+2))-{2*n}
    pairs=[]
    def fill(g):
        if g==0:
            yield sorted(((n+q,gap) for q,gap in pairs),reverse=True)
            return
        for p in sorted(free):
            q=p+g
            if q not in free:
                continue
            free.remove(p)
            free.remove(q)
            pairs.append((q,g))
            yield from fill(g-1)
            pairs.pop()
            free.update((p,q))
    yield from fill(n)


def sources(m):
    n=4*m+2
    if m<=2:
        yield from islice(tiny(n),45)
        return
    for family in ("O","H","H0","cycle+","cycle-"):
        frac,_=raw(m,family)
        yield frac


def stream(m):
    n=4*m+2
    masks=[set(),{1}]+[s for g in range(2,n+1) for s in ({g},{1,g})]
    bases=list(sources(m))
    for b in bases:
        if sorted(x for w,g in b for x in (w,w-g,g)) != [*range(1,3*n),3*n+1]:
            raise ValueError("wrong base inventory")
    seen=set()
    for mask in masks:
        for b in bases:
            b2=tuple(sorted(((w-g,-g) if g in mask else (w,g) for w,g in b),reverse=True))
            if b2 not in seen and b2[0][0]==3*n+1 and len({q for q,_ in b2})==n:
                seen.add(b2)
                yield " ".join(str(a) for pair in b2 for a in pair)


def fib(k):
    a,b=0,1
    for _ in range(k):
        a,b=b,a+b
    return a
