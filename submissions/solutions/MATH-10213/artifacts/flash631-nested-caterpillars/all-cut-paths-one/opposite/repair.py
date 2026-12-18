"""Move one or two reversed Bang rows to the terminal wide joint."""
from pathlib import Path
from runpy import run_path

ROOT=Path(__file__).resolve().parent.parent
SOURCE=run_path(str(ROOT/"support.py"))
FLIP=str.maketrans("LR","RL")


def profile(m,x,y):
    X=["R"]*(m+1)
    Y=["L"]*(m+1)
    for i in x:
        X[i]="L"
    for i in y:
        Y[i]="R"
    return "L"*(m-1)+"".join(X+Y)+"R"*(m-1)


def mirror(m,x,y):
    return tuple(m-j for j in reversed(y)),tuple(m-j for j in reversed(x))


def candidates(m,x,d):
    u=m-1+len(x)
    # Both donor indices must have the parity of the number of grafts.
    for z in range(d%2,min(2*m-2,m+d-1)+1,2):
        lo=d-1+2*z
        if z<1 or not u<lo<u+2*m-1:
            continue
        # With at most two minority letters, any hit lies in these two rows.
        h=5*m//2-z
        if any(m+1<=i<=2*m-2
               and 5*m-2-2*i+sum(j<i-(m-1) for j in x)==lo for i in (h-1,h)):
            continue
        yield z


def donors(m,x,y):
    defect=set(y)
    for d in range(1,min(2,m-2)+1):
        possible=list(candidates(m,x,d))
        if d==1:
            z=next((i for i in possible if i not in defect),None)
            if z is not None:
                return (z,)
        else:
            # The second skipped step occurs one move earlier in the compressed word.
            first=None
            for z in possible:
                if first is not None and z-1 not in defect:
                    return first,z
                if z not in defect and first is None:
                    first=z
    return None


def place(m,x,y,donor):
    d=len(donor)
    word=profile(m,x,y)
    compressed=word[:-d]
    c=2*m
    if len(set(donor))!=d or any(z%2!=d%2 for z in donor):
        raise ValueError("invalid donor")
    if any(compressed[c+z-s]!="L" for s,z in enumerate(donor)):
        raise ValueError("the compressed donor step must shrink left")
    full=[(12*m+4-p,g,part) for p,g,part in SOURCE["parts"](m)]
    omit={c+1+z for z in donor}
    rows=[row for i,row in enumerate(full) if i not in omit]
    left,right=0,12*m+3
    visits=[]
    for i,(w,g,part) in enumerate(rows):
        if i and compressed[i-1]=="L":
            left=right-w
        else:
            right=left+w
        visits.append((left,right,g,part))
    u=visits[c][0]
    if u!=m-1+len(x) or visits[-1][:2]!=(4*m-1+d,10*m+2+d):
        raise ValueError("the frame does not have the stated rails")
    graph=[]
    for i,(l,r,g,part) in enumerate(visits):
        high=part in ("large","unit") or (part=="early" and i<=m-1)
        graph.append((l,r,r-g if high else l+g))
    anchor=visits[-1][0]
    for z in donor:
        w,g,_=full[c+1+z]
        graph.append((anchor,anchor-g,anchor+w-g))
    SOURCE["audit"](graph,word)
    return graph
