"""Four joint positions obstruct both base tables; a unit-row turn labels the same graph."""
from pathlib import Path
import runpy

directory=Path(__file__).resolve().parent
hilton=runpy.run_path(str(directory.parent/"density"/"words2.py"))["hilton"]
literal=runpy.run_path(str(directory.parent/"density"/"okee2.py"))["literal"]


def obstruction(word,kind):
    m=47
    if kind=="Hilton":
        pairs=[(8*m+5,2*m+3)]
        pairs.extend((8*m+4-i,4*m+1-2*i) for i in range(1,m-1))
        pairs.append((7*m+5,1))
        pairs.extend((8*m+3-i,4*m+1-2*i) for i in range(m,2*m))
        pairs.append((6*m+3,4*m+1))
        pairs.extend((4*m+3-j,4*m+2-2*j) for j in range(2*m+1))
        first,second,free=0,62,97
    else:
        pairs=[(8*m+5,4*m+2)]
        pairs.extend((8*m+4-i,4*m+1-2*i) for i in range(1,m))
        pairs.append((7*m+4,1))
        pairs.extend((7*m+3-i,2*m+1-2*i) for i in range(1,m))
        pairs.extend([(6*m+3,2*m+1),(6*m+2,4*m+1)])
        pairs.extend((4*m+2-i,4*m+2-2*i) for i in range(1,2*m+1))
        first,second,free=31,94,143
    n=4*m+2
    l,r=0,3*n+1
    choices=[]
    endpoints=set()
    for i,(q,gap) in enumerate(pairs):
        if i and word[i-1]=="L":l=r-n-q
        else:r=l+n+q
        endpoints.update((l,r))
        choices.append({l+gap,r-gap})
    assert choices[first]-endpoints==choices[second]-endpoints=={free}


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled (omit -O).")
    sites={23,67,105,183}
    word="".join(("L" if i%2==0 else "R")*(1+(i in sites)) for i in range(185))
    for kind in ("Hilton","O'Keefe"):
        for w in (word,word[::-1]):obstruction(w,kind)
    rows,collision=hilton(47,word,turn_unit=True)
    assert collision is None
    literal(rows,word)
    print("Four base-table obstructions; all 570 differences and prescribed joints verified after the unit turn.")
