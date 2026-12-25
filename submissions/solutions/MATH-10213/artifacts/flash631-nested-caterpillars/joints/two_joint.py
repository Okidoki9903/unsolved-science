"""Try Hilton and O'Keefe in both directions; audit both prescribed joints."""
from itertools import combinations_with_replacement
from pathlib import Path
import runpy


DIR=Path(__file__).parent
hilton=runpy.run_path(str(DIR.parent/"density"/"words2.py"))["hilton"]
okeefe=runpy.run_path(str(DIR.parent/"density"/"okee2.py"))
exception={
    (1,0,2):[(19,16,0),(17,15,0),(14,5,0),(14,8,1),(13,9,1),(12,11,1)],
    (4,0,14):[(55,18,0),(53,15,0),(52,13,0),(52,41,1),(51,50,1),(51,10,3),
        (48,12,3),(48,45,2),(49,44,2),(49,22,5),(40,24,5),(40,26,6),
        (39,27,6),(39,29,7),(38,30,7),(38,32,8),(37,33,8),(36,34,8)],
}


def word(m,sites):
    return "".join(("L" if i%2==0 else "R")*(1+sites.count(i)) for i in range(4*m+1-len(sites)))


def find(m,*sites):
    length=4*m+1-len(sites)
    if len(sites) not in (2,3) or tuple(sorted(sites))!=sites or not 0<=sites[0]<=sites[-1]<length:
        raise ValueError("two or three sorted junction indices required")
    sites=min(sites,tuple(length-1-a for a in reversed(sites)))
    w=word(m,sites)
    if (m,*sites) in exception:
        rows=exception[m,*sites]
        okeefe["literal"](rows,w)
        return rows
    for template in ("hilton","okeefe"):
        if template=="hilton" and m<2:continue
        for v in (w,w[::-1]):
            rows=hilton(m,v)[0] if template=="hilton" else okeefe["construct"](m,v)
            if rows:
                try:okeefe["literal"](rows,v)
                except AssertionError:continue
                return rows
    raise AssertionError((m,sites))


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled (omit -O).")
    for number in (2,3):
        cases=0
        for m in range(1,13):
            length=4*m+1-number
            for sites in combinations_with_replacement(range(length),number):
                if sites>tuple(length-1-a for a in reversed(sites)):continue
                find(m,*sites)
                cases+=1
        print(f"{cases} small classes with {number} joint pendants, including repeated sites, checked literally through order 50.")
