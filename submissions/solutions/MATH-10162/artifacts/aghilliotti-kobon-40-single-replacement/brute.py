"""Direct exact face counts on every stratum of small replacement problems."""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import sys


def cross(l, m):
    a,b,c = l
    d,e,f = m
    x,y,z = b*f-c*e,c*d-a*f,a*e-b*d
    if z < 0: return -x,-y,-z
    return x,y,z


def faces(lines):
    # A bounded triangular region is a face iff no line separates its vertices.
    v = {(i,j):cross(lines[i],lines[j]) for i,j in combinations(range(len(lines)),2)}
    signs = {pair:[(a*x+b*y+c*z>0)-(a*x+b*y+c*z<0) for a,b,c in lines] for pair,(x,y,z) in v.items()}
    total=0
    for i,j,k in combinations(range(len(lines)),3):
        p,q,r = (i,j),(i,k),(j,k)
        if not all(v[t][2] for t in (p,q,r)) or not signs[p][k]: continue
        if all(min(s)>=0 or max(s)<=0 for s in zip(signs[p],signs[q],signs[r])): total+=1
    return total


def strata(xs):
    xs=sorted(set(xs))
    return [xs[0]-1,*xs,*[(a+b)/2 for a,b in zip(xs,xs[1:])],xs[-1]+1]


def enumerate_replacements(fixed):
    old = [(m,-1,b) for m,b in fixed]
    verts = [cross(l,k) for l,k in combinations(old,2)]
    points = [(F(x,z),F(y,z)) for x,y,z in verts]
    slopes = {m for m,b in fixed} | {(v-y)/(u-x) for (x,y),(u,v) in combinations(points,2) if u!=x}
    total=0
    for slope in [*strata(slopes), None]:
        intercepts=strata([x if slope is None else y-slope*x for x,y in points])
        for b in intercepts:
            if slope is not None and (slope,b) in fixed: continue
            if slope is None:
                line=(b.denominator,0,-b.numerator)
            else:
                line=(slope.numerator*b.denominator,-slope.denominator*b.denominator,b.numerator*slope.denominator)
            total=max(total,faces([*old,line]))
    return total


if __name__=='__main__':
    initial=[tuple(map(F,line.split())) for line in Path(sys.argv[1]).read_text().splitlines()]
    print([enumerate_replacements(initial[:i]+initial[i+1:]) for i in range(len(initial))])
