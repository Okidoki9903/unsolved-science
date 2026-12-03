"""Small exact controls on the shape transfers and the clique search."""

from bisect import bisect_right
from fractions import Fraction as F
from itertools import combinations
import json
from math import floor
from pathlib import Path

from verify import clique_number, flank_upper, require, verify


def overlap(knots,heights,t):
    return sum(a*(1-b)*max(0,min(knots[i+1],knots[j+1]-t)-max(knots[i],knots[j]-t))
               for i,a in enumerate(heights) for j,b in enumerate(heights))


def is_mode(a,i):
    return all(a[j]<=a[j+1] for j in range(i)) and all(a[j]>=a[j+1] for j in range(i,len(a)-1))


def signed(a,d):
    n=len(a)
    return F(2,n)*sum(a[i]*(1-a[i+d]) for i in range(max(0,-d),min(n,n-d)))


def literal_cases():
    knots=tuple(map(F,(-1,'-17/21','-2/5','-1/7','2/9','3/7','7/8',1)))
    for raw,mode in ((('0','1/7','3/5','1','3/4','2/5','0'),3),
                     (('0','1','4/5','5/8','1/3','1/4','1/8'),1),
                     (('1/8','1/4','1/3','3/4','4/5','1','1/10'),5)):
        a=list(map(F,raw))
        mass=sum(x*(b-c) for x,b,c in zip(a,knots[1:],knots[:-1]))
        a=[x/mass for x in a] if mass>=1 else [1-(1-x)/(2-mass) for x in a]
        yield knots,a,(knots[mode]+knots[mode+1])/2


def check_transfers():
    phases_checked=lags_checked=0
    for knots,a,m in literal_cases():
        for n in range(3,10):
            h=F(2,n)
            j=min(n-1,floor((m+1)/h))
            cuts=sorted({F(0),F(1),*((x+1)/h-floor((x+1)/h) for x in knots)})
            phases=[]
            for l,r in zip(cuts,cuts[1:]):
                vals=[a[bisect_right(knots,-1+(i+(l+r)/2)*h)-1] for i in range(n)]
                require(any(is_mode(vals,k) for k in range(max(0,j-1),min(n,j+2))),'phase mode escaped')
                phases.append((r-l,vals))
                phases_checked+=1
            masses=[h*sum(vals) for _,vals in phases]
            require(sum(w*m0 for (w,_),m0 in zip(phases,masses))==1,'phase mean mass')
            averages=[sum(w*vals[i] for w,vals in phases) for i in range(n)]
            require(any(is_mode(averages,k) for k in range(max(0,j-1),min(n,j+2))),
                    'averaged mode escaped')
            raw=[0 if d==0 else 1+(d*d+3*d)%7 for d in range(1-n,n)]
            weights=[F(x,sum(raw)) for x in raw]
            grouped=(weights[n-1],*((weights[n-1-d]+weights[n-1+d])/2 for d in range(1,n)))
            penalty=(flank_upper(grouped,j+1)+flank_upper(grouped,n-j))/(2*n)
            combined=F(0)
            for d,w in zip(range(1-n,n),weights):
                literal=overlap(knots,a,d*h)
                require(sum(p*signed(vals,d) for p,vals in phases)==literal,'phase overlap identity')
                combined+=w*(signed(averages,d)-literal)
                lags_checked+=1
            require(combined<=penalty,'weighted conditional averaging bound')
    return phases_checked,lags_checked


def clique_controls():
    count=0
    for n in range(1,8):
        for mask in range(1<<(n-1)):
            d=tuple(i for i in range(1,n) if mask&(1<<(i-1)))
            expected=max(len(c) for k in range(1,n+1) for c in combinations(range(n),k)
                         if all(abs(i-j) in d for i,j in combinations(c,2)))
            require(clique_number(n,d)==expected,'clique search disagrees with exhaustive subsets')
            count+=1
    return count


def check_raised():
    record=json.loads(Path(__file__).with_name('certificates.json').read_bytes())[0]
    try:
        verify(dict(record,lower='3/5'))
    except ValueError:
        return 1
    raise ValueError('invalid raised lower bound accepted')


if __name__=='__main__':
    phases,lags=check_transfers()
    print(json.dumps({'samplePhases':phases,'literalAlignedOverlaps':lags,
                      'exhaustiveCliqueComparisons':clique_controls(),'raisedTargetsRejected':check_raised()},
                     separators=(',',':')))
