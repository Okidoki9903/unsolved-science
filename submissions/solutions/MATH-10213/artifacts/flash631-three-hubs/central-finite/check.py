"""Replay the central-fan finite certificates by literal graph labeling."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json


def need(ok,why):
    if not ok:raise ValueError(why)


def check(row):
    n=row['n']
    hooked=n%4 in (2,3)
    M=3*n+int(hooked)
    ends=set(range(1,2*n+1));weights=set(range(1,3*n+1))
    if hooked:
        ends.remove(2*n);ends.add(2*n+1)
        weights.remove(3*n);weights.add(3*n+1)
    pairs=[(p,p+d) for d,p in enumerate(row['starts'],1)]
    need(len(pairs)==n and {x for pair in pairs for x in pair}==ends,'Skolem pairing')
    loads=[(a,b,n-1-a-b) for a in range(n) for b in range(a,n) if b<=n-1-a-b]
    need(len(row['plans'])==len(loads),'number of profiles')
    for target,word in zip(loads,row['plans']):
        mid,flip=row['layouts'][int(word[0])]
        need(0<=mid<n and flip in (0,1) and len(word)==n,'central placement')
        p,q=pairs[mid]
        hubs=(0,q-p if flip else n+p,n+q)
        triangles=[hubs]
        for char,(p,q) in zip(word[1:],pairs[:mid]+pairs[mid+1:]):
            base=(0,n+p,n+q)
            hub,mode=divmod('0123456789ABCDEFGH'.index(char),6)
            anchor,negative=divmod(mode,2)
            c=hubs[hub]
            ys=[c+(-1 if negative else 1)*(u-base[anchor]) for j,u in enumerate(base) if j!=anchor]
            triangles.append((c,*ys))
        count=Counter(h for h,_,_ in triangles[1:])
        need(sorted(count[h] for h in hubs)==list(target),'load multiplicities')
        labels={u for tri in triangles for u in tri}
        need(len(labels)==2*n+1 and min(labels)>=0 and max(labels)<=M,'vertex labels or topology')
        differences=Counter(abs(a-b) for tri in triangles for a,b in combinations(tri,2))
        need(differences==Counter(weights),'edge multiset')
    return len(loads)


if __name__=='__main__':
    data=json.loads(Path(__file__).with_name('central.json').read_bytes())
    expected=[n for n in range(2,69) if n%3!=1 and (n%4<=1 or n<=23)]
    need([r['n'] for r in data]==expected,'orders')
    total=sum(check(row) for row in data)
    print(json.dumps({'checkedOrders':expected,'completeLoadProfiles':total}))
