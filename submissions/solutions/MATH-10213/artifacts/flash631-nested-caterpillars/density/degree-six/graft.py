"""Literal ordinary Skolem graft on the residual degree-six words, m=3k."""
from collections import Counter
import json
from functools import lru_cache
from itertools import combinations, groupby
from random import Random


def construct(k,w):
    m=3*k
    c=2*m-1
    i=2*k-1
    assert len(w)==4*m-1 and "LLL" not in w and "RRR" not in w
    assert w[c-1:c+2]=="LRL"
    for a in (w,w[::-1]):
        assert a[i-1:i+1]=="LR" and a[m-2:m]=="LL" and a[i:c].count("R")==2*k
    v=w[:m-2]+w[m-1:]
    j0=m-1
    rows=[(12*m-p,4*m-3-2*p,"early") for p in range(m-1)]
    rows.append((11*m+1,1,"unit"))
    rows.extend((12*m-1-p,4*m-3-2*p,"early") for p in range(m,2*m-2))
    rows.extend(((10*m+1,2*m-1,"middle"),(10*m,4*m-1,"large")))
    rows.extend((8*m+1-j,4*m-2*j,j) for j in range(2*m) if j!=j0)
    l,r=0,12*m
    intervals=[]
    for p,(width,g,tag) in enumerate(rows):
        if p and v[p-1]=="L":
            l=r-width
        else:
            r=l+width
        intervals.append((l,r,g,tag))
    u=intervals[c][0]
    H=intervals[m-2][1]
    D=w[i:m-2].count("R")
    assert H-u==32*k+2-D
    low=H-(8*m+1-j0)
    high=H-(4*m-2*j0)
    assert (low-u,high-u)==(11*k-D,26*k-D)
    graph=[]
    switches=0
    for p,(l,r,g,tag) in enumerate(intervals):
        if tag=="unit":tip=l+1 if v[p]=="L" else r-1
        elif tag=="early":tip=l+g if l+g<=u+2*m-2 else r-g
        elif tag in ("middle","large"):tip=r-g
        else:
            tip=l+g
            if tip==low:
                t=tag-4*k
                b=w[10*k:10*k+t].count("R")
                assert t>0 and t+b==k+D-1
                tip=r-g
                assert tip==u+23*k+1-D+3*t and tip>u+24*k+3
                switches+=1
        graph.append((l,r,tip))
    assert switches<=1
    graph.insert(m-1,(H,low,high))
    return graph,switches


def audit(rows,w):
    n=len(rows)
    vertices=set()
    differences=[]
    shorts=[]
    joints=[]
    for i,row in enumerate(rows):
        shared=vertices.intersection(row)
        assert len(shared)==(i>0)
        if i:
            h=shared.pop()
            assert h in rows[i-1]
            joints.append(h)
        vertices.update(row)
        sizes=sorted(abs(a-b) for a,b in combinations(row,2))
        shorts.append(sizes[0])
        differences.extend(sizes)
    assert len(vertices)==2*n+1 and min(vertices)==0 and max(vertices)==3*n
    assert sorted(shorts)==list(range(1,n+1)) and sorted(differences)==list(range(1,3*n+1))
    assert [len(list(g)) for _,g in groupby(w)]==[len(list(g)) for _,g in groupby(joints)]
    assert len(set(joints))==len(list(groupby(joints)))


def half_sampler(k):
    m=3*k
    c=2*m-1
    i=2*k-1
    fixed={i-1:"L",i:"R",m-2:"L",m-1:"L",c-1:"L"}

    @lru_cache(None)
    def ways(p,need,suffix):
        if need<0 or need>c-max(p,i):
            return 0
        if p==c:
            return int(need==0)
        return sum(ways(p+1,need-int(p>=i and v=="R"),(suffix+v)[-2:])
                   for v in fixed.get(p,"LR") if suffix!=v*2)

    def choose(rng):
        suffix=""
        count=2*k
        letters=[]
        for p in range(c):
            total=ways(p,count,suffix)
            ticket=rng.randrange(total)
            for v in fixed.get(p,"LR"):
                if suffix==v*2:continue
                need=count-int(p>=i and v=="R")
                tail=(suffix+v)[-2:]
                amount=ways(p+1,need,tail)
                if ticket<amount:
                    letters.append(v)
                    suffix=tail
                    count=need
                    break
                ticket-=amount
        return "".join(letters)
    return choose


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O to retain the literal graph checks.")
    rng=Random(10213)
    outcomes=Counter()
    for k in (3,4,5,6,7,8,9,12,20,45):
        get=half_sampler(k)
        for _ in range(40):
            w=get(rng)+"R"+get(rng)[::-1]
            for a in (w,w[::-1]):
                graph,switched=construct(k,a)
                audit(graph,a)
                outcomes[switched]+=1
    assert set(outcomes)=={0,1}
    print(json.dumps({"switchCounts": dict(sorted(outcomes.items()))},sort_keys=True))
