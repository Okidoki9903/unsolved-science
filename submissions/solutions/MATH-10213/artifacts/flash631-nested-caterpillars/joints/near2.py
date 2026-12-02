"""Hooked pairings for one pendant at any joint, n=4m+2."""
from collections import Counter
from itertools import combinations, groupby
import json
from pathlib import Path


def snake(m, position):
    n=4*m+2
    if not 0<=position<=n-3:
        raise ValueError("joint index outside path")
    b=max(position,n-3-position)
    if m<7:
        data=json.loads(Path(__file__).with_name("small2.json").read_text())
        return data[str(m)][str(min(position,n-3-position))]
    rows=[(8*m+5,2*m+3,"A")]
    rows += [(8*m+4-i,4*m+1-2*i,"B") for i in range(1,m-1)]
    rows += [(7*m+5,1,"C")]
    rows += [(8*m+3-i,4*m+1-2*i,"D") for i in range(m,2*m)]
    rows += [(6*m+3,4*m+1,"F")]
    rows += [(4*m+3-j,4*m+2-2*j,"G") for j in range(2*m+1)]
    L,R=0,3*n+1
    ans=[]
    for i,(q,g,role) in enumerate(rows):
        if i and (i-1-(i-1>b))%2==0:R=L+n+q
        else:L=R-n-q
        left=(role in ("A","F") or (role=="C" and m%2==0) or
              (role in ("B","D") and L+g>=2*m+4))
        ans.append((L,L+g if left else R-g,R))
    return ans


def verify(rows, position):
    n=len(rows)
    counts=Counter(x for row in rows for x in row)
    assert len(counts)==2*n+1 and set(counts)<=set(range(3*n))|{3*n+1}
    diffs=[abs(a-b) for row in rows for a,b in combinations(row,2)]
    assert sorted(diffs)==list(range(1,3*n))+[3*n+1]
    grouped=[sorted(abs(a-b) for a,b in combinations(row,2)) for row in rows]
    assert {g for g,a,b in grouped}==set(range(1,n+1))
    assert {x-n for g,a,b in grouped for x in (a,b)}==set(range(1,2*n))|{2*n+1}
    shared=[]
    for i in range(1,n):
        common=set(rows[i-1])&set(rows[i])
        assert len(common)==1
        shared.append(common.pop())
    runs=[(v,len(list(group))) for v,group in groupby(shared)]
    assert len(runs)==n-2 and len({v for v,_ in runs})==n-2
    assert all(counts[v]==1+t for v,t in runs)
    double=[j for j,(_,t) in enumerate(runs) if t==2]
    assert double in ([position],[n-3-position])


if __name__=="__main__":
    total=0
    for m in range(1,65):
        for j in range(2*m):
            verify(snake(m,j),j)
            total+=1
    print(f"{total} distinct order/joint cases, all hooked spectra and path locations verified.")
