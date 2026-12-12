"""Literal tests of the three-fan central-triangle construction."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import runpy

helpers=runpy.run_path(str(Path(__file__).with_name("check.py")))
require,pairing=helpers["require"],helpers["pairing"]


def check(r):
    n=3*r+1
    prefix=pairing(1,r,set(range(1,2*r+1)))
    suffix=[(n,2*n)]
    for j in range(1,r+1):
        suffix.extend([(n+j,2*n-j),(n-j,n+r+j)])
    pairs=prefix+suffix
    first=3*n+1
    # The first padding order has an explicit ordinary extremal pairing.
    padding={n:[], first:[(first,2*first)]}
    for j in range(1,n+1):
        padding[first].extend([(first+j,2*first-j),(first-j,first+n+j)])
    if r==4:
        for N in range(first+1,first+4):
            slots={*range(2*n+1,2*N),2*N+int(N%4>=2)}
            padding[N]=pairing(n+1,N,slots)
    owner={p:i for i,qr in enumerate(prefix) for p in qr}
    neighbors={i:set() for i in range(r)}
    for j in range(1,r+1):
        v,w=owner[j],owner[r+j]
        neighbors[v].add(w)
        neighbors[w].add(v)
    unseen=set(neighbors)
    odd=0
    while unseen:
        todo=[unseen.pop()]
        count=0
        while todo:
            count+=1
            for v in neighbors[todo.pop()]&unseen:
                unseen.remove(v)
                todo.append(v)
        odd+=count%2
    checks=0
    for c in range(r+1):
        record=n
        for selected in combinations(range(r),c):
            marked={p for i in selected for p in prefix[i]}
            blocked=sum(j in marked and r+j in marked for j in range(1,r+1))
            if blocked<record:
                best,record=set(selected),blocked
        require(record<=c*c//r,"averaging guarantee")
        require(record==max(0,c-(r-odd)//2,2*c-r),"cycle minimum")
        marked={p for i in best for p in prefix[i]}
        movable=[]
        for j in range(1,r+1):
            if j not in marked:
                movable.append(r+2*j-1)
            elif r+j not in marked:
                movable.append(r+2*j)
        require(len(movable)==r-record,"eligible count")
        for b in range(len(movable)+1):
            for N,extra in padding.items():
                triangles=[]
                for i,(p,q) in enumerate(pairs):
                    T=(0,N+p,N+q)
                    if i in best:
                        T=tuple(N+n-v for v in T)
                    if i in movable[:b]:
                        T=tuple(N+2*n-v for v in T)
                    triangles.append(T)
                triangles.extend((0,N+p,N+q) for p,q in extra)
                counts=Counter(v for T in triangles for v in T)
                for hub,load in ((0,N-b-c-1),(N+n,c),(N+2*n,b)):
                    require(counts[hub]==1+load,"wrong hub load")
                hooked=int(N%4>=2)
                require(len(counts)==2*N+1 and min(counts)==0 and max(counts)<=3*N+hooked,
                        "vertex set")
                require(sum({0,N+n,N+2*n}==set(T) for T in triangles)==1,"central triangle")
                require(sorted(abs(x-y) for T in triangles for x,y in combinations(T,2))
                        ==[*range(1,3*N),3*N+hooked],"edge differences")
                checks+=1
    return checks


if __name__=="__main__":
    total=0
    for r in (1,4,5,8,9,12):
        count=check(r)
        print(f"order {r}: {count} literal examples")
        total+=count
    print(f"PASS {total} central-triangle label lists")
