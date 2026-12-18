"""Check each unequal fan triple against the terminal-pair construction."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import runpy

helpers=runpy.run_path(str(Path(__file__).with_name("check.py")))
require,pairing=helpers["require"],helpers["pairing"]


def terminal_suffix(r, hooked):
    if hooked:
        bridge=(2*r-1,2*r+1)
        small={
            2:[(1,2)],
            3:[(1,4),(2,3)],
            6:[(1,7),(4,9),(5,8),(2,3),(6,10)],
        }
        if r in small:
            return [bridge,*small[r]]
        return [bridge,(1,2),*pairing(3,r,set(range(3,2*r-1)))]
    bridge=(2*r-1,2*r)
    if r==1:
        return [bridge]
    if r==4:
        return [bridge,(1,5),(3,6),(2,4)]
    return [bridge,*pairing(2,r,set(range(1,2*r-1)))]


def method(r):
    n=3*r+1
    hooked=r%4 in (2,3)
    cap=3*n+int(hooked)
    if r%4!=0:
        outer=lambda x:n+1-x if x<=r else 5*r+3-x
    else:
        outer=lambda x:n+2-x if x<=r+1 else 5*r+4-x
    bulk=[(x,outer(x)) for x in range(1,2*r+2)]
    require(sorted(q-p for p,q in bulk)==list(range(r+1,n+1)),"front differences")
    suffix=[(p+4*r+2,q+4*r+2) for p,q in terminal_suffix(r,hooked)]
    owner={p:i for i,pair in enumerate(bulk) for p in pair}
    near={i:set() for i in range(len(bulk))}
    complement=n+int(hooked)
    for p in range(1,complement):
        i,j=owner[p],owner[complement-p]
        near[i].add(j)
    unseen=set(near)
    sums={0:set()}
    sizes=[]
    while unseen:
        stack=[unseen.pop()]
        group=set(stack)
        while stack:
            for i in near[stack.pop()]&unseen:
                unseen.remove(i)
                stack.append(i)
                group.add(i)
        sizes.append(len(group))
        sums.update({j+len(group):ss|group for j,ss in sums.items()})
    predicted=([1]+[2]*(r//2)+[r+1]) if r%2 else ([2]*(r//2-1)+[r//2+1,r//2+2])
    if hooked:
        predicted=[1]*(r+int(r%2==0))+[2]*((r+1)//2)
    require(sorted(sizes)==sorted(predicted),"components")
    if hooked:
        require(set(sums)==set(range(2*r+2)),"hooked subset sizes")
    positive=zero=0
    for c in range(r):
        for b in range(c,(3*r-c)//2+1):
            a=3*r-b-c
            extra=None if b in sums else 1
            candidates=[i for i in range(1,r) if i!=extra and
                        (not extra or all(p+1!=q for p in suffix[i] for q in suffix[extra]))]
            require(len(candidates)>=c,"suffix capacity")
            small=set(candidates[:c])
            big=sums[b-int(extra is not None)]
            faces=[]
            for Q,hub in [(pair,cap if i in big else 0) for i,pair in enumerate(bulk)]+[
                    (pair,3*n-1 if i in small else cap if i==extra else 0)
                    for i,pair in enumerate(suffix)]:
                tri=(0,n+Q[0],n+Q[1])
                faces.append(tuple(hub-v for v in tri) if hub else tri)
            counts=Counter(v for face in faces for v in face)
            require(len(counts)==2*n+1 and min(counts)==0 and max(counts)==cap,"labels")
            require({v:m-1 for v,m in counts.items() if m>1}
                    =={v:m for v,m in ((0,a),(cap,b),(3*n-1,c)) if m>0},"loads")
            require(faces.count((0,3*n-1,cap))==1,"central triangle")
            require(sorted(abs(y-x) for T in faces for x,y in combinations(T,2))
                    ==[*range(1,3*n),cap],"edge labels")
            positive+=int(c>0)
            zero+=int(c==0)
    return positive,zero


if __name__=="__main__":
    positive=zero=0
    for r in range(1,22):
        p,z=method(r)
        positive+=p
        zero+=z
        print(f"r={r}: {p} positive unequal profiles and {z} profiles with a zero load")
    print(f"PASS {positive} positive unequal profiles and {zero} profiles with a zero load")
