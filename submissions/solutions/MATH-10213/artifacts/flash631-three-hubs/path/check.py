"""Replay the constructive three-cut path proof on explicit arithmetic examples."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json


def require(ok, text):
    if not ok:
        raise ValueError(text)


def extremal(d):
    """Perfect Langford pairs with defect d and 2d-1 pairs."""
    return ([(x,3*d-x) for x in range(1,d+1)]
            +[(x,5*d-1-x) for x in range(d+1,2*d)])


def front(r,s,hole):
    return ([(x,(3*r+2-x if x<=r else 5*r+3-x)+2*s) for x in range(1,2*r+2)]
            +[(2*r+1+x,2*r+1+y) for x,y in hole])


def component_sums(pairs,complement):
    own={x:i for i,qr in enumerate(pairs) for x in qr}
    near={i:set() for i in range(len(pairs))}
    for x in own:
        if complement-x in own:
            near[own[x]].add(own[complement-x])
    unseen=set(near)
    take={0:set()}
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
        take.update({t+len(group):part|group for t,part in take.items()})
    return sorted(sizes),take


def parameters(n):
    hooked=n%4>=2
    return ((7,9,8) if hooked else (7,6,11))[n%3],hooked


def expected_sizes(r,s,case,hole):
    if case=="far":
        l,three,ones,big=r-2*s+3,s-2,0,[r//2+2,(r+1)//2+2]
        if any(set(qr)=={2*s-1,2*s} for qr in hole):
            three,big=s-1,[r+1]
    elif case=="ordinary":
        l,three,ones,big=r-2*s+2,s-1,0,[r+2]
    else:
        l,three,ones,big=r-2*s+1,s,r,[]
    return sorted(big+[3]*three+[2]*(l//2)+[1]*(ones+l%2))


def get_seeds():
    raw=json.loads(Path(__file__).with_name("terminal_seeds.json").read_text())
    out={}
    for entry in raw:
        s,p,hook=entry["s"],entry["p"],entry["hooked"]
        Q,T=entry["hole"],entry["tail"]
        require(sorted(q-x for x,q in Q+T)==list(range(1,p+s+1)),"seed differences")
        require(sorted(v for qr in Q for v in qr)==list(range(1,2*s+1)),"hole positions")
        require(sorted(v for qr in T for v in qr)==[*range(1,2*p),2*p+int(hook)],"tail positions")
        a=next(qr for qr in T if 2*p-1 in qr)
        b=next(qr for qr in T if 2*p+int(hook) in qr)
        require(a!=b and a==[2*p-2-int(hook),2*p-1],"distinct bridge pairs")
        out[s,hook]=(p,Q,[a,b]+[qr for qr in T if qr not in [a,b]])
    return out


def sample(s,p,hook,hole,tail):
    d=s+p+1
    first=extremal(d)
    second=extremal(d+len(first))
    L=first+[(2*len(first)+x,2*len(first)+y) for x,y in second]
    r=len(L)-s+p
    n=3*r+1+2*s
    require(parameters(n)==(s,hook),"parameter residues")
    F=front(r,s,hole)
    M=2*len(F)
    var=[(M+x,M+y) for x,y in L]
    T=[(M+2*len(L)+x,M+2*len(L)+y) for x,y in tail]
    allpairs=F+var+T
    require(sorted(y-x for x,y in allpairs)==list(range(1,n+1)),"all pair differences")
    require(sorted(v for qr in allpairs for v in qr)==[*range(1,2*n),2*n+int(hook)],
            "all positions")
    near,takeFar=component_sums(F,n-1)
    end,takeBig=component_sums(F,n+int(hook))
    B,K=len(F),r+s-2
    require(near==expected_sizes(r,s,"far",hole) and end==expected_sizes(r,s,"hooked" if hook else "ordinary",hole),
            "component formula")
    scenarios=[(1,0),(1,K-5),(2,K-2),((B+2)//2,K-2),(1,B+K-2),
               (2,B+K-4),(B-2,K-1),(B-1,K-1),(B,K-1),(B+1,K-2),(B+3,K-4)]
    checked=0
    for target,middle in scenarios:
        other=B+K-target-middle
        if other<1:
            continue
        center_at_top=(middle<=K-5 or (middle<=K-2 and min(target,other)>=2))
        small,large=3*n-1,3*n+int(hook)
        if center_at_top:
            b,c=min(target,other),middle
            extra=int(b==1)
            fm=takeFar[b-extra]
            movedFront=small
            first={i for i,qr in enumerate(var) if min(qr)<=M+2}
        else:
            b,c=max(target,other),min(target,other)
            extra=0 if b in takeBig else (1 if b==1 or b==B-1 else b-B)
            fm=takeBig[b-extra]
            movedFront=large
            first=set()
        suffix=var+T
        E=set(range(extra))
        blocked=set(first)|E|{len(var),len(var)+1}
        for i,qr in enumerate(suffix):
            if any((q+(large-small) if center_at_top else q-(large-small)) in qr
                   for j in E for q in suffix[j]):
                blocked.add(i)
        avail=[i for i in range(len(suffix)) if i not in blocked]
        require(len(avail)>=c,"suffix capacity")
        C=set(avail[:c])
        faces=[]
        for i,(x,y) in enumerate(F):
            face=(0,n+x,n+y)
            faces.append(tuple(movedFront-v for v in face) if i in fm else face)
        for i,(x,y) in enumerate(suffix):
            face=(0,n+x,n+y)
            if i==len(var) and center_at_top:
                face=tuple(v+(large-small) for v in face)
            elif i in E or i in C:
                h=(small if center_at_top else large) if i in E else (large if center_at_top else small)
                face=tuple(h-v for v in face)
            faces.append(face)
        counts=Counter(v for f in faces for v in f)
        require(len(faces)==n and len(counts)==2*n+1 and min(counts)==0 and max(counts)==large,
                "literal vertex labels")
        center=large if center_at_top else 0
        hubs=[0,small,large]
        outer=[v for v in hubs if v!=center]
        require(counts[center]==middle+2 and sorted(counts[v]-1 for v in outer)==sorted((target,other)),
                "literal path loads")
        require(all(sum(center in f and u in f for f in faces)==1 for u in outer)
                and all(not all(v in f for v in outer) for f in faces),"literal path links")
        require(sorted(abs(x-y) for f in faces for x,y in combinations(f,2))
                ==[*range(1,3*n),large],"literal spectrum")
        checked+=1
    return n,checked


if __name__=="__main__":
    seeds=get_seeds()
    count=0
    for (s,hook),(p,hole,tail) in seeds.items():
        for r in range(max(2*s+4,3*p+s+1),121):
            n=3*r+1+2*s
            if parameters(n)!=(s,hook):
                continue
            for case,k in (("far",n-1),("hooked" if hook else "ordinary",n+int(hook))):
                C,S=component_sums(front(r,s,hole),k)
                require(C==expected_sizes(r,s,case,hole) and set(range(2,2*r+s))<=S.keys(),"sector sums")
                count+=1
        print(s,p,sample(s,p,hook,hole,tail),flush=True)
    print(f"PASS {count} component inventories")
