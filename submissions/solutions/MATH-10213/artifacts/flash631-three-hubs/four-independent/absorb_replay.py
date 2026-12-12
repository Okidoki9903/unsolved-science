"""Construct complete four-hub graphs by absorption and an independent literal front."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from check import HERE,need,seed,skeleton,extremal,double
from itertools import combinations
from collections import Counter
import json


def modified(rec,task,mode,word=None):
    name,o,b,c=task;w=6-o-b-c
    old,lab,R,U,V=seed(task,rec);mark=lab[w]
    P=extremal(R+1) if mode!='cover' else double(R+1)
    p=len(P)
    need(sorted(q for xy in P for q in xy)==list(range(1,2*p+1)) and
         sorted(y-x for x,y in P)==list(range(R+1,R+p+1)),'prefix base')
    shift=lambda v:v-2*p if v<0 else v
    prefix=[tuple(map(shift,t)) for t in old]
    labs={v:shift(z) for v,z in lab.items()}
    I,J=2*p+U,2*p+V
    if mode=='high':
        W=-mark;L=max(x for t in old for x in t if x>=0)
        allowed=[h for h,q in enumerate(P)
                 if min(q)>W-min(U,V) and max(q)<2*p+W-L]
        if not allowed:return None
        choice=set(allowed[:min(6,len(allowed))])
        for h,(x,y) in enumerate(P):
            prefix.append((-(2*p+W),2*p+W-x,2*p+W-y) if h in choice else (0,-x,-y))
        spend=0;d=len(choice)
    elif mode=='cover':
        W=mark;guard=max(0,U-V)
        choice={h for h,xy in enumerate(P) if max(xy)>2*p-W}
        d=p//2
        if p-d>p-guard or len(choice)>p-d:return None
        extra=[h for h,xy in enumerate(P) if h not in choice and min(xy)>guard]
        choice.update(extra[:p-d-len(choice)])
        for h,(x,y) in enumerate(P):
            prefix.append((-I,I-x,I-y) if h in choice else (W,-W-x,-W-y))
        spend=len(choice)
        need(spend==p-d<=d,'cover fan budget')
    else:
        W=mark;spend=d=0
        for code,(x,y) in zip(word,P):
            j=y-x
            tri=[(0,-x,-y),(0,j,-y),(W,-W-x,-W-y),(W,W+j,-W-y),
                 (-I,I-x,I-y),(-I,-I+j,I-y)][int(code)]
            prefix.append(tri);d+=tri[0]==W;spend+=tri[0]==-I
    R+=p;eps=int(R%4>=2)
    edges=[(int((a<0)!=(b<0)),-a-b if (a<0)!=(b<0) else abs(a-b))
           for tri in prefix for a,b in combinations(tri,2)]
    need(sorted(edges)==[(0,x) for x in range(1,R+1)]+[(1,x) for x in [*range(1,2*R),2*R+eps]],'enlarged affine bands')
    verts={x for tri in prefix for x in tri}
    need(len(verts)==2*R+1 and max(x for x in verts if x>=0)<min(I,J),'enlarged seed clearance')
    return prefix,labs,R,I,J,d,spend


def complete(rec,task,mode,word=None,reverse=False):
    result=modified(rec,task,mode,word)
    if not result:return None
    prefix,labs,R,U,V,d,spend=result
    name,o,b,c=task;w=6-o-b-c;e=len(skeleton(name))
    if reverse:
        b,c=c,b;U,V=V,U
    hole=double(R+1);s=len(hole)
    suffix=extremal(R+s+1);r=len(suffix)-s+R
    n=3*r+1+2*s;T=3*n-2*R
    need(n%4//2==R%4//2,'order type')
    S=[(x,n+1-x if x<=r else 5*r+3+2*s-x) for x in range(1,2*r+2)]
    S.extend((2*r+1+x,2*r+1+y) for x,y in hole)
    M=2*len(S)
    own={q:i for i,t in enumerate(S) for q in t}
    adj=[set() for t in S]
    for q,i in own.items():
        j=own.get(n-2*R+U-q)
        if j is not None:adj[i].add(j)
    unseen=set(range(len(S)));groups=[]
    while unseen:
        base=unseen.pop();group={base};stack=[base]
        while stack:
            new=adj[stack.pop()]&unseen;stack.extend(new);group.update(new);unseen-=new
        groups.append(group)
    total=(n-e-d-spend)//3
    path={0:None}
    for h,g in enumerate(groups):
        for v in list(path):
            if v+len(g)<=total:path.setdefault(v+len(g),(v,h))
        if total in path:break
    need(total in path,'balanced front allocation')
    selected=set();tail=total
    while tail:
        tail,h=path[tail];selected.update(groups[h])
    tailset={i for i,(x,y) in enumerate(suffix) if min(x,y)>max(0,V-U)}
    small=min(total,len(tailset));tailset=set(sorted(tailset)[:small])
    decode=lambda z:z if z>=0 else T-z
    tris=[tuple(map(decode,t)) for t in prefix]
    for i,(x,y) in enumerate(S):
        row=(0,n+x,n+y);tris.append(tuple(T+U-z for z in row) if i in selected else row)
    for i,(x,y) in enumerate(suffix):
        row=(0,n+M+x,n+M+y);tris.append(tuple(T+V-z for z in row) if i in tailset else row)
    freq=Counter(x for t in tris for x in t)
    need(len(tris)==n and len(freq)==2*n+1 and min(freq)==0 and max(freq)<=3*n+int(n%4>=2),'completed vertices')
    expected=Counter(v for t in skeleton(name) for v in t if v<4)
    expected[w]+=d;expected[task[2]]+=spend;expected[b]+=total;expected[c]+=small
    expected[o]+=n-e-d-spend-total-small
    need(all(freq[decode(labs[i])]==expected[i] for i in range(4)), 'named final fans')
    need(sorted(abs(x-y) for t in tris for x,y in combinations(t,2))==
         [*range(1,3*n),3*n+int(n%4>=2)],'completed edges')
    return n


def main():
    cert=json.loads((HERE/'front-seeds.json').read_bytes())
    extras=json.loads((HERE/'small-absorptions.json').read_bytes())
    runs=[]
    for name in ('path','mixed','star'):
        for near in range(2):
            for mode in ('cover','high'):
                for key,rec in cert.items():
                    nm,*z=key.split(',');o,b,c,nr=map(int,z);w=6-o-b-c
                    if nm!=name or nr%4//2!=near or (rec['labels'][str(w)]>0)!=(mode=='cover'):continue
                    for rev in (False,True):
                        n=complete(rec,(name,o,b,c),mode,reverse=rev)
                        if n:runs.append((mode,n))
                    break
    for key,(src,word) in extras.items():
        nm,*z=src.split(',');o,b,c,nr=map(int,z)
        runs.append(('literal',complete(cert[src],(nm,o,b,c),'literal',word,reverse=bool(nr%2))))
    print('Complete trials by method',dict(Counter(x for x,n in runs)), 'orders',min(n for _,n in runs),'through',max(n for _,n in runs))


if __name__=='__main__':main()
