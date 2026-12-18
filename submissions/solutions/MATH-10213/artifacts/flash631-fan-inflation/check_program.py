"""Replay the window construction and exact programmed fan counts."""
from collections import Counter
from itertools import product
from pathlib import Path
import importlib.util
import json
import sys


def need(test, reason):
    if not test:
        raise ValueError(reason)


def skolem(r):
    m=r//4
    return ([(i,4*m-i) for i in range(1,m)]+
            [(m-1+i,3*m-1-i) for i in range(1,m)]+
            [(2*m-1,6*m-1),(3*m-1,3*m),(6*m,8*m)]+
            [(4*m-1+i,8*m-i) for i in range(1,2*m)])


def extrema(p):
    return [(x,3*p+3-x if x<=p+1 else 5*p+4-x) for x in range(1,2*p+2)]


def build(base,r,tail,avoid=()):
    n=len(base)
    V={v for row in base for v in row}-set(avoid)
    windows=[set(range(n+a+2*r+1,2*n+a+2)) for a in (0,4*r+2)]
    need(len(set.union(*windows))==n+2*r+3 and max(set.union(*windows))<=3*n,'window union')
    choices=[sorted(V & window) for window in windows]
    j=int(len(choices[1])>len(choices[0]))
    candidates=choices[j]
    need(2*len(candidates)>=2*r+3-len(set(avoid)),'window population')
    block=[skolem(r),extrema(r)]
    if j:
        block.reverse()
    pairs=[]; special=[]
    for part in [*block,tail]:
        ofs=2*len(pairs)
        if len(part)==r:
            special=list(range(len(pairs),len(pairs)+r))
        pairs.extend((x+ofs,y+ofs) for x,y in part)
    need(len(pairs)==n and sorted(x for pair in pairs for x in pair)==list(range(1,2*n+1))
         and sorted(y-x for x,y in pairs)==list(range(1,n+1)),'Skolem base')
    std=[(0,n+x,n+y) for x,y in pairs]
    todo=candidates[:]; used=set(); moves=[]
    for i in special:
        _,p,q=std[i]
        h=next((v for v in todo if not {v-p,v-q}&used),None)
        if h is None:
            break
        new=(h,h-p,h-q)
        need(1<=min(new[1:]) and max(new[1:])<=n and
             any(h in tri[1:] for j,tri in enumerate(std) if j not in special),'root or child range')
        used.update(new[1:]);todo.remove(h);moves.append((i,new))
    need(len(moves)>=min(r,(len(candidates)+4)//5),'greedy count')
    return std,moves,j


def program(lib,base,std,moves,k,limit=3):
    lib.score(base)
    lib.score(std)
    moves=moves[:limit]
    cap=lib.pairing(k)
    total=0
    for counts in product(range(k+1),repeat=len(moves)):
        templates={}
        for cycle in range(1,k+1):
            rows=std.copy()
            for (i,tri),val in zip(moves,counts):
                if cycle<=val:rows[i]=tri
            templates[cycle]=rows
        graph,_=lib.decorate(base,k,cap,templates=templates)
        occ=lib.score(graph,hooked=k%4>=2)
        old=Counter(v for tri in base for v in tri)
        scale=6*k+1
        need(all(occ[scale*tri[0]]-old[tri[0]]==6*val for (_,tri),val in zip(moves,counts)),
             'programmed site count')
        need(occ[0]-old[0]==6*k*len(base)-6*sum(counts)+k,'root count')
        total+=1
    return dict(exercisedSites=[tri[0] for _,tri in moves],programs=total)


def canonical(rows):
    # Encode the unlabelled block–vertex incidence tree from its center(s).
    adj={}
    for i,tri in enumerate(rows):
        b=~i
        adj[b]=list(tri)
        for v in tri:adj.setdefault(v,[]).append(b)
    deg={v:len(ns) for v,ns in adj.items()}
    leaves=[v for v,d in deg.items() if d==1];remain=len(adj)
    while remain>2:
        remain-=len(leaves);following=[]
        for v in leaves:
            for w in adj[v]:
                deg[w]-=1
                if deg[w]==1:following.append(w)
        leaves=following
    def rooted(v,p):
        return (int(v<0),tuple(sorted(rooted(w,v) for w in adj[v] if w!=p)))
    return min(rooted(v,None) for v in leaves)


def snake_control(n,k):
    center=[(2*i,2*i+1,2*i+2) for i in range(n)]
    sites=[5,6,11,14]
    counts=[]
    for root in (0,2,8):
        found=set(); expected=n-1 if root in (0,1,2*n-1,2*n) else n-2
        for values in product(range(k+1),repeat=len(sites)):
            rows=center.copy();nxt=2*n+1
            for v,q in [(root,6*k*n+k-6*sum(values)),*zip(sites,[6*z for z in values])]:
                for _ in range(q):
                    rows.append((v,nxt,nxt+1));nxt+=2
            occ=Counter(v for tri in rows for v in tri)
            rest=[tri for tri in rows if sum(occ[v]>1 for v in tri)>=2]
            need(len(rest)==expected,'one-round pruning')
            found.add(canonical(rows))
        need(2*len(found)>=(k+1)**len(sites),'unlabelled count')
        counts.append(len(found))
    return counts


if __name__=='__main__':
    source=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('check.py')
    spec=importlib.util.spec_from_file_location('product_check',source)
    lib=importlib.util.module_from_spec(spec);spec.loader.exec_module(lib)
    records=[]
    for r,double in [(4,False),(8,False),(4,True)]:
        p=3*r+1
        tail=extrema(p)
        if double:
            shift=2*len(tail)
            tail += [(shift+x,shift+y) for x,y in extrema(3*p+1)]
        n=3*r+1+len(tail)
        seed=[(0,n+x,n+y) for x,y in skolem(n)] if n%4==0 else None
        if seed is None:
            ps=[]
            for part in [skolem(r),extrema(r),tail]:
                sh=2*len(ps);ps.extend((x+sh,y+sh) for x,y in part)
            seed=[(0,n+x,n+y) for x,y in ps]
        std,moves,_=build(seed,r,tail)
        other=std.copy()
        for i,tri in moves:other[i]=tri
        if n%4==1:
            other=[tuple(3*n-x for x in tri) for tri in other]
        k=2 if n==40 else 1
        prepared,actual,window=build(other,r,tail)
        dosage=program(lib,other,prepared,actual,k)
        records.append(dict(order=n,availableSites=len(actual),windowShift=(4*r+2)*window,
                            k=k,**dosage))
        if n==40:
            # Move one windmill vertex out of the left-only fringe. This forces the right window.
            right_center=seed.copy()
            i=next(i for i,(_,x,_) in enumerate(seed) if n+2*r+1<=x<=n+6*r+2)
            _,x,y=right_center[i]
            right_center[i]=(0,y-x,y)
            prepared,actual,window=build(right_center,r,tail)
            need(window==1,'right window control')
            dosage=program(lib,right_center,prepared,actual,k)
            records.append(dict(order=n,availableSites=len(actual),windowShift=(4*r+2)*window,
                                k=k,**dosage))
    # Dyer et al. (2012), Fig. 2: a literal graceful four-block snake.
    # Its two explicit rows exercise the mechanism below the general n>=40 threshold.
    snake4=[(12,8,0),(0,9,11),(11,4,1),(1,6,7)]
    std=[(0,4+x,4+y) for x,y in skolem(4)]
    short=program(lib,snake4,std,[(1,(9,3,2)),(3,(12,4,1))],2)
    print(json.dumps(dict(literal=records,fourBlockSnake=short,
                          unlabelledSnakeControls=snake_control(12,2))))
