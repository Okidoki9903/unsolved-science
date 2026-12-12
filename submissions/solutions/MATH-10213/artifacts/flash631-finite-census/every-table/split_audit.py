"""Literal small examples for the arbitrary-table mixed-tip construction."""
from pathlib import Path
from runpy import run_path
from collections import deque
import json

here=Path(__file__).resolve().parent
forest=run_path(str(here/'forest.py'))
checks=run_path(str(here/'check.py'))
T=()
LEAF=((T,T),)
FORK=((LEAF,LEAF),)
LEFT=((FORK,LEAF),(T,LEAF))
TREE=(1,((1,((1,()),)),(2,())))

def abstract_tree(tree):
    fans,children=tree
    return forest['normalize']([(T,T)]*fans+[(T,((T,abstract_tree(c)),)) for c in children])

def edge_pair(n,rows,index,s,delta,mode):
    h=s-delta
    bkey=s-(3 if mode=='constant' else 2)*delta
    if h not in index or bkey not in index:return
    a,b=index[h],index[bkey]
    pa,qa=rows[a];pb,qb=rows[b]
    ga,gb=qa-pa,qb-pb
    first=(n+s,delta,delta+ga)
    if mode=='constant':
        if qa-2*pa!=qb-2*pb:return
        lows=(delta,2*delta,delta+ga)
        second=(delta+ga,2*delta,n+h)
    else:
        lows=(delta,delta+ga,delta+gb)
        second=(delta,delta+gb,n+h)
    if min(lows)<1 or max(lows)>n or len(set(lows))!=3:return
    return a,b,first,second,set(lows),h

def check_shape(rows,blocks,l,r,expected):
    checks['inventory'](rows,blocks)
    n=len(rows);off=sum(0 not in tri for tri in blocks)
    want=tuple(sorted([(T,T)]*(n-off-1)+[tuple(sorted(expected))]))
    if checks['shape'](blocks)!=want:raise ValueError('wrong rooted graph')
    indexed={}
    for i,tri in enumerate(blocks):
        for u in tri:indexed.setdefault(u,[]).append(i)
    def descend(u,prev):
        return tuple(sorted(tuple(sorted(descend(t,i) for t in blocks[i] if t!=u))
                            for i in indexed[u] if i!=prev))
    host=next(i for i,tri in enumerate(blocks) if set(tri)=={0,l,r})
    if (descend(l,host),descend(r,host))!=expected:raise ValueError('wrong named tips')
    damaged=blocks[:];damaged[host]=(0,l,l)
    try:checks['inventory'](rows,damaged)
    except ValueError:pass
    else:raise ValueError('damaged host accepted')

def complete_left(rows,blocks,graph,owner,root,state):
    used,occupied=state
    queue=deque([(root,LEFT)])
    for_parent=0
    while queue:
        v,piece=queue.popleft()
        for child in piece:
            for tri,donor in graph[v]:
                h=tri[0]
                other=tuple(x for x in tri if x!=v)
                if donor in used or occupied.intersection(other):continue
                if h!=v:
                    c=owner[h];p,q=rows[c]
                    if c in used or q-p in occupied:continue
                    blocks[c]=(0,q-p,len(rows)+q)
                    occupied.add(q-p);used.add(c)
                used.add(donor);occupied.update(other);blocks[donor]=tri
                queue.extend(zip(other,child));for_parent+=1
                break
            else:raise ValueError('finite example lacks a core choice')
    return for_parent

def run(n):
    rows=checks['bank'](n)
    owner,edges,incidence=forest['incidence_core'](rows)
    graph={v:[edges[i] for i in sorted(ids)] for v,ids in incidence.items()}
    index={q:i for i,(p,q) in enumerate(rows)}
    hosts=sorted((h for h in incidence if h>n),key=lambda h:-len(incidence[h]))
    for left in hosts:
        i=owner[left];p,root=rows[i];right=n+root
        used={i};occupied={left,right}
        blocks=[(0,n+p,n+q) for p,q in rows]
        queue=deque([(root,TREE)]);trace=[];failed=False
        while queue and not failed:
            s,(fans,children)=queue.popleft()
            for child in children:
                for delta in range(1,n):
                    packet=edge_pair(n,rows,index,s,delta,'distinct')
                    if not packet:continue
                    a,b,first,second,lows,h=packet
                    if {a,b}&used or lows&occupied:continue
                    used.update((a,b));occupied.update(lows);occupied.add(n+h)
                    blocks[a]=first;blocks[b]=second
                    trace.append((s,h,delta));queue.append((h,child));break
                else:failed=True;break
            if failed:break
            for _ in range(fans):
                for d,(p,q) in enumerate(rows):
                    if d in used or not q<s<=p+n or {s-q,s-p}&occupied:continue
                    blocks[d]=(n+s,s-q,s-p);used.add(d);occupied.update((s-q,s-p));break
                else:failed=True;break
        if failed:continue
        try:left_count=complete_left(rows,blocks,graph,owner,left,(used,occupied))
        except ValueError:continue
        check_shape(rows,blocks,left,right,(forest['normalize'](LEFT),abstract_tree(TREE)))
        return dict(n=n,host=i,left_triangles=left_count,right_steps=trace,
                    witness=[[j,list(tri)] for j,tri in enumerate(blocks) if tri!=(0,n+rows[j][0],n+rows[j][1])])
    raise ValueError('no successful complete sample',n)

def constant_case():
    rows=[(1,3),(2,14),(4,9),(5,18),(6,16),(7,15),(8,17),(10,21),(11,25),
          (12,13),(19,23),(20,26),(22,29),(24,27)]
    n=len(rows);s=21;index={q:i for i,(p,q) in enumerate(rows)}
    blocks=[(0,n+p,n+q) for p,q in rows]
    for d in (4,6):
        a,b,first,second,_,_=edge_pair(n,rows,index,s,d,'constant')
        blocks[a],blocks[b]=first,second
    check_shape(rows,blocks,n+10,n+s,(T,abstract_tree((0,((0,()),(0,()))))))
    return dict(n=n,host=s,steps=[4,6],rows=rows,blocks=blocks)

if __name__=='__main__':
    print(json.dumps(dict(mixed=[run(n) for n in (396,397,398,399)],constant=constant_case()),separators=(',',':')))
