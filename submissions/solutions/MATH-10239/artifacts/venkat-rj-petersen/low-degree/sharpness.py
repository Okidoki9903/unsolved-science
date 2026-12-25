"""Independently verify the finite construction and its cycle lengths via projected walks."""
from collections import defaultdict
from census import BASE,TREE,CHORDS,graph
from itertools import product
from pathlib import Path
import json
HERE=Path(__file__).parent
LABELS=(1,1,0,1,0,1)

def projected():
    edges=graph(2,LABELS);n=len(edges)
    adj=[[] for _ in range(20)]
    for i,(u,v) in enumerate(edges):
        adj[u].append((v,i+1));adj[v].append((u,-i-1))
    forms=set();counts={}
    for length in (4,8,16):
        nr=0
        for s in range(20):
            def follow(path,step,walk):
                nonlocal nr
                u=path[-1]
                if step==length:
                    if u!=s or path[1]==path[-2]:return
                    nr+=1
                    # Each coordinate records oriented traversals of an edge.
                    w=[0]*n
                    for ix in walk:w[abs(ix)-1]+=1 if ix>0 else -1
                    forms.add(min(tuple(w),tuple(-z for z in w)))
                    return
                for v,ix in adj[u]:
                    if len(path)>1 and v==path[-2]:continue
                    follow(path+(v,),step+1,walk+(ix,))
            follow((s,),0,())
        counts[length]=nr
    return edges,forms,counts

def get_witness(edges,volts,p):
    adj=[[] for _ in range(20)]
    for (u,v),z in zip(edges,volts):
        adj[u].append((v,z));adj[v].append((u,-z))
    for s in range(20):
        by=defaultdict(list)
        def collect(path,z):
            v=path[-1]
            if v>s:by[v,len(path)-1].append((path,z%p))
            if len(path)<=13:
                for w,a in adj[v]:
                    if w not in path:collect(path+(w,),z+a)
        collect((s,),0)
        for t in range(s+1,20):
            for i in range(1,6):
                for j in range(i,(16-i)//2+1):
                    for (a,x),(b,y),(c,z) in product(by[t,i],by[t,j],by[t,16-i-j]):
                        if len({x,y,z})!=3:continue
                        inner=a[1:-1]+b[1:-1]+c[1:-1]
                        if len(set(inner))!=len(inner):continue
                        walk=a+b[::-1][1:]+c[1:]+a[::-1][1:]+b[1:]+c[::-1][1:]
                        sheet=0;states=[(s,0)]
                        for u,v in zip(walk,walk[1:]):
                            sheet=(sheet+dict(adj[u])[v])%p;states.append((v,sheet))
                        assert len(states)==33 and states[0]==states[-1] and len(set(states[:-1]))==32
                        return states
    raise ValueError('No 32-cycle found')


def monodromy(edges,volts,p):
    # (s,a,b) sends (i,z) to (i xor s, z + (a if i=0 else b)).
    def compose(f,g):
        return f[0]^g[0],(f[1]+g[1+f[0]])%p,(f[2]+g[2-f[0]])%p
    def inverse(f):
        return f[0],-f[1+f[0]]%p,-f[2-f[0]]%p
    values=dict(zip(edges,volts))
    labels={}
    for u,v in BASE:
        flip=LABELS[CHORDS.index((u,v))] if (u,v) in CHORDS else 0
        action=flip,values[2*u,2*v+flip],values[2*u+1,2*v+1-flip]
        labels[u,v]=action
        labels[v,u]=inverse(action)
    root_paths={0:(0,0,0)}
    while len(root_paths)<10:
        for u,path in list(root_paths.items()):
            for a,b in TREE:
                if u in (a,b):
                    v=b if u==a else a
                    root_paths[v]=compose(path,labels[u,v])
    generators=[compose(compose(root_paths[u],labels[u,v]),inverse(root_paths[v])) for u,v in CHORDS]
    found={(0,0,0)};todo=list(found)
    while todo:
        state=todo.pop()
        for g in generators:
            nxt=compose(state,g)
            if nxt not in found:
                found.add(nxt);todo.append(nxt)
    assert len(found)==2*p*p
    return generators,len(found)


if __name__=='__main__':
    edges,forms,counts=projected()
    p=193
    volts=[161,105,36,189,142,79,61,165,150,77,169,107,124,91,146,114,64,12,71,109,7,81,50,167,107,187,146,134,24,97]
    assert len(volts)==len(edges)==30
    assert all(sum(q*r for q,r in zip(w,volts))%p for w in forms)
    assert counts=={4:0,8:480,16:139680} and len(forms)==3860
    witness=get_witness(edges,volts,p)
    # Establish connectedness of the finite tower directly by exploring its vertices.
    adj=[[] for _ in range(20)]
    for (u,v),z in zip(edges,volts):adj[u].append((v,z));adj[v].append((u,-z))
    found={(0,0)};stack=[(0,0)]
    while stack:
        u,s=stack.pop()
        for v,z in adj[u]:
            state=(v,(s+z)%p)
            if state not in found:found.add(state);stack.append(state)
    assert len(found)==20*p
    generators,group_order=monodromy(edges,volts,p)
    out=dict(monodromy_generators=generators,monodromy_order=group_order,regular_order=10*group_order,modulus=p,order=len(found),binary_chords=LABELS,edges=edges,voltages=volts,
             nonbacktracking_closed_walk_counts=counts,distinct_voltage_constraints=len(forms),simple_cycle=witness)
    (HERE/'sharpness.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    print('All 3860 linear forms are nonzero. Verified 32-cycle and connectivity on',len(found),'vertices.')
