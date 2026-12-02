"""Generate sheet assignments modulo base automorphisms and fiber relabelings."""
from itertools import permutations,product
from collections import Counter
from lift import BASE, TREE, CHORDS, constraints
import json
from pathlib import Path
import sys

def automorphisms():
    adj=[{b if a==i else a for a,b in BASE if i in (a,b)} for i in range(10)]
    def visit(mapping):
        if len(mapping)==10:
            yield tuple(mapping[i] for i in range(10));return
        v=max(set(range(10))-mapping.keys(),key=lambda i:(len(adj[i]&mapping.keys()),-i))
        for w in set(range(10))-set(mapping.values()):
            if all((a in adj[v])==(b in adj[w]) for a,b in mapping.items()):
                yield from visit({**mapping,v:w})
    return list(visit({}))


def classes(degree):
    perms=list(permutations(range(degree)))
    mul=[[perms.index(tuple(q[i] for i in p)) for q in perms] for p in perms]
    inv=[row.index(0) for row in mul]
    autos=automorphisms()
    tree=[]
    seen={0}
    while len(seen)<10:
        s,t=next((u,v) for a,b in sorted(TREE) for u,v in [(a,b),(b,a)] if u in seen and v not in seen)
        tree.append((s,t));seen.add(t)
    visited=set()
    reps=[]
    for lab in product(range(len(perms)),repeat=6):
        if lab in visited:continue
        fiber={0}
        while True:
            nxt=fiber|{perms[p][i] for i in fiber for p in lab}
            if nxt==fiber:break
            fiber=nxt
        if len(fiber)!=degree:continue
        orbit=set()
        for auto in autos:
            transformed={}
            for (a,b) in BASE:
                p=lab[CHORDS.index((a,b))] if (a,b) in CHORDS else 0
                transformed[auto[a],auto[b]]=p
                transformed[auto[b],auto[a]]=inv[p]
            g=[0]*10
            for s,t in tree:g[t]=mul[g[s]][transformed[s,t]]
            normal=[mul[mul[g[a]][transformed[a,b]]][inv[g[b]]] for a,b in CHORDS]
            for q in range(len(perms)):
                orbit.add(tuple(mul[mul[q][n]][inv[q]] for n in normal))
        assert lab in orbit and orbit.isdisjoint(visited)
        visited.update(orbit);reps.append((lab,len(orbit)))
    return reps


def graph(d,lab):
    perms=list(permutations(range(d)))
    labels=dict(zip(CHORDS,lab))
    return sorted((a*d+i,b*d+perms[labels.get((a,b),0)][i]) for a,b in BASE for i in range(d))


if __name__=='__main__':
    d=int(sys.argv[1])
    reps=classes(d)
    f=Path(__file__).with_name(f'classes-{d}.json')
    f.write_text(json.dumps(reps))
    print('degree',d,'classes',len(reps),'assignments',sum(n for lab,n in reps),flush=True)
