"""Validate only the actual theta and cycle witnesses used in each proof tree."""
from collections import Counter,defaultdict
from itertools import product
from pathlib import Path
import json
from census import classes,graph
from lift import constraints

HERE=Path(__file__).parent

def unpack(row,edge_count):
    v=row;out=[]
    for i in range(edge_count):
        digit=v%4096
        if digit>2048:digit-=4096
        assert digit in (-1,0,1)
        out.append(digit)
        v=(v-digit)//4096
    assert v==0
    return tuple(out)


def cycle(edges,row):
    pairs=[(a,b) if k==1 else (b,a) for (a,b),k in zip(edges,row) if k]
    following=dict(pairs)
    assert len(pairs)==len(following)==len(set(following.values()))
    cur=pairs[0][0];path=[]
    while cur not in path:
        path.append(cur);cur=following[cur]
    assert cur==path[0] and len(path)==len(pairs)
    return len(path)


def validate(edges,tree):
    cycles,thetas=constraints(edges)
    n=len(edges)
    checked_c={}; checked_t={}
    def visit(t,assumptions):
        if isinstance(t,int):
            ix=-1-t
            assert 0<=ix<len(cycles)
            if ix not in checked_c:
                w=unpack(cycles[ix],n)
                assert cycle(edges,w) in (4,8,16)
                checked_c[ix]=w
            w=checked_c[ix]
            assert any(all(sum(a[i]*u for a,u in zip(assumptions,coeff))==v for i,v in enumerate(w))
                       for coeff in product((-1,0,1),repeat=len(assumptions)))
            return 1,1,len(assumptions)
        index,*children=t
        assert len(children)==3
        if index not in checked_t:
            rows=[unpack(v,n) for v in thetas[index]]
            assert len(set(rows))==3
            for r in rows:cycle(edges,r)
            incid=[sum(abs(r[i]) for r in rows) for i in range(n)]
            assert set(incid)<={0,2}
            support=[edge for edge,k in zip(edges,incid) if k]
            assert len(support) in (8,16)
            degrees=Counter(u for e in support for u in e)
            assert list(degrees.values()).count(3)==2 and set(degrees.values())=={2,3}
            # Three different simple cycles, each edge used twice, in this support
            # force a theta. Explicitly extract the three internally disjoint paths.
            u,v=[s for s,k in degrees.items() if k==3]
            adj=defaultdict(list)
            for a,b in support:adj[a].append(b);adj[b].append(a)
            interiors=set()
            for w in adj[u]:
                prev=u
                while w!=v:
                    assert w not in (u,v) and w not in interiors
                    interiors.add(w)
                    prev,w=w,next(s for s in adj[w] if s!=prev)
            assert interiors|{u,v}==set(adj)
            checked_t[index]=rows
        subs=[visit(ch,assumptions+[r]) for ch,r in zip(children,checked_t[index])]
        return 1+sum(s[0] for s in subs),sum(s[1] for s in subs),max(s[2] for s in subs)
    return visit(tree,[])


if __name__=='__main__':
    out=[]
    for d in (1,2,3):
        reps=classes(d);records=json.loads((HERE/f'certificates-{d}.json').read_text())
        assert len(reps)==len(records)
        assert sum(m for lab,m in reps)=={1:1,2:63,3:46466}[d]
        checked=[]
        for (lab,m),r in zip(reps,records):
            assert list(lab)==r['labels'] and m==r['multiplicity']
            checked.append(validate(graph(d,lab),r['proof']))
        summary=dict(degree=d,assignments=sum(m for lab,m in reps),classes=len(reps),
                     nodes=sum(x[0] for x in checked),leaves=sum(x[1] for x in checked),max_depth=max(x[2] for x in checked))
        print(summary,flush=True);out.append(summary)
    (HERE/'audit.json').write_text(json.dumps(out,indent=2)+'\n')
