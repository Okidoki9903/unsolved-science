"""Replay the four-arm windmill construction for every order n >= 68."""
from collections import defaultdict
import gzip
from itertools import combinations
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
LAYERS = ((0,1),(1,-1),(1,1),(2,-1),(2,1),(3,-1))
GAPS = ((1,0,0),(0,1,0),(0,0,1),(1,1,0),(0,1,1),(1,1,1))
RULERS = ((0,3,20,28),(0,4,19,31),(0,5,18,29),(0,6,22,32),(0,7,21,30))


def profiles(n):
    return {(n-2*s-3*d-3*c,s,d,c)
            for s in range(n//2+1)
            for d in range((n-2*s)//3+1)
            for c in range((n-2*s-3*d)//3+1)}


def numeric_keys(entries):
    result = {}
    for text,rows in entries.items():
        key = tuple(map(int,text.split(',')))
        assert len(key)==4 and min(key)>=0 and key not in result
        result[key] = rows
    return result


def regular_forms():
    return [(j,*(sign*x for x in gap)) for j,sign in LAYERS for gap in GAPS]


def cap_forms(t,g):
    a = 4+g
    end = 3*t+int(t%4 in (2,3))
    last = 3*a-3
    assert g>=1 and (last<=3*t if end==3*t else last<3*t)
    result = [(0,1),(0,2)]
    for j in range(3):
        result.extend((2*j+1,v) for v in range(j*a+3,(j+1)*a-2))
        if j<2:
            result.extend((2*j+2,(j+1)*a+i) for i in range(-2,3))
    result.extend((6,v) for v in range(last+1,3*t))
    if end>last: result.append((6,end))
    assert len(result)==3*t
    assert all(q<=r and 30*q+b<30*r+c for (q,b),(r,c) in zip(result,result[1:]))
    return result


def shape(rows):
    n = len(rows)
    places = defaultdict(list)
    roots = set()
    for i,row in enumerate(rows):
        assert len(row)==len(set(row))==3
        if 0 in row: roots.add(i)
        for p in row:
            if p: places[p].append(i)
    assert len(places)==2*n
    adj = [set() for _ in rows]
    for sites in places.values():
        assert len(sites)<=2
        if len(sites)==2:
            i,j = sites
            assert j not in adj[i]
            adj[i].add(j)
            adj[j].add(i)
    seen=set()
    counts=[0,0,0,0]
    for root in roots:
        assert root not in seen
        component,stack=set(),[root]
        while stack:
            i=stack.pop()
            if i in component: continue
            component.add(i)
            stack.extend(adj[i]-component)
        assert component & roots == {root}
        assert len(component)<=3 and sum(len(adj[i]) for i in component)==2*(len(component)-1)
        seen.update(component)
        if len(component)<3:
            counts[len(component)-1]+=1
        else:
            counts[2 if len(adj[root])==2 else 3]+=1
    assert len(seen)==n
    return tuple(counts)


def partition(forms,rows):
    zero = (0,)*len(forms[0])
    marks=[zero,*forms]
    indices={f:i for i,f in enumerate(marks) if i}
    assert len(indices)==len(forms) and zero not in indices
    triples=[]
    for row in rows:
        assert all(type(i) is int and 0<=i<len(marks) for i in row)
        edges=[]
        for i,j in combinations(row,2):
            diff=tuple(x-y for x,y in zip(marks[i],marks[j]))
            opp=tuple(-x for x in diff)
            assert (diff in indices)!=(opp in indices)
            edges.append(indices[diff] if diff in indices else indices[opp])
        triples.append(tuple(sorted(edges)))
    assert sorted(d for tri in triples for d in tri)==list(range(1,len(marks)))
    return sorted(triples)


def verify(entries,forms):
    fixed=None
    for signature,rows in entries.items():
        assert shape(rows)==signature
        found=partition(forms,rows)
        if fixed is None: fixed=found
        assert fixed==found
    assert fixed
    return fixed


def spectrum(n):
    return set(range(1,3*n))|{3*n+int(n%4 in (2,3))}


def concrete_labels(t,g):
    L=len(RULERS)
    m=6*L
    K=2*m+4+g
    assert sorted(b-a for ruler in RULERS for a,b in combinations(ruler,2))==list(range(3,m+3))
    regular=[]
    for ruler in RULERS:
        gaps=[b-a for a,b in zip(ruler,ruler[1:])]
        regular.append([0,*[j*K+sum(x*y for x,y in zip(co,gaps)) for j,*co in regular_forms()]])
    cap=[0,*[q*m+b for q,b in cap_forms(t,g)]]
    all_labels=[x for group in [*regular,cap] for x in group[1:]]
    assert len(set(all_labels))==len(all_labels) and set(all_labels)==spectrum(12*L+t)
    return regular,cap


def run():
    data=json.loads(gzip.decompress((HERE/'groups.json.gz').read_bytes()))
    regular=numeric_keys(data['regular'])
    rf=regular_forms()
    regpart=verify(regular,rf)
    assert set(regular)<=profiles(12)
    assert all(p in regular for p in [(12,0,0,0),(0,6,0,0),(0,0,4,0),(0,0,0,4)])
    for n in range(23,40):
        for profile in profiles(n):
            assert any(all(i<=j for i,j in zip(p,profile)) for p in regular)
    sizes={int(t) for t in data['caps']}
    assert len(sizes)==12 and {t%12 for t in sizes}==set(range(12))
    assert max(48+t for t in sizes)==67 and min(sizes)+24>=23
    totals={'regular_profiles':len(regular),'cap_profiles':0,'joint_exceptions':0,
            'terminal_profiles':0,'boundary_spectra':0,'exceptional_full_graphs':0}
    for t in sorted(sizes):
        info=data['caps'][str(t)]
        g=info['g']
        cap=numeric_keys(info['profiles'])
        extras=numeric_keys(info['joint'])
        cf=cap_forms(t,g)
        assert set(cap)==profiles(t)
        cappart=verify(cap,cf)
        reachable={tuple(a+b for a,b in zip(r,c)) for r in regular for c in cap}
        terminal=profiles(12+t)
        assert set(extras)==terminal-reachable
        jointforms=[(2*j,a,b,c,(4+g)*j) for j,a,b,c in rf]+[(q,0,0,0,b) for q,b in cf]
        targetpart=sorted(regpart+[tuple(v+36 for v in tri) for tri in cappart])
        regular_labels,cap_labels=concrete_labels(t,g)
        joint_labels=[*regular_labels[-1],*cap_labels[1:]]
        for key,rows in extras.items():
            assert shape(rows)==key and partition(jointforms,rows)==targetpart
            # Literal replay with four further bare groups on the other rulers.
            literal=[[joint_labels[i] for i in row] for row in rows]
            for lab in regular_labels[:-1]:
                literal.extend([lab[i] for i in row] for row in regular[(12,0,0,0)])
            assert shape(literal)==(key[0]+48,*key[1:])
            assert sorted(abs(a-b) for row in literal for a,b in combinations(row,2))==sorted(spectrum(60+t))
            totals['exceptional_full_graphs']+=1
        totals['cap_profiles']+=len(cap)
        totals['joint_exceptions']+=len(extras)
        totals['terminal_profiles']+=len(terminal)
        totals['boundary_spectra']+=1
    return totals


if __name__=='__main__': print(json.dumps(run(),indent=2))
