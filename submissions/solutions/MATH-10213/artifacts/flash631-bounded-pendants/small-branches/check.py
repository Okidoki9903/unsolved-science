"""Verify symbolic placements, allocation, and reconstructed five-ruler graphs."""
import gzip
import json
from collections import defaultdict
from itertools import combinations
from pathlib import Path

HERE=Path(__file__).resolve().parent
SIZES=(5,8,9,10,11,12,13,14,15,16,18,19)

LAYERS = ((0,1), (1,-1), (1,1), (2,-1), (2,1), (3,-1))
GAPS = ((1,0,0), (0,1,0), (0,0,1), (1,1,0), (0,1,1), (1,1,1))
RULERS = ((0,3,20,28), (0,4,19,31), (0,5,18,29), (0,6,22,32), (0,7,21,30))


def target(n):
    return set(range(1,3*n)) | {3*n+int(n%4 in (2,3))}


def bulk_forms():
    return [(j, *(sign*a for a in gap)) for j,sign in LAYERS for gap in GAPS]


def cap_forms(t, g):
    """The complement of the six closed intervals, in increasing order for m >= 30."""
    a = 4+g
    final = 3*t+int(t%4 in (2,3))
    last_bulk = 3*a-3
    assert g >= 1 and last_bulk <= 3*t and (t%4 < 2 or last_bulk < 3*t)
    forms = [(0,1), (0,2)]
    for j in range(3):
        forms.extend((2*j+1,b) for b in range(j*a+3, (j+1)*a-2))
        if j < 2:
            forms.extend((2*j+2,(j+1)*a+i) for i in range(-2,3))
    forms.extend((6,b) for b in range(last_bulk+1,3*t))
    if final > last_bulk:
        forms.append((6,final))
    assert len(forms) == 3*t
    assert all(q <= r and q*30+b < r*30+c for (q,b),(r,c) in zip(forms,forms[1:]))
    return forms


def symbolic(rows, forms):
    zero = (0,)*len(forms[0])
    marks = [zero, *forms]
    index = {v:i for i,v in enumerate(marks)}
    triples = []
    for row in rows:
        assert all(type(i) is int and 0 <= i < len(marks) for i in row)
        edges = []
        for i,j in combinations(row,2):
            diff = tuple(x-y for x,y in zip(marks[i],marks[j]))
            neg = tuple(-x for x in diff)
            assert (diff in index) != (neg in index)
            edges.append(index[diff] if diff in index else index[neg])
        triples.append(tuple(sorted(edges)))
    assert sorted(x for tri in triples for x in tri) == list(range(1,len(marks)))
    return sorted(triples)


def profile_set(n):
    return {(n-2*s-3*d-3*p-3*c,s,d,p,c)
            for c in range(n//3+1) for p in range((n-3*c)//3+1)
            for d in range((n-3*c-3*p)//3+1) for s in range((n-3*c-3*p-3*d)//2+1)}


def profile(rows):
    """Recover the unlabelled rooted shapes from vertex equalities alone."""
    assert all(len(set(r))==len(r)==3 for r in rows)
    nonzero=[set(r)-{0} for r in rows]
    assert len(set.union(*nonzero))==2*len(rows)
    at=defaultdict(list)
    for i,pts in enumerate(nonzero):
        for x in pts: at[x].append(i)
    unseen=set(range(len(rows)))
    counts=[0]*5
    while unseen:
        start=unseen.pop()
        branch,queue={start},[start]
        while queue:
            i=queue.pop()
            for x in nonzero[i]:
                for j in at[x]:
                    if j in unseen:
                        unseen.remove(j)
                        branch.add(j)
                        queue.append(j)
        root,=[i for i in branch if 0 in rows[i]]
        assert len(branch)<=3
        other=branch-{root}
        if len(other)<=1:
            kind=len(other)
        else:
            a,b=sorted(other)
            a_tip=nonzero[a]&nonzero[root]
            b_tip=nonzero[b]&nonzero[root]
            if a_tip and b_tip:
                assert len(a_tip)==len(b_tip)==1
                kind=3 if a_tip==b_tip else 2
            else:
                assert a_tip or b_tip
                kind=4
        counts[kind]+=1
    return tuple(counts)


def sums(a,b):
    return {tuple(x+y for x,y in zip(p,q)) for p in a for q in b}



def parse(k):
    return tuple(map(int,k.split(',')))


def bank(cases,forms,partition=None):
    profiles=set()
    for k,rows in cases.items():
        p=parse(k)
        assert profile(rows)==p
        sig=symbolic(rows,forms)
        if partition is None: partition=sig
        assert sig==partition
        profiles.add(p)
    assert partition is not None
    return profiles,partition


def literal(t,entry,bulk,regular_parts,cap_part,jbank=None,jrows=None):
    """Use five actual rulers. A joint certificate consumes ruler zero and the cap."""
    m=6*len(RULERS)
    n=2*m+t
    K=2*m+4+entry['g']
    assert sorted(y-x for row in RULERS for x,y in combinations(row,2))==list(range(3,m+3))
    marks=[]
    for row in RULERS:
        a,b,c=[y-x for x,y in zip(row,row[1:])]
        gaps=(a,b,c,a+b,b+c,a+b+c)
        marks.append([0,*(j*K+sgn*x for j,sgn in LAYERS for x in gaps)])
    tail=[0,*(q*m+b for q,b in cap_forms(t,entry['g']))]
    assert sorted([x for row in marks for x in row[1:]]+tail[1:])==sorted(target(n))
    assigned=[jbank or 'base','base','1','base','1']
    rows,expected,triples=[],[0]*5,[]
    def place(local,alphabet):
        for i,x in enumerate(profile(local)): expected[i]+=x
        rows.extend([alphabet[p] for p in row] for row in local)
    def translate(part,alphabet):
        triples.extend(tuple(sorted(alphabet[z] for z in tr)) for tr in part)
    translate(cap_part,tail)
    for i,name in enumerate(assigned):
        translate(regular_parts[name],marks[i])
        if i==0 and jbank is not None:
            place(jrows,[*marks[i],*tail[1:]])
        else:
            # Exercise the homogeneous split and stack cases on different regular rulers.
            p=(0,0,4,0,0) if name=='base' else (0,0,0,4,0)
            place(bulk[name][','.join(map(str,p))],marks[i])
    if jbank is None:
        place(next(iter(entry['profiles'].values())),tail)
    assert len(rows)==n and profile(rows)==tuple(expected)
    actual=sorted(tuple(sorted(abs(y-x) for x,y in combinations(row,2))) for row in rows)
    assert actual==sorted(triples)
    assert sorted(x for triple in actual for x in triple)==sorted(target(n))
    assert {x for row in rows for x in row if x}<=target(n)


def main():
    if not __debug__: raise RuntimeError('Run without -O to enable checks.')
    data=json.loads(gzip.decompress((HERE/'placements.json.gz').read_bytes()))
    assert {int(x) for x in data['caps']}==set(SIZES)
    assert {t%12 for t in SIZES}==set(range(12))
    assert max(4*12+t for t in SIZES)==67
    regular=bulk_forms()
    assert set(data['bulk'])=={'base','1'}
    menus,parts={},{}
    for name,cases in data['bulk'].items():
        menus[name],parts[name]=bank(cases,regular)
    assert parts['base']!=parts['1']
    bulk=menus['base']|menus['1']
    assert {(12,0,0,0,0),(0,6,0,0,0),(0,0,4,0,0),(0,0,0,4,0),(0,0,0,0,4)}<=bulk
    required={}
    cap_count=literal_count=0
    for t in SIZES:
        entry=data['caps'][str(t)]
        g=entry['g']
        forms=cap_forms(t,g)
        cap,part=bank(entry['profiles'],forms)
        assert cap==profile_set(t)
        cap_count+=len(cap)
        missing=profile_set(t+12)-sums(bulk,cap)
        required[t]=len(missing)
        joint_forms=[(2*j,a,b,c,(4+g)*j) for j,a,b,c in regular]+[(q,0,0,0,v) for q,v in forms]
        covered=set()
        literal(t,entry,data['bulk'],parts,part)
        literal_count+=1
        for name,cases in entry['joint'].items():
            joint_part=sorted(parts[name]+[tuple(36+x for x in tr) for tr in part])
            hits,_=bank(cases,joint_forms,joint_part)
            assert hits.isdisjoint(covered)
            covered.update(hits)
            for rows in cases.values():
                literal(t,entry,data['bulk'],parts,part,name,rows)
                literal_count+=1
        assert covered==missing
    assert min(SIZES)+24>=26
    for n in range(26,49):
        assert sums(bulk,profile_set(n-12))==profile_set(n)
    assert 11+2*5+3*3*3==48
    print(json.dumps(dict(regular_A=len(menus['base']),regular_B=len(menus['1']),
                          regular_union=len(bulk),cap_profiles=cap_count,
                          exceptional_joint_by_cap=required,joint_profiles=sum(required.values()),
                          fully_reconstructed_five_ruler_graphs=literal_count,
                          peeling_verified=[26,48],homogeneous_peeling_from=49,
                          all_orders_from=68),indent=2))


if __name__=='__main__': main()
