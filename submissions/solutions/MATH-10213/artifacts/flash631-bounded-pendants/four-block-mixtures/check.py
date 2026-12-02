"""Verify fixed partitions for end-rooted triangular paths of lengths one, two and four."""

from base64 import b64decode
from collections import Counter, defaultdict
import gzip
from itertools import combinations
import json
from pathlib import Path
from struct import unpack

HERE=Path(__file__).resolve().parent
LAYERS=((0,1),(1,-1),(1,1),(2,-1),(2,1),(3,-1))
GAPS=((1,0,0),(0,1,0),(0,0,1),(1,1,0),(0,1,1),(1,1,1))
CAPS={5:1,8:5,9:5,10:5,11:7,12:7,13:9,14:9,15:11,16:11,18:13,19:13}
RULERS=((0,3,20,28),(0,4,19,31),(0,5,18,29),(0,6,22,32),(0,7,21,30))


def spectrum(n):
    return [*range(1,3*n),3*n+int(n%4 in (2,3))]


def profiles(n,max_q):
    return {(s,q) for q in range(max_q+1) for s in range((n-4*q)//2+1)}


def shape(rows):
    incident=defaultdict(list)
    for i,row in enumerate(rows):
        assert len(row)==len(set(row))==3
        for x in row:incident[x].append(i)
    assert len(incident)==2*len(rows)+1
    roots=incident.pop(0)
    adjacent=[set() for _ in rows]
    for at in incident.values():
        assert len(at)<=2
        if len(at)==2:
            i,j=at
            assert j not in adjacent[i]
            adjacent[i].add(j)
            adjacent[j].add(i)
    seen=set()
    lengths=[]
    for root in roots:
        assert root not in seen and len(adjacent[root])<=1
        previous,current=None,root
        length=0
        while current is not None:
            assert current not in seen
            seen.add(current)
            length+=1
            following=adjacent[current]-{previous}
            assert len(following)<=1
            previous,current=current,next(iter(following),None)
        lengths.append(length)
    assert len(seen)==len(rows) and set(lengths)<={1,2,4}
    return lengths.count(2),lengths.count(4)


def differences(rows):
    return sorted(tuple(sorted(abs(a-b) for a,b in combinations(t,2))) for t in rows)


def verify_literal(n,rows,expected,partition):
    assert len(rows)==n and shape(rows)==expected
    target=spectrum(n)
    assert {x for t in rows for x in t}<={0,*target}
    triples=differences(rows)
    assert triples==sorted(map(tuple,partition))
    assert sorted(x for t in triples for x in t)==target


def cap_forms(t,g):
    a=4+g
    forms=[(0,1),(0,2)]
    for j in range(3):
        forms.extend((2*j+1,b) for b in range(j*a+3,(j+1)*a-2))
        if j<2:forms.extend((2*j+2,(j+1)*a+d) for d in range(-2,3))
    last=3*a-3
    forms.extend((6,b) for b in range(last+1,3*t))
    top=spectrum(t)[-1]
    if last<top:forms.append((6,top))
    assert len(forms)==len(set(forms))==3*t
    assert all(a<=c and 30*a+b<30*c+d for (a,b),(c,d) in zip(forms,forms[1:]))
    return forms


def group_cases(entry,forms):
    zero=(0,)*len(forms[0])
    marks=[zero,*forms]
    ids={x:i for i,x in enumerate(marks) if i}
    part=sorted(map(tuple,entry["partition"]))
    assert sorted(x for t in part for x in t)==list(range(1,len(marks)))
    cases={}
    for text,rows in entry["cases"].items():
        p=tuple(map(int,text.split(',')))
        assert shape(rows)==p
        triples=[]
        for row in rows:
            assert all(type(i) is int and 0<=i<len(marks) for i in row)
            lengths=[]
            for i,j in combinations(row,2):
                d=tuple(a-b for a,b in zip(marks[i],marks[j]))
                minus=tuple(-a for a in d)
                assert (d in ids)!=(minus in ids)
                lengths.append(ids[d] if d in ids else ids[minus])
            triples.append(tuple(sorted(lengths)))
        assert sorted(triples)==part
        cases[p]=rows
    return cases


def eligible(L,t,s,q):
    n=12*L+t
    if s<0 or q<0 or 2*s+4*q>n:return False
    limit=2*L+t//4
    return q<=limit


def needs_joint(L,t,s,q):
    return q==2*L+t//4 and t%4<2 and s%2==1


def allocation(L,t,s,q):
    assert eligible(L,t,s,q)
    cap=max(0,q-2*L)
    q-=cap
    longs=[]
    for _ in range(L):
        take=min(2,q)
        longs.append(take)
        q-=take
    assert q==0
    short=[0]*(L+1)
    for i,count in enumerate(longs):
        if count==2 and s>=2:
            short[i]=2
            s-=2
    for i,count in enumerate(longs):
        if count<2:
            short[i]=min(s,6-2*count)
            s-=short[i]
    assert s<=(t-4*cap)//2
    short[-1]=s
    return list(zip(short,[*longs,cap]))


def verify_boundary(t,entry,caps,bulk,bulk_entry,joint):
    L=len(RULERS)
    m=6*L
    K=2*m+4+CAPS[t]
    n=12*L+t
    marks=[]
    for ruler in RULERS:
        a,b,c=(y-x for x,y in zip(ruler,ruler[1:]))
        vals=(a,b,c,a+b,b+c,a+b+c)
        marks.append([0,*(j*K+sign*x for j,sign in LAYERS for x in vals)])
    marks.append([0,*(i*m+b for i,b in cap_forms(t,CAPS[t]))])
    assert sorted(x for group in marks for x in group[1:])==spectrum(n)
    partition=[tuple(sorted(mm[i] for i in tri)) for mm,member in zip(marks,[bulk_entry]*L+[entry])
               for tri in member['partition']]
    placements=[bulk]*L+[caps]
    count=0
    for s,q in profiles(n,2*L+t//4):
        if not eligible(L,t,s,q):continue
        if needs_joint(L,t,s,q):
            joint_marks=[*marks[0],*marks[-1][1:]]
            rows=[tuple(joint_marks[i] for i in tri) for tri in joint]
            assert 0<=(s-1)//2<=L-1
            for i in range(L-1):
                pair=(2 if i<(s-1)//2 else 0,2)
                rows.extend(tuple(marks[i+1][v] for v in tri) for tri in bulk[pair])
        else:
            rows=[tuple(mm[i] for i in tri) for mm,menu,key in zip(marks,placements,allocation(L,t,s,q))
                  for tri in menu[key]]
        verify_literal(n,rows,(s,q),partition)
        count+=1
    return count


def decode(n,partition,code):
    vals=unpack(f'<{n}H',b64decode(code,validate=True))
    return [(v//2,v//2+(b if v%2 else a),v//2+c) for v,(a,b,c) in zip(vals,partition)]


def main():
    if not __debug__:raise RuntimeError("Run without -O to enable certificate checks.")
    data=json.loads(gzip.decompress((HERE/'certificates.json.gz').read_bytes()))
    be=data['bulk']
    bulk=group_cases(be,[(layer,*(sign*x for x in gap)) for layer,sign in LAYERS for gap in GAPS])
    assert set(bulk)==profiles(12,2)-{(1,2)}
    assert set(map(int,data['caps']))==set(CAPS) and {t%12 for t in CAPS}==set(range(12))
    cap_count=boundary=0
    assert set(map(int,data['joint']))=={t for t in CAPS if t%4<2}
    for t,g in CAPS.items():
        entry=data['caps'][str(t)]
        caps=group_cases(entry,cap_forms(t,g))
        assert set(caps)==profiles(t,t//4)
        cap_count+=len(caps)
        joint=data['joint'].get(str(t))
        if joint:
            jb=[(2*j,(4+g)*j,*(sign*u for u in x)) for j,sign in LAYERS for x in GAPS]
            jc=[(z,b,0,0,0) for z,b in cap_forms(t,g)]
            partition=[*be['partition'],*([i+36 for i in tr] for tr in entry['partition'])]
            joint_entry={'cases':{f'1,{t//4+2}':joint},'partition':partition}
            group_cases(joint_entry,[*jb,*jc])
        boundary+=verify_boundary(t,entry,caps,bulk,be,joint)
        assert t//4-t//6>=1
    finite=0
    extra=0
    assert set(map(int,data['finite']))==set(range(1,68))
    for n in range(1,68):
        entry=data['finite'][str(n)]
        part=entry['partition']
        keys={tuple(map(int,k.split(','))) for k in entry['cases']}
        floor=profiles(n,n//6)
        assert keys==profiles(n,n//4)
        for k,code in entry['cases'].items():
            p=tuple(map(int,k.split(',')))
            verify_literal(n,decode(n,part,code),p,part)
        finite+=len(floor)
        extra+=len(keys-floor)
    try:
        shape([[0,1,2],[0,1,3]])
    except AssertionError:pass
    else:raise ValueError("Accepted repeated nonhub vertex")
    print(json.dumps({"regular_profiles":len(bulk),"cap_profiles":cap_count,"joint_profiles":len(data['joint']), "finite_density_profiles":finite,
                      "finite_additional_profiles":extra,"literal_boundary_profiles":boundary,
                      "rejected_vertex_collision":True},indent=2))


if __name__=="__main__":main()
