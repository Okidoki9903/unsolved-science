"""Physical distance certificate for a cyclic Pauli array, with no source-cover assumptions."""
from itertools import combinations
from pathlib import Path
import json,sys

ALPHABET = 'IXZY'


def layer_pivots(rows):
    piv={}
    for word in rows:
        residual=remainder(word,piv)
        if residual:
            piv[residual.bit_length()-1]=residual
    return piv


def remainder(v,piv):
    while v and (v.bit_length()-1) in piv:
        v^=piv[v.bit_length()-1]
    return v


def physical_certificate(rows,p,limit=6):
    n=len(rows[0]);m=len(rows);mask=(1<<n)-1
    def physical_word(r):
        return sum(((a&1)<<j)|((a>>1)<<(j+n)) for j,x in enumerate(r) for a in [ALPHABET.index(x)])
    def check(a,b):
        return (((a&mask)&(b>>n))^((b&mask)&(a>>n))).bit_count()%2
    stabilizers=[physical_word(r) for r in rows]
    assert all(check(u,v)==0 for u,v in combinations(stabilizers,2))
    base=layer_pivots(stabilizers)
    # Verify that translation in every data block preserves the full check space.
    def shift(h):
        result=0
        for start in range(0,2*n,p):
            block=(h>>start)&((1<<p)-1)
            shifted=((block<<1)&((1<<p)-1))|(block>>(p-1))
            result|=(shifted<<start)
        return result
    assert n%p==0 and all(remainder(shift(h),base)==0 for h in stabilizers)
    def literal(v):
        return ''.join(ALPHABET[((v>>j)&1)+2*((v>>(n+j))&1)] for j in range(n))
    def syndrome(v):
        return sum(check(v,w)<<i for i,w in enumerate(stabilizers))
    singles=[]
    for q in range(n):
        row=[]
        for x,z in ((1,0),(0,1),(1,1)):
            v=(x<<q)|(z<<(n+q))
            row.append((syndrome(v),v))
        singles.append(row)
    low={0:0}; duplicates={}; checked=1; minimal=None
    def record(v):
        nonlocal minimal
        if not remainder(v,base):return
        weight=((v&mask)|(v>>n)).bit_count()
        if minimal is None or weight<minimal[0]:minimal=(weight,v)
    def add_low(s,v):
        nonlocal checked
        if s in low:
            record(low[s]^v)
            for previous in duplicates.get(s,()):record(previous^v)
            duplicates.setdefault(s,[]).append(v)
        else:low[s]=v
        checked+=1
    for row in singles:
        for s,v in row:add_low(s,v)
    for a,b in combinations(singles,2):
        for sa,va in a:
            for sb,vb in b:add_low(sa^sb,va^vb)
    result=dict(n=n,k=n-len(base),checks=m,rank=len(base),check_weights=sorted({sum(c!='I' for c in row) for row in rows}),
                max_qubit_incidence=max(sum(row[q]!='I' for row in rows) for q in range(n)),
                errors_through_weight_two=checked,distinct_syndromes_through_weight_two=len(low))
    def finish():
        if minimal:
            w,v=minimal
            assert syndrome(v)==0 and remainder(v,base)
            result.update(distance=w,logical=literal(v))
        else:
            result.update(lower_distance=limit+1)
        return result
    if minimal or limit<=4:return finish()

    def triples(anchor_only):
        for i,j,k in combinations(range(n),3):
            if anchor_only and i%p and j%p and k%p:continue
            for si,vi in singles[i]:
                for sj,vj in singles[j]:
                    s=si^sj;v=vi^vj
                    for sk,vk in singles[k]:yield s^sk,v^vk
    anchor_count=0
    for s,v in triples(True):
        anchor_count+=1
        if s in low:
            record(v^low[s])
            if minimal:break
    result['anchored_triples_tested_for_weight_five']=anchor_count
    if minimal or limit<=5:return finish()
    anchor={}
    for s,v in triples(True):
        if s in anchor:
            record(anchor[s]^v)
            if minimal:return finish()
        else:anchor[s]=v
    count=0
    for s,v in triples(False):
        count+=1
        if s in anchor:
            record(anchor[s]^v)
            if minimal:break
    result['triples_tested_for_weight_six']=count
    return finish()


if __name__=='__main__':
    document=json.loads(Path(sys.argv[1]).read_text())
    prime=int(sys.argv[2])
    data=[physical_certificate(record['rows'],prime) for record in document['examples']]
    print(json.dumps(data,indent=2))
