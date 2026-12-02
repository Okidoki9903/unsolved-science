"""Recompute the local polynomial census and the final two CSS ranks independently."""
from collections import Counter
from math import comb,gcd
from itertools import combinations
from pathlib import Path
import json
import sys
from check_critical import rank, transpose

HERE=Path(__file__).parent


def remainder(a,b):
    while a.bit_length()>=b.bit_length():
        a^=b<<(a.bit_length()-b.bit_length())
    return a


def local():
    records=json.loads((HERE/'local-kernels.json').read_text())
    lookup={(r['a'],r['b'],r['c']):r for r in records['records']}
    qualified=set()
    for h in range(1,60):
        for a in range(1,h+1):
            if h%a:
                continue
            c=h//a
            for b in range(a):
                # x^a=1; x^b*(1+x)^c=1; coincidences in the triple are inadmissible.
                if a==1 or (c==1 and (-b)%a in (0,1)):
                    continue
                u=(1<<a)|1
                v=1^sum((comb(c,j)%2)<<(j+b) for j in range(c+1))
                while v:
                    u,v=v,remainder(u,v)
                dim=u.bit_length()-1
                if 20*dim<3*h:
                    continue
                key=(a,b,c)
                qualified.add(key)
                record=lookup[key]
                basis=list(map(lambda x:int(x,16),record['basis']))
                assert dim==rank(basis)==len(basis)==record['nullity']
                for w in basis:
                    shifted=w
                    for idx in range(h):
                        if (w>>idx)&1:
                            x,y=idx%a,idx//a
                            shifted^=1<<(y*a+(x+1)%a)
                            shifted^=1<<(((y+1)%c)*a+(x-(b if y+1==c else 0))%a)
                    assert shifted==0
                assert [w.bit_count() for w in basis]==record['basis_weights']
    assert qualified==set(lookup)
    print('Local polynomial nullities and witness bases matched for all 40 qualifying lattices.',flush=True)


def test_row(row,table,pairs):
    h,t=row['h'],row['index']
    order=len(table)
    j=order//t
    generator=row['stabilizer_generator']
    powers=[0]
    for _ in range(1,j):
        powers.append(table[powers[-1]][generator])
    inc=(h//j)*row['embedding']
    # Identify (z,s^a*k) with (z+a*inc,k) directly on H x K.
    label={}
    reps=[]
    for z in range(h):
        for k in range(order):
            if (z,k) not in label:
                ix=len(reps)
                reps.append((z,k))
                for a,s in enumerate(powers):
                    label[(z-a*inc)%h,table[s][k]]=ix
    n=h*t
    assert len(reps)==n
    A=[sum(1<<label[(z+m)%h,k] for m in row['a']) for z,k in reps]
    AT=transpose(A,n)
    perms=[[1<<label[z,table[k][g]] for z,k in reps] for g in range(order)]
    back=[transpose(p,n) for p in perms]
    freq=Counter()
    for x,y in pairs:
        B=[u^v^w for u,v,w in zip(perms[0],perms[x],perms[y])]
        BT=[u^v^w for u,v,w in zip(back[0],back[x],back[y])]
        k=2*n-rank([u | (v<<n) for u,v in zip(A,B)])-rank([v | (u<<n) for v,u in zip(BT,AT)])
        freq[k]+=1
    assert dict(freq)=={int(k):v for k,v in row['dimension_histogram'].items()}


def generated_pairs(table):
    n=len(table)
    for x,y in combinations(range(1,n),2):
        if table[x][y]==table[y][x]:
            continue
        group={0}
        while True:
            nextset=group | {table[s][v] for s in (x,y) for v in group}
            if nextset==group:
                break
            group=nextset
        if len(group)==n:
            yield x,y


def main():
    local()
    rows=json.loads((HERE/'orbit-results.json').read_text())['records']
    groups=json.loads(Path(sys.argv[1]).read_text())
    for g in groups:
        selected=[r for r in rows if r['group']==[g['order'],g['id']]]
        if not selected:
            continue
        table=g['table']
        pairs=list(generated_pairs(table))
        for row in selected:
            test_row(row,table,pairs)
    print('All 63,840 full CSS rank pairs match the compressed computation.')


if __name__=='__main__':
    main()
