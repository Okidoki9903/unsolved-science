"""Test the possible H x K orbits left by the dimension and prime-index bounds."""
from collections import Counter
from itertools import combinations
from math import gcd
from pathlib import Path
import json
import sys
from extensions import motifs, add


def cyclic(table,x):
    powers=[0]
    y=x
    while y:
        powers.append(y)
        y=table[y][x]
    return powers


def generates(table,x,y):
    reached={0}
    todo=[0]
    while todo:
        g=todo.pop()
        for nxt in (table[g][x],table[g][y]):
            if nxt not in reached:
                reached.add(nxt)
                todo.append(nxt)
    return len(reached)==len(table)


def subgroups(table,j):
    inverse=[row.index(0) for row in table]
    seen=set()
    for x in range(len(table)):
        powers=cyclic(table,x)
        if len(powers)!=j or frozenset(powers) in seen:
            continue
        for g in range(len(table)):
            seen.add(frozenset(table[table[g][v]][inverse[g]] for v in powers))
        yield powers


def orbit(table,h,powers,phi):
    j=len(powers)
    reps=[]
    label={}
    for g in range(len(table)):
        if g in label:
            continue
        reps.append(g)
        for i,s in enumerate(powers):
            label[table[s][g]]=(i*(h//j)*phi%h,len(reps)-1)
    return [[label[table[g][y]] for g in reps] for y in range(len(table))]


def screen(h,t,data,pairs,induced,coeffs):
    pts,basis=coeffs
    mask=(1<<h)-1
    def rot(w,i):
        return ((w<<i)|(w>>(h-i))) & mask
    maps=[[rot(w,delta)<<(dest*h) for delta,dest in action for w in basis] for action in induced]
    freq=Counter()
    for x,y in pairs:
        span={}
        for a,b,c in zip(maps[0],maps[x],maps[y]):
            add(a^b^c,span)
        k=2*(t*len(basis)-len(span))
        freq[k]+=1
    return {**data,'a':list(pts),'n':2*h*t,'dimension_histogram':dict(sorted(freq.items()))}


def run(groups):
    rows=[]
    for group in groups:
        if group['abelian']:
            continue
        table=group['table']
        n=len(table)
        pairs=[(x,y) for x,y in combinations(range(1,n),2)
               if table[x][y]!=table[y][x] and generates(table,x,y)]
        for h,indices in ((15,(3,5,7)),(21,(3,))):
            for t in indices:
                if n%t or h%(n//t):
                    continue
                for powers in subgroups(table,n//t):
                    for phi in range(1,len(powers)+1):
                        if gcd(phi,len(powers))!=1:
                            continue
                        induced=orbit(table,h,powers,phi)
                        record=dict(h=h,index=t,group=[n,group['id']],stabilizer_generator=powers[1] if len(powers)>1 else 0,embedding=phi)
                        for coeffs in motifs(h):
                            rows.append(screen(h,t,record,pairs,induced,coeffs))
    tests=sum(sum(r['dimension_histogram'].values()) for r in rows)
    survivors=sum(count for r in rows for k,count in r['dimension_histogram'].items() if 20*k>=3*r['n'])
    return dict(presentations=len(groups),blocks=len(rows),tests=tests,rate_qualified=survivors,records=rows)


if __name__=='__main__':
    result=run(json.loads(Path(sys.argv[1]).read_text()))
    Path(__file__).with_name('orbit-results.json').write_text(json.dumps(result,indent=2)+'\n')
    print({k:v for k,v in result.items() if k!='records'})
    print(sorted({(r['h'],r['index'],max(r['dimension_histogram']),r['n']) for r in result['records']}))
