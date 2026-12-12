"""Verify exact quotients and the resulting CSS code by independent Python arithmetic."""
import collections,itertools,json,sys
from functools import lru_cache
from pathlib import Path
P=json.loads(Path("presentation.json").read_text())
C=json.loads(Path("construction.json").read_text())
def make(p):
    line=next(x for x in Path(f"PSL{p}.txt").read_text().splitlines() if x.startswith("ONTO"))
    source=list(map(int,line.split()[1:17]))
    def norm(a):
        a=tuple(x%p for x in a); return min(a,tuple(-x%p for x in a))
    @lru_cache(maxsize=None)
    def mul(x,y):
        a,b,c,d=x;e,f,g,h=y
        return norm((a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h))
    def inv(x):a,b,c,d=x;return norm((d,-b,-c,a))
    unit=norm((1,0,0,1))
    g={int(j):norm(source[4*i:4*i+4]) for i,j in enumerate(P['active'])}
    def ev(w,vs):
        v=unit
        for i in w:
            u=vs[abs(i)];v=mul(v,u if i>0 else inv(u))
        return v
    base={int(i):ev(w,g) for i,w in P["edge_mapping"].items()}
    assert all(ev(w,base)==unit for w in P["raw_relators"])
    assert all(base[i]==unit for i in P["tree"])
    group=[unit];seen={unit}
    for x in group:
        for v in g.values():
            y=mul(x,v)
            if y not in seen:seen.add(y);group.append(y)
    N=p*(p*p-1)//2
    assert len(group)==N
    pos={v:i for i,v in enumerate(group)}
    n=19*N; H=[]
    for rowType in (range(8),range(8,16)):
        h=[]
        for i in rowType:
            edges=[(node-16,base[int(j)]) for j,(r,node,*_) in P["edge_list"].items() if r==i]
            assert len(edges)==6
            for x in group:
                h.append(tuple(b*N+pos[mul(x,v)] for b,v in edges))
        assert all(len(set(row))==6 for row in h);H.append(h)
    cnt=collections.Counter()
    for i,row in enumerate(H[1]):
        for k in row:cnt[k]+=1
    Opp=collections.defaultdict(list)
    for j,r in enumerate(H[1]):
        for u in r:Opp[u].append(j)
    defects=0
    for r in H[0]:
        s=set()
        for u in r:
            for k in Opp[u]:
                if k in s:s.remove(k)
                else:s.add(k)
        defects+=len(s)
    assert defects==0
    def rk(rows):
        basis={}
        for r in rows:
            x=sum(1<<k for k in r)
            while x:
                j=x.bit_length();q=basis.get(j)
                if q is None:basis[j]=x;break
                x^=q
        return len(basis)
    ranks=list(map(rk,H));k=n-sum(ranks)
    verify=dict(p=p,N=N,n=n,k=k,ranks=ranks,rate=k/n,weight=6,commutation_violations=defects,connected=True,images={j:v for j,v in g.items()},edge_labels=base)
    Path(f'psl{p}-result.json').write_text(json.dumps(verify,indent=2)+'\n')
    Path(f'psl{p}-matrix-sparse.json').write_text(json.dumps(H,separators=(',',':'))+'\n')
    print({a:verify[a] for a in ('p','N','n','k','ranks','rate','weight','commutation_violations','connected')},flush=True)
    return verify,H
if __name__=='__main__':
 for p in map(int,sys.argv[1:]):make(p)
