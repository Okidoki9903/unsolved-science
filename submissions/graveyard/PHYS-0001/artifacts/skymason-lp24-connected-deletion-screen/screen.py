"""Deterministic 2x4 nonabelian lifted-product short-distance screen, standard library only."""
from collections import deque
from itertools import product
import json
import random

def canon(m, p):
    return min(m, tuple((-x) % p for x in m))

def group(p):
    el = sorted({canon((a,b,c,d),p) for a,b,c,d in product(range(p),repeat=4)
                 if (a*d-b*c)%p==1})
    ind = {m:i for i,m in enumerate(el)}
    e = ind[canon((1,0,0,1),p)]
    def mul(x,y):
        a,b,c,d=el[x]; w,z,u,v=el[y]
        return ind[canon(((a*w+b*u)%p,(a*z+b*v)%p,
                          (c*w+d*u)%p,(c*z+d*v)%p),p)]
    return el,e,mul

def graph(perms, omit=None):
    n=len(perms[0]); adj=[[] for _ in range(2*n)]
    for i,q in enumerate(perms):
        if i==omit: continue
        for g,y in enumerate(q):
            a,b=g,n+y; edge=i*n+g
            adj[a].append((b,edge)); adj[b].append((a,edge))
    return adj

def bfs(adj,s,t=None):
    prev={s:(s,-1)}; queue=deque([s])
    while queue:
        u=queue.popleft()
        if u==t: break
        for v,edge in adj[u]:
            if v not in prev:
                prev[v]=(u,edge); queue.append(v)
    return prev

def trace(prev,t):
    out=[]
    while prev[t][0]!=t:
        t,e=prev[t]; out.append(e)
    return out

def girth_cycle(adj):
    # BFS every root; distinct parent edges also handle parallel edges.
    best=None
    for s in range(len(adj)):
        dist={s:0}; prev={s:(s,-1)}; q=deque([s])
        while q:
            u=q.popleft(); depth=dist[u]
            if best is not None and 2*depth>=len(best): continue
            for v,e in adj[u]:
                if v not in dist:
                    dist[v]=depth+1; prev[v]=(u,e); q.append(v)
                elif e!=prev[u][1] and e!=prev[v][1]:
                    cand=set(trace(prev,u))^set(trace(prev,v))^{e}
                    if best is None or len(cand)<len(best):
                        best=sorted(cand)
        if best is not None and len(best)==2: break
    assert best
    return best

def one_through(perms,c,g):
    n=len(perms[0]); a=g; b=n+perms[c][g]
    last=bfs(graph(perms,c),a,b)
    return trace(last,b)+[c*n+g]

def witness(a,b,c,d):
    n=len(a[0])
    ca=girth_cycle(graph(a)); cb=girth_cycle(graph(b))
    i,g=divmod(ca[0],n)
    z={(ii,c,gg) for ii,gg in (divmod(e,n) for e in ca)}
    x={(i,j,gg) for j,gg in (divmod(e,n) for e in one_through(b,c,g))}
    j,g=divmod(cb[0],n)
    xx={(d,jj,gg) for jj,gg in (divmod(e,n) for e in cb)}
    zz={(ii,j,gg) for ii,gg in (divmod(e,n) for e in one_through(a,d,g))}
    assert z&x=={(i,c,ca[0]%n)}
    assert zz&xx=={(d,j,g)}
    for zs,xs in ((z,x),(zz,xx)):
        sz=set(); sx=set()
        for i,j,g in zs: sz^={(0,j,g),(1,j,a[i][g])}
        for i,j,g in xs: sx^={(i,0,g),(i,1,b[j][g])}
        assert not sz and not sx
    return [[sorted(z),sorted(x)],[sorted(zz),sorted(xx)]]

def rank(rows):
    p={}
    for x in rows:
        while x:
            lead=x.bit_length()
            if lead not in p:
                p[lead]=x
                break
            x^=p[lead]
    return len(p)

def matrices(a,b):
    n=len(a[0]); hx=[0]*(8*n); hz=[0]*(8*n)
    ai=[sorted(range(n),key=q.__getitem__) for q in a]; bi=[sorted(range(n),key=q.__getitem__) for q in b]
    for i,j,g in product(range(4),range(4),range(n)):
        q=1<<((4*i+j)*n+g)
        hx[j*n+g]^=q; hx[(4+j)*n+a[i][g]]^=q
        hz[(2*i)*n+g]^=q; hz[(2*i+1)*n+b[j][g]]^=q
    for u,v,g in product(range(2),range(2),range(n)):
        q=1<<((16+2*u+v)*n+g)
        for j in range(4):
            h=g if v==0 else bi[j][g]
            hx[(4*u+j)*n+h]^=q
        for i in range(4):
            h=g if u==0 else ai[i][g]
            hz[(2*i+v)*n+h]^=q
    assert set(map(int.bit_count,hx+hz))=={6}
    by_q=[set() for _ in range(20*n)]
    for i,r in enumerate(hz):
        while r:
            bit=r&-r; r^=bit
            by_q[bit.bit_length()-1].add(i)
    for r in hx:
        odd=set()
        while r:
            bit=r&-r; r^=bit
            odd^=by_q[bit.bit_length()-1]
        assert not odd
    return 20*n-rank(hx)-rank(hz)

def main():
    rng=random.Random(20261203); results=[]
    for p in (5,7,11,13):
        el,e,mul=group(p); n=len(el)
        trials=0; qualified=0
        while qualified<6:
            trials+=1
            aa=[e]+rng.sample(range(n),3); bb=[e]+rng.sample(range(n),3)
            a=[[mul(l,g) for g in range(n)] for l in aa]
            b=[[mul(g,l) for g in range(n)] for l in bb]
            d=next((c for c in range(4) if len(bfs(graph(a,c),0))==2*n),None)
            c=next((c for c in range(4) if len(bfs(graph(b,c),0))==2*n),None)
            if c is None or d is None: continue
            w=witness(a,b,c,d)
            k=matrices(a,b)
            assert k>=4*n
            results.append(dict(prime=p,n=20*n,k_gt_eq=4*n,k_exact=k,trial=trials,
                                A=[el[l] for l in aa],B=[el[l] for l in bb],
                                deleted_A=d,deleted_B=c,d_Z_upper=len(w[0][0]),
                                d_X_upper=len(w[1][1]),pairs=w))
            qualified+=1
    print(json.dumps(results,separators=(',',':')))

if __name__=='__main__':main()
