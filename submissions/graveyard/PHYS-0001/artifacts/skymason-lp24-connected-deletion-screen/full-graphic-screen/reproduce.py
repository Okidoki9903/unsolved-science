#!/usr/bin/env python3
"""Full binary replay of the residual-cycle obstruction."""
import json, math
from collections import deque
from itertools import product

def rank_basis(rows, order='low'):
    p={}
    for x in rows:
        while x:
            j=(x&-x).bit_length()-1 if order=='low' else x.bit_length()-1
            if j not in p:
                p[j]=x
                break
            x^=p[j]
    return p

def controls():
    p=11;m=5
    def met(x,y):
        a,b=divmod(x,m);c,d=divmod(y,m)
        return (a+pow(3,b,p)*c)%p*m+(b+d)%m
    yield 'published C11:C5',55,met,[0,7,18,50],[0,37,2,26]
    for s in (2,4,8,16,32):
        def dih(x,y):
            pairs=x//4,y//4
            b,c=(x//2)%2,(y//2)%2
            return ((pairs[0]+(-1 if b else 1)*pairs[1])%s)*4+2*(b^c)+((x^y)&1)
        yield f'D({2*s}) x C2',4*s,dih,[0,4,2,1],[0,5,2,1]
    for s in (3,5,7):
        def cube(x,y):
            return sum(((x//(s**i)+y//(s**i))%s)*(s**i) for i in range(3))
        yield f'C{s}^3',s**3,cube,[0,1,s,s*s],[0,1,s,s*s]

def comps(edges,n):
    adj=[[] for _ in range(n)]
    for _,u,v in edges:
        adj[u].append(v);adj[v].append(u)
    seen=set(); c=0
    for v in range(n):
        if v in seen: continue
        seen.add(v); q=[v]; c+=1
        for u in q:
            for z in adj[u]:
                if z not in seen:seen.add(z);q.append(z)
    return c

def shortest(edges,n):
    adj=[[] for _ in range(n)]
    for j,u,v in edges:
        adj[u].append((v,j));adj[v].append((u,j))
    best=None
    for j,u,v in edges:
        dist={u:0};mask={u:0};q=deque([u])
        while q and v not in mask:
            w=q.popleft()
            if best and dist[w]+2>=best.bit_count():
                continue
            for z,i in adj[w]:
                if i!=j and z not in mask:
                    dist[z]=dist[w]+1;mask[z]=mask[w]|(1<<i);q.append(z)
        if v in mask:
            got=mask[v]|(1<<j)
            if best is None or got.bit_count()<best.bit_count():best=got
    return best

def screen(H,G,n,edges,c):
    N=n//20
    heavy=((1<<n)-1)^((1<<(16*N))-1)
    hr,gr=len(rank_basis(H,'high')),len(rank_basis(G,'high'))
    p=rank_basis(G,'high')
    # The high-bit order considers all check-check columns before VV.
    a=sum(i>=16*N for i in p)
    assert a==len(rank_basis([g&heavy for g in G]))==4*N-2*c
    rem=[e for e in edges if e[0] not in p]
    residual_mask=sum(1<<j for j,_,_ in rem)
    r=len(rem)-len(rank_basis([h&residual_mask for h in H]))
    assert r==comps(rem,8*N)+len(rem)-8*N
    assert r==12*N+2*c-gr and r>=4*N+2*c
    w=shortest(rem,8*N)
    assert w and not w&~residual_mask
    assert all((h&w).bit_count()%2==0 for h in H)
    assert len(rank_basis(G+[w]))==len(rank_basis(G))+1
    assert w.bit_count()<=2+2*math.log2(8*N)
    return dict(radius_bound=math.floor(2+2*math.log2(8*N)),r=r,weight=w.bit_count(),
                support=[i for i in range(n) if w>>i&1],hx_rank=hr,hz_rank=gr)

def run(label,N,mul,aa,bb):
    a=[[mul(l,g) for g in range(N)] for l in aa]
    b=[[mul(g,l) for g in range(N)] for l in bb]
    assert all(a[i][b[j][g]]==b[j][a[i][g]] for i,j,g in product(range(4),range(4),range(N)))
    fa=[(i*N+g,g,N+a[i][g]) for i,g in product(range(4),range(N))]
    fb=[(i*N+g,g,N+b[i][g]) for i,g in product(range(4),range(N))]
    ca,cb=comps(fa,2*N),comps(fb,2*N)
    old=[[comps([e for e in f if e[0]//N!=color],2*N) for color in range(4)] for f in (fa,fb)]
    A=[]; B=[]; X=[0]*(8*N);Z=[0]*(8*N)
    n=20*N
    for i,j,g in product(range(4),range(4),range(N)):
        q=(4*i+j)*N+g
        xa,xb=(2*j)*N+g,(2*j+1)*N+a[i][g]
        za,zb=(2*i)*N+g,(2*i+1)*N+b[j][g]
        A.append((q,xa,xb)); B.append((q,za,zb))
        for t in (xa,xb):X[t]|=1<<q
        for t in (za,zb):Z[t]|=1<<q
    for u,v,g in product(range(2),range(2),range(N)):
        q=(16+2*u+v)*N+g
        for i in range(4):
            g2=b[i].index(g) if v else g
            X[(2*i+u)*N+g2]|=1<<q
            g2=a[i].index(g) if u else g
            Z[(2*i+v)*N+g2]|=1<<q
    assert set(map(int.bit_count,X+Z))=={6}
    zin=[0]*n
    for i,z in enumerate(Z):
        while z:
            bit=z&-z;z^=bit
            zin[bit.bit_length()-1]|=1<<i
    for x in X:
        syn=0
        while x:
            bit=x&-x;x^=bit
            syn^=zin[bit.bit_length()-1]
        assert not syn
    rz=screen(X,Z,n,A,ca);rx=screen(Z,X,n,B,cb)
    k=n-rz['hx_rank']-rz['hz_rank']
    assert k>=4*N
    if label.startswith('published'):
        assert k==226 and rx['weight']==rz['weight']==8
    else:
        assert ca==cb==1 and min(old[0]+old[1])>1
    return dict(label=label,n=n,k=k,old_color_deletion_component_counts=old,
                d_X_upper_witness=rx,d_Z_upper_witness=rz)


def mixed(N):
    # A: two-evaluation-row graph factor; B: 3x4 array of identities.
    n=18*N; X=[0]*(8*N); Z=[0]*(9*N); edges=[]
    for i,j,g in product(range(3),range(4),range(N)):
        q=(4*i+j)*N+g
        u,v=(2*j)*N+g,(2*j+1)*N+(g+i)%N
        for x in (u,v): X[x]|=1<<q
        for b in range(3): Z[(3*i+b)*N+g]|=1<<q
        edges.append((q,u,v))
    for u,b,g in product(range(2),range(3),range(N)):
        q=(12+3*u+b)*N+g
        for j in range(4): X[(2*j+u)*N+g]|=1<<q
        for i in range(3): Z[(3*i+b)*N+(g-u*i)%N]|=1<<q
    assert set(map(int.bit_count,X+Z))=={6}
    assert all(not ((x&z).bit_count()%2) for x in X for z in Z)
    k=n-len(rank_basis(X))-len(rank_basis(Z))
    assert k==3*N+5 and 20*k>=3*n
    p=rank_basis(Z,'high')
    rem=[e for e in edges if e[0] not in p]
    r=len(rem)-8*N+comps(rem,8*N)
    assert r>=k-3
    w=shortest(rem,8*N)
    assert w and all(not ((x&w).bit_count()%2) for x in X)
    assert len(rank_basis(Z+[w]))==len(rank_basis(Z))+1
    return dict(n=n,k=k,r_Z=r,d_Z_upper=w.bit_count(),
                support=[i for i in range(n) if w>>i&1])

if __name__=='__main__':
    print(json.dumps(dict(two_by_four=[run(*args) for args in controls()],
                          mixed_graph_factor=[mixed(N) for N in (11,23,47)]),indent=2))
