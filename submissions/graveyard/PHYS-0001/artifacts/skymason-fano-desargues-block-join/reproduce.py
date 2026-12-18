#!/usr/bin/env python3
from itertools import combinations,product
from collections import Counter
import json,random

F=[7,28,42,49,73,82,100]
D=[7,25,42,52,193,322,388,584,656,800]
BASE={'F':F,'D':D}

def red(w,p):
    while w and w.bit_length()-1 in p:w^=p[w.bit_length()-1]
    return w

def basis(rows):
    p={}
    for x in rows:
        z=red(x,p)
        if z:p[z.bit_length()-1]=z
    return p

def tr(R):
    return [sum(1<<i for i,r in enumerate(R) if r>>j&1) for j in range(len(R))]

def support(r):
    out=[]
    while r:
        b=r&-r;r^=b;out.append(b.bit_length()-1)
    return out

def closed(x,R):
    return all(not ((r&x).bit_count()%2) for r in R)

def vec(coords):
    return sum(1<<i for i in coords)

def check_base():
    out={}
    for tag,R in BASE.items():
        u={}
        for s,H in (('kernel',R),('transpose',tr(R))):
            k=[x for x in range(1,1<<len(H)) if closed(x,H)]
            assert min(x.bit_count() for x in k)==4
            # Unit classes are all nonzero in the opposite quotient.
            assert all(any(x>>j&1 for x in k) for j in range(len(H)))
            # A touched coordinate can be avoided by a weight-four kernel word.
            u[s]=[next(x for x in k if x.bit_count()==4 and not (x>>j&1))
                  for j in range(len(H))]
        out[tag]=u
    return out

def dist4_factor(R):
    n=len(R); C=tr(R)
    assert len(set(C))==n and set(map(int.bit_count,C))=={3}
    tab={}
    for i,j in combinations(range(n),2):
        s=C[i]^C[j]
        if s in tab:
            w=vec((i,j))^tab[s]
            assert w.bit_count()==4 and closed(w,R)
            return w
        tab[s]=vec((i,j))
    return None

def connected(R):
    reach=1; old=0
    while old!=reach:
        old=reach
        for r in R:
            if r&reach:reach|=r
    return reach.bit_count()==len(R)

def glue(tags,links,rng):
    bases=[BASE[tag] for tag in tags]
    H0=[];offs=[]
    E=[];t=len(tags)
    for R in bases:
        o=len(H0);offs.append(o)
        E.append([(o+i,o+j) for i,r in enumerate(R) for j in support(r)])
        H0.extend(r<<o for r in R)
    H=H0.copy()
    U=[];V=[];spans=[]
    for a,b in links:
        ia=rng.randrange(len(E[a]));ib=rng.randrange(len(E[b]))
        i,j=E[a].pop(ia);p,q=E[b].pop(ib)
        assert H[i]>>j&1 and H[p]>>q&1 and not (H[i]>>q&1 or H[p]>>j&1)
        H[i]^=vec((j,q));H[p]^=vec((j,q))
        U.append(vec((i,p)));V.append(vec((j,q)))
        spans.append((i,j,p,q))
    length=len(H)
    assert set(map(int.bit_count,H+tr(H)))=={3}
    assert len(set(H))==len(set(tr(H)))==length
    # Rank computations in the parent quotient spaces.
    co0=basis(tr(H0)); ro0=basis(H0)
    ru=len(basis(list(co0.values())+U))-len(co0)
    rv=len(basis(list(ro0.values())+V))-len(ro0)
    hr=len(basis(H))
    assert connected(H)
    assert ru>=t-1 and rv>=t-1
    assert hr>=len(ro0)+ru+rv-len(links)
    if len(links)==t-1:
        assert ru==rv==t-1 and hr==len(ro0)+t-1
    return H,dict(tags=tags,switches=spans,n=length,rank=hr,
                  nullity=length-hr,rank_U_quot=ru,rank_V_quot=rv)

def product_code(A,B):
    a,b=len(A),len(B);n=2*a*b
    At,Bt=tr(A),tr(B)
    X=[vec([i*b+j for i in support(A[u])]+[a*b+u*b+v for v in support(Bt[j])])
       for u,j in product(range(a),range(b))]
    Z=[vec([i*b+j for j in support(B[v])]+[a*b+u*b+v for u in support(At[i])])
       for i,v in product(range(a),range(b))]
    assert set(map(int.bit_count,X+Z))=={6}
    assert all(not((x&z).bit_count()%2) for x in X for z in Z)
    assert all(len(set(cols))==n and set(map(int.bit_count,cols))=={3}
               for cols in ([vec([i for i,r in enumerate(H) if r>>j&1])
                             for j in range(n)] for H in (X,Z)))
    ra,rb=len(basis(A)),len(basis(B))
    zx,zz=basis(X),basis(Z)
    k=n-len(zx)-len(zz)
    assert k==2*(a-ra)*(b-rb)
    representatives=[]
    for S,T,H,J,swap in ((A,B,X,zz,False),(B,A,Z,zx,True)):
        u=dist4_factor(S)
        ts=basis(tr(T))
        j=next(j for j in range(len(T)) if red(1<<j,ts))
        w=vec([(j*b+i if swap else i*b+j) for i in support(u)])
        assert closed(w,H) and red(w,J) and w.bit_count()==4
        representatives.append(support(w))
    return dict(n=n,k=k,d=4,Z_X=representatives)

def main():
    rng=random.Random(238041)
    std=check_base()
    trees=[]
    for t in (2,3,4,6,8,12,16,24,32,48,64):
        for style in ('path','binary','random'):
            links=[((i-1 if style=='path' else (i-1)//2 if style=='binary' else rng.randrange(i)),i)
                   for i in range(1,t)]
            tags=''.join(rng.choice('FD') for _ in range(t))
            H,r=glue(tags,links,rng)
            assert r['nullity']==sum(3 if c=='F' else 4 for c in tags)-(t-1)
            r.update(style=style,d_kernel=4,X_kernel_support=support(dist4_factor(H)),
                     Z_kernel_support=support(dist4_factor(tr(H))))
            trees.append(r)
    products=[]
    for tags in ('FF','FD','DD'):
        H,r=glue(tags,[(0,1)],rng)
        p=product_code(H,F)
        assert 20*p['k']>=3*p['n']
        products.append(dict(gluing=r,product=p))
    # Leave the slowest negative cases at small/medium size. Dense block
    # switch graphs stress the bound beyond trees rather than proving a census.
    dense=[]
    for t in (6,10,16,24,40,64):
        allpairs=list(combinations(range(t),2))
        for count in (t,3*t//2,2*t,3*t):
            for _ in range(6):
                links=[(i-1,i) for i in range(1,t)]
                avail=[e for e in allpairs if e not in links]
                links+=rng.sample(avail,min(count-len(links),len(avail)))
                H,r=glue('F'*t,links,rng)
                w=dist4_factor(H)
                wt=dist4_factor(tr(H))
                r.update(s=len(links),d4_kernel=None if w is None else support(w),
                         d4_transpose=None if wt is None else support(wt))
                dense.append(r)
    print(json.dumps(dict(base_checks=std,tree_controls=trees,rate_qualified_products=products,
                          dense_controls=dense),indent=2))

if __name__=='__main__':main()
