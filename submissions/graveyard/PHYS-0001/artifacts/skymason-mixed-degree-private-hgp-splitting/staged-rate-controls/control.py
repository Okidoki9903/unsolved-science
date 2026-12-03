"""Exact finite CSS control for the staged-splitting budget."""
from collections import Counter
from itertools import product
from random import Random
import json
from tree_budget import optimum

def sites(x):
 while x:
    b=x&-x
    yield b.bit_length()-1
    x^=b

def rank(rows):
 p={}
 for v in rows:
    while v:
       k=v.bit_length()-1
       if k not in p:
          p[k]=v
          break
       v^=p[k]
 return len(p)

def classical(B,m,n,seed):
    rng=Random(seed)
    while True:
        stubs=[i for i in range(m) for j in range(B)]
        rng.shuffle(stubs)
        if any(len(set(stubs[3*j:3*j+3]))!=3 for j in range(n)):continue
        H=[0]*m
        for j in range(n):
            for i in stubs[3*j:3*j+3]: H[i]|=1<<j
        if rank(H)==m:
            assert {h.bit_count() for h in H}=={B}
            return H

def switches(B,n,seed):
    m=3*n//B
    assert n*3==m*B and m>=4
    rng=Random(seed)
    cols=[{(3*j+t)%m for t in range(3)} for j in range(n)]
    for passes in range(100):
        for _ in range(80*n):
            i,j=rng.sample(range(n),2)
            a=rng.choice(sorted(cols[i])); b=rng.choice(sorted(cols[j]))
            if a in cols[j] or b in cols[i]:continue
            cols[i].remove(a);cols[j].remove(b);cols[i].add(b);cols[j].add(a)
        h=[sum(1<<i for i,c in enumerate(cols) if j in c) for j in range(m)]
        assert {r.bit_count() for r in h}=={B}
        if rank(h)==m:return h
    raise RuntimeError('No full rank seed in sampling budget')

def rectangle(A,B,n1,n2):
    m1,m2=len(A),len(B); block=n1*n2
    x=[sum(1<<(n2*u+j) for u in sites(A[i]))|
       sum(1<<(block+i*m2+v) for v,r in enumerate(B) if r>>j&1)
       for i,j in product(range(m1),range(n2))]
    z=[sum(1<<(n2*i+v) for v in sites(B[j]))|
       sum(1<<(block+u*m2+j) for u,r in enumerate(A) if r>>i&1)
       for i,j in product(range(n1),range(m2))]
    return x,z,n1*n2+m1*m2

def saturation_screen(x,z):
    # A weight-six X row cannot acquire a fresh Z-splitting qubit without
    # breaking the X cap. Its two sites in an extended Z row must stay in
    # the same piece of the second-stage private tree.
    sat=[u for u in x if u.bit_count()==6]; maxes=[]
    for v in z:
        comp={j:{j} for j in sites(v)}
        for u in sat:
            points=list(sites(u&v))
            assert len(points) in (0,2)
            if points:
                a,b=points
                t=comp[a]|comp[b]
                for j in t:comp[j]=t
        maxes.append(max(map(len,comp.values())))
    return dict(saturated_X_rows=len(sat),overfive_Z_rows=sum(u>5 for u in maxes),
                max_component_hist=dict(Counter(maxes)))


def both(A,B,n1,n2):
    X,Z,N=rectangle(A,B,n1,n2)
    orig=summary(N,X,Z)
    cut,aux,T=optimum(3,A[0].bit_count())
    x,z,V=stage(X,Z,N,[T]*len(X),n1*n2)
    a1=summary(V,x,z)
    assert V-N==aux*len(X)
    assert sum(u.bit_count()-v.bit_count() for u,v in zip(z,Z))==(cut-4*aux)*len(X)
    zz,xx,W=stage(z,x,V,[path(u.bit_count()) for u in z])
    a2=summary(W,xx,zz)
    dat=(1<<N)-1
    rx=shortened_project(xx,(1<<V)-1-dat,dat)
    rz=shortened_project(zz,(1<<W)-(1<<V),dat)
    assert rank(rx)==rank(rx+X)==len(X) and rank(rz)==rank(rz+Z)==len(Z)
    assert a1['k']==a2['k']==orig['k']
    assert all(v.bit_count()<=6 for v in x+zz)
    return dict(classical_rows=[A,B],original=orig,after_X=a1,after_Z=a2,
         added_parity_incidences_Z=(cut-4*aux)*len(X),mixed_zero_outcome_recovery=True,
         saturation_screen=saturation_screen(x,z))

def nodes(tree):
 par=[];own=[]
 def walk(t,p=None):
    i=len(own);own.append(t[:2]);par.append(p)
    for c in t[2]:walk(c,i)
 walk(tree)
 return own,par

def stage(target,other,n0,trees,nvv=None):
 out=[]; masks=[]; n=n0
 for r,tree in zip(target,trees,strict=True):
    own,par=nodes(tree); groups=[]
    if nvv is None:
        vv=list(sites(r)); cc=[]
    else:
        vv=[i for i in sites(r) if i<nvv];cc=[i for i in sites(r) if i>=nvv]
    rowaux=[0]*len(own)
    for i,(a,b) in enumerate(own):
        groups.append(sum(1<<j for j in cc[:a]+vv[:b]))
        cc,vv=cc[a:],vv[b:]
        if i:
            tag=1<<n;n+=1;rowaux[par[i]]|=tag;rowaux[i]|=tag
    assert not cc and not vv
    sub=groups.copy()
    local=[]
    for i in range(len(own)-1,0,-1):
        sub[par[i]]|=sub[i];local.append(sub[i])
    masks.extend(local[::-1])
    out.extend(x|y for x,y in zip(groups,rowaux))
    assert sub[0]==r
 other2=[v|sum(1<<(n0+j) for j,s in enumerate(masks) if (v&s).bit_count()%2) for v in other]
 assert len(masks)==n-n0
 return out,other2,n

def path(w):
    t=max(1,(w+1)//4)
    counts=[min(5,w)];w-=counts[0]
    while w>5:
       counts.append(4);w-=4
    if w:counts.append(w)
    T=()
    for x in counts[::-1]:T=(0,x,(T,) if T else ())
    return T

def summary(N,X,Z):
 assert all((x&z).bit_count()%2==0 for x,z in product(X,Z))
 r=[rank(X),rank(Z)]
 return dict(n=N,k=N-sum(r),ranks=r,weights=[dict(Counter(v.bit_count() for v in u)) for u in (X,Z)])

def shortened_project(rows, forbidden, data):
    pivot={};out=[]
    for w in rows:
        while w&forbidden:
           j=(w&forbidden).bit_length()-1
           if j not in pivot:pivot[j]=w;break
           w^=pivot[j]
        else:out.append(w&data)
    return out

if __name__=='__main__':
    symmetric=both(classical(10,9,30,20261203),classical(10,9,30,191541),30,30)
    asymmetric=both(switches(15,25,4127),switches(30,40,4271),25,40)
    print(json.dumps(dict(symmetric=symmetric,asymmetric=asymmetric),
                     sort_keys=True,separators=(',',':')))
