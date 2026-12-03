#!/usr/bin/env python3
from itertools import combinations,product
import json,random

def red(z,p):
    while z and z.bit_length()-1 in p:z^=p[z.bit_length()-1]
    return z
def basis(rows):
    p={}
    for x in rows:
        z=red(x,p)
        if z:p[z.bit_length()-1]=z
    return p
def dual(B,n):
    return list(basis(x for x in range(1,1<<n) if all(not ((x&r).bit_count()%2) for r in B)).values())
def indices(w):
    return [i for i in range(w.bit_length()) if w>>i&1]
def tab_cyclic(n):return [[(i+j)%n for j in range(n)] for i in range(n)]
def tab_dihedral(n):return [[2*((x//2+(1 if x%2==0 else -1)*(y//2))%n)+((x^y)&1)
                            for y in range(2*n)] for x in range(2*n)]
def disjoint_product(l,m):return [[((x//m+y//m)%l)*m+((x+y)%m) for y in range(l*m)] for x in range(l*m)]
def orbits(adj):
    todo=set(range(len(adj)));out=[]
    while todo:
        t=min(todo);group=[t];todo.remove(t)
        for u in group:
            for v in adj[u]:
                if v in todo:todo.remove(v);group.append(v)
        out.append(sorted(group))
    return out
def even(n): return [(1<<i)|1 for i in range(1,n)]
def layout(T,A,B,CA,CB):
    n=len(T);aa,bb=len(A),len(B)
    ia=[[T[a].index(h) for h in range(n)] for a in A]
    ib=[[next(g for g in range(n) if T[g][b]==h) for h in range(n)] for b in B]
    def q(g,i,j):return (g*aa+i)*bb+j
    def local(U,V,d):
        return [sum(1<<q(d(g,i,j),i,j) for i in indices(u) for j in indices(v))
                for g,u,v in product(range(n),U,V)]
    ZA,ZB=dual(CA,aa),dual(CB,bb)
    X=local(CA,CB,lambda g,i,j:g)+local(CA,CB,lambda g,i,j:ib[j][ia[i][g]])
    Z=local(ZA,ZB,lambda g,i,j:ia[i][g])+local(ZA,ZB,lambda g,i,j:ib[j][g])
    U=[[] for _ in range(n*aa*bb)]
    for i,h in enumerate(Z):
        for j in indices(h):U[j].append(i)
    for x in X:
        s=set()
        for j in indices(x):s^=set(U[j])
        assert not s
    return X,Z,q

def cols(H,n):
    p=[0]*n
    for i,h in enumerate(H):
        for j in indices(h):p[j]|=1<<i
    return p
def exact_short(H,opp,n,limit):
    C=cols(H,n)
    def subsets(sz):
        for J in combinations(range(n),sz):
            w=p=0
            for j in J:w|=1<<j;p^=C[j]
            yield w,p
    for d in range(1,limit+1):
        table={}
        for s in range(d//2+1):
            for w,p in subsets(s):
                if p in table and red(w^table[p],opp):return w^table[p]
                table.setdefault(p,w)
        for s in (range(d//2+1,(d+1)//2+1)):
            for w,p in subsets(s):
                if p in table and red(w^table[p],opp):return w^table[p]
    return 0

def short_check(x,P,S):
    assert red(x,S) and all(not ((h&x).bit_count()%2) for h in P)

def rep_even(T,A,B,named,exhaust=False):
    N=len(T);n=9*N
    X,Z,q=layout(T,A,B,[7],even(3))
    assert all(h.bit_count()==6 for h in X+Z)
    a=[[T[i][g] for i in A] for g in range(N)]
    b=[[T[g][j] for j in B] for g in range(N)]
    OA,OB,OC=orbits(a),orbits(b),orbits([a[g]+b[g] for g in range(N)])
    px,pz=basis(X),basis(Z)
    k=n-len(px)-len(pz)
    assert 4*N-len(px)==len(OA)+len(OC)
    assert 4*N-len(pz)==len(OB)+len(OC)
    assert k==N+len(OA)+len(OB)+2*len(OC)
    r=dict(name=named,sets=(A,B),n=n,k=k,component_counts=(len(OA),len(OB),len(OC)))
    if exhaust:
        wz=exact_short(X,pz,n,6);wx=exact_short(Z,px,n,6)
        vals=[]
        for w,H,P in ((wz,X,pz),(wx,Z,px)):
            if w:short_check(w,H,P);vals.append(w.bit_count())
        r.update(distance=min(vals) if vals else ">=7",logical_supports_Z_then_X=(indices(wz),indices(wx)))
    if len(OC)==1 and N>60 and 20*k>=3*n:
        assert min(len(OA[0]),len(OB[0]))==3
        if len(OA[0])==3:
            w=sum(1<<q(g,i,0) for g in OA[0] for i in range(3));short_check(w,Z,px)
        else:
            w=sum(1<<q(g,0,j) for g in OB[0] for j in range(3));short_check(w,X,pz)
        assert w.bit_count()==9
        r.update(stripe_support=indices(w))
    return r

def pair_factor(T,A,B,CA,named):
    N=len(T);a=len(A);n=2*a*N
    X,Z,q=layout(T,A,B,CA,[3])
    assert all(h.bit_count()<=6 for h in X+Z)
    px,pz=basis(X),basis(Z)
    O=orbits([[T[g][b] for b in B] for g in range(N)])
    W=[sum(1<<q(g,i,j) for g in o for j in range(2)) for o,i in product(O,range(a))]
    assert all(all(not ((w&h).bit_count()%2) for h in X+Z) for w in W)
    delta_x=len(X)-len(px);delta_z=len(Z)-len(pz)
    k=n-len(px)-len(pz)
    dz=len(basis(list(pz.values())+W))-len(pz)
    dx=len(basis(list(px.values())+W))-len(px)
    assert k==delta_x+delta_z==dx+dz and k<=a*len(O)
    assert (dz,dx)==(delta_x,delta_z)
    witnesses=[]
    for H,S in ((X,pz),(Z,px)):
        w=next((w for w in W if red(w,S)),0)
        if w:short_check(w,H,S)
        witnesses.append(indices(w))
    return dict(name=named,sets=(A,B),n=n,k=k,right_orbits=len(O),
                stripe_quotient_Z_X=(dz,dx),logical_supports_Z_then_X=witnesses)

def reductions():
    cases=[]
    for T,name in ((tab_cyclic(9),'C9'),(tab_dihedral(5),'D10')):
        for A,B,sector in (((0,1,2),(0,0,3),'X'),((0,0,3),(0,1,2),'Z')):
            X,Z,q=layout(T,A,B,[7],even(3));px,pz=basis(X),basis(Z)
            if sector=='X':
                w=(1<<q(0,0,0))^(1<<q(0,0,1));short_check(w,Z,px)
            else:
                w=(1<<q(0,0,0))^(1<<q(0,1,0));short_check(w,X,pz)
            cases.append(dict(group=name,A=A,B=B,sector=sector,logical=indices(w)))
    singles=[]
    T=tab_cyclic(7)
    for U,sector in (([1,6],'X'),([6],'Z')):
        X,Z,q=layout(T,(0,1,2),(0,2,3),U,even(3));px,pz=basis(X),basis(Z)
        if sector=='X': H,P=Z,px
        else:H,P=X,pz
        assert all(not(h>>q(g,0,b)&1) for h in H for g,b in product(range(7),range(3)))
        w=next((1<<q(g,0,b) for g,b in product(range(7),range(3)) if red(1<<q(g,0,b),P)),None)
        if w is not None:short_check(w,H,P)
        singles.append(dict(local_U=U,logical_weight=0 if w is None else w.bit_count(),support=[] if w is None else indices(w)))
    return dict(duplicate_labels=cases,degenerate_local_units=singles)

def main():
    controls=[rep_even(tab_dihedral(m),(0,1,2),(0,2,3),f'D{2*m}',True) for m in (3,4,5)]
    controls+=[rep_even(tab_cyclic(q),(0,1,2),(0,2,3),f'C{q}',q<=12) for q in (5,7,9,11,12,17,23,31)]
    controls+=[rep_even(disjoint_product(a,b),(0,b,2*b),(0,1,2),f'C{a} x C{b}')
               for a,b in ((3,4),(4,5),(4,15),(4,16),(3,23),(3,41),(3,64),(5,31),(5,32))]
    pairs=[]
    # The basis for the [6,3,3] shortened Hamming code and its dual
    # can both be chosen with weight-three generators.
    C6=[25,42,52]
    assert set(map(int.bit_count,C6+dual(C6,6)))=={3}
    rng=random.Random(498)
    for name,T,B in [('pair cyclic transitive',tab_cyclic(13),(0,1)),
                      ('pair cyclic index',tab_cyclic(20),(0,10)),
                      ('pair cyclic order three',tab_cyclic(33),(0,11)),
                      ('pair dihedral involution',tab_dihedral(6),(0,1)),
                      ('pair dihedral rotation',tab_dihedral(6),(0,4)),
                      ('pair product',disjoint_product(7,3),(0,1))]:
        for j in range(4):
            A=(0,*rng.sample(range(1,len(T)),5))
            pairs.append(pair_factor(T,A,B,C6,name))
    print(json.dumps(dict(rep3_even3=controls,pair_hamming6=pairs,reduction_controls=reductions()),indent=2))

if __name__=='__main__':main()
