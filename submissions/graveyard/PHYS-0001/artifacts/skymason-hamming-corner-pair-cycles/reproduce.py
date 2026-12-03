#!/usr/bin/env python3
from itertools import product,combinations
import json,random
U0=[25,42,52]
def ids(x):
    while x:
        b=x&-x;x^=b;yield b.bit_length()-1
def red(x,p):
    while x and x.bit_length()-1 in p:x^=p[x.bit_length()-1]
    return x
def basis(R):
    p={}
    for x in R:
        y=red(x,p)
        if y:p[y.bit_length()-1]=y
    return p
def dual(U,n):
    p={};orig=[]
    for x in sorted((x for x in range(1,1<<n) if all(not((x&r).bit_count()%2) for r in U)),key=int.bit_count):
        y=red(x,p)
        if y:p[y.bit_length()-1]=y;orig.append(x)
    return orig
def colors(P):return {i:j for j,b in enumerate(P) for i in b}
def masks(P):return [sum(1<<i for i in b) for b in P]
def cyclic(n):return [[(x+y)%n for y in range(n)] for x in range(n)]
def dihedral(n):return [[2*((x//2+(1 if x%2==0 else -1)*(y//2))%n)+((x^y)&1)
                         for y in range(2*n)] for x in range(2*n)]
def reorder(U,p):return [sum(1<<p[i] for i in ids(u)) for u in U]
class DSU:
    def __init__(self,n):self.p=list(range(n))
    def root(self,x):
        while self.p[x]!=x:
            self.p[x]=self.p[self.p[x]];x=self.p[x]
        return x
    def join(self,a,b):self.p[self.root(a)]=self.root(b)

def model(T,A,B,U,V,P,Q,check='all'):
    N=len(T);a,b=len(A),len(B)
    if a==6:
        assert set(map(int.bit_count,U+V+dual(U,a)+dual(V,a)))=={3}
    n=a*b*N
    assert len(P)==len(Q)==b//2
    p,q=colors(P),colors(Q)
    d=DSU(b*N)
    # Vertex indices use B0 pairs followed by B1 pairs on the same sheet chart.
    for j,g in product(range(b),range(N)):
        d.join(p[j]*N+g,(b//2+q[j])*N+T[g][B[j]])
    rootmap={}
    C=[]
    for g in range(N):
        C.append([rootmap.setdefault(d.root(p[j]*N+g),len(rootmap)) for j in range(b)])
    reps={}
    for g,j in product(range(N),range(b)):reps.setdefault(C[g][j],(g,j))
    nc=len(rootmap)
    # Left shifts act on the B components.
    S=[[C[T[x][g]][j] for g,j in reps.values()] for x in A]
    assert all(len(set(s))==nc for s in S)
    IA=[[row.index(g) for g in range(N)] for row in [T[x] for x in A]]
    IB=[[next(h for h in range(N) if T[h][x]==g) for g in range(N)] for x in B]
    St_inv=[[s.index(j) for j in range(nc)] for s in S]
    def pos(g,i,j):return (i*b+j)*N+g
    def local(U,W,fn):
        return [sum(1<<pos(fn(g,i,j),i,j) for i in ids(u) for j in ids(w))
                for g,u,w in product(range(N),U,masks(W))]
    U_,V_=dual(U,a),dual(V,a)
    X=local(U,P,lambda g,i,j:g)+local(V,Q,lambda g,i,j:IB[j][IA[i][g]])
    Z=local(V_,P,lambda g,i,j:IA[i][g])+local(U_,Q,lambda g,i,j:IB[j][g])
    assert max(map(int.bit_count,X+Z))<=6
    Zc=[0]*n
    for i,z in enumerate(Z):
        for j in ids(z):Zc[j]|=1<<i
    for x in X:
        m=0
        for j in ids(x):m^=Zc[j]
        assert not m
    px,pz=basis(X),basis(Z)
    def lifted(U,shift):
        return [sum(1<<(i*nc+(St_inv[i][g] if shift else g)) for i in ids(u)) for g,u in product(range(nc),U)]
    wx0,wx1,wz0,wz1=lifted(U,False),lifted(V,True),lifted(U_,False),lifted(V_,True)
    dx=len(wx0)+len(wx1)-len(basis(wx0+wx1))
    dz=len(wz0)+len(wz1)-len(basis(wz0+wz1))
    assert len(X)-len(px)==dx and len(Z)-len(pz)==dz
    k=n-len(px)-len(pz)
    assert k==dx+dz and k<=a*nc
    W=[[] for _ in range(a*nc)]
    for g,i,j in product(range(N),range(a),range(b)): W[i*nc+C[g][j]].append(pos(g,i,j))
    words=[sum(1<<j for j in w) for w in W]
    assert len(basis(list(pz.values())+words))-len(pz)==dx
    assert len(basis(list(px.values())+words))-len(px)==dz
    witnesses={}
    for name,H,opp in (('Z',X,pz),('X',Z,px)):
        w=min((x for x in words if red(x,opp)),key=int.bit_count,default=0)
        if w:
            assert all(not ((x&w).bit_count()%2) for x in H)
            witnesses[name]=list(ids(w))
    result=dict(N=N,n=n,k=k,A=A,B=B,U=U,V=V,P=P,Q=Q,graph_components=nc,
                dependencies_and_stripe_ranks=(dx,dz),stripe_logicals=witnesses)
    if check in ('d3','d4'):
        # Prove no lighter logical of either sector by syndrome collisions.
        limit=3 if check=='d3' else 4
        hits={}
        for name,H,opp in (('Z',X,pz),('X',Z,px)):
            C=[0]*n
            for i,r in enumerate(H):
                for j in ids(r):C[j]|=1<<i
            table={0:0}
            def put(s,w):
                if s in table and red(w^table[s],opp):return w^table[s]
                table.setdefault(s,w)
                return 0
            for j,c in enumerate(C):
                assert not put(c,1<<j)
            w=0
            if limit==4:
                for i,j in combinations(range(n),2):
                    w=put(C[i]^C[j],(1<<i)^(1<<j))
                    if w:break
            else:
                for i,j in combinations(range(n),2):
                    Cij=C[i]^C[j]
                    if Cij in table and red((1<<i)^(1<<j)^table[Cij],opp):
                        w=(1<<i)^(1<<j)^table[Cij];break
            if w:hits[name]=list(ids(w))
        assert hits
        result['distance']=min(len(v) for v in hits.values())
        result['minimal_logicals']=hits
    D=DSU(n)
    for row in X+Z:
        bits=list(ids(row))
        for j in bits[1:]:D.join(bits[0],j)
    result['binary_tanner_components']=len({D.root(j) for j in range(n)})
    if P==((0,1),(2,3)) and Q==((0,2),(1,3)) and not any(B) and U==V and sum(bool(x) for x in A)==1:
        fixed=next(i for i,x in enumerate(A) if x)
        u=next(w for w in dual(U,a) if w.bit_count()==3 and not ((w>>fixed)&1))
        z=sum(1<<pos(0,i,0) for i in ids(u))
        i=next(ids(u))
        xx=sum(1<<pos(0,i,j) for j in range(b))
        assert (z&xx).bit_count()==1
        assert all(not ((row&z).bit_count()%2) for row in X)
        assert all(not ((row&xx).bit_count()%2) for row in Z)
        for H in (X,Z):
            cs=[0]*n
            for t,row in enumerate(H):
                for j in ids(row):cs[j]|=1<<t
            assert all(cs) and len(set(cs))==n
        assert result.get('distance',3)==3
        result.update(distance=3,explicit_logical_Z=list(ids(z)),paired_X=list(ids(xx)))
    # Union of B links within one fixed A color, with relative A moves
    # between the same chart positions, gives the geometric square orbit.
    Cg=DSU(nc)
    for s in S:
        for c in range(nc):Cg.join(c,s[c])
    result['joint_sheet_orbits_after_normalizing_first_A']=len({Cg.root(c) for c in range(nc)}) if A[0]==0 else None
    return result

def main():
    rng=random.Random(19)
    P4=((0,1),(2,3)); Q4=((0,2),(1,3))
    P6=((0,1),(2,3),(4,5)); Q6=((1,2),(3,4),(5,0))
    # With a single nonidentity A-voltage and trivial B holonomy the
    # two-vs-two corner partitions produce a connected four-cycle route.
    four=[]
    for N in (2,3,5,11,23,41,73,101):
        a=model(cyclic(N),(0,0,0,0,0,1),(0,)*4,U0,U0,P4,Q4,'d4' if N<=11 else 'all')
        assert a['n']==24*N and a['k']==4*N+2
        assert a['joint_sheet_orbits_after_normalizing_first_A']==1 and a['binary_tanner_components']==1
        four.append(a)
    six=[]
    six.append(model(cyclic(1),(0,)*6,(0,)*6,U0,U0,P6,Q6,'d4'))
    for N in (2,3,5,11,23):
        r=model(cyclic(N),(0,0,0,0,0,1),(0,)*6,U0,U0,P6,Q6)
        assert r['k']==4*N+2 and 20*r['k']<3*r['n']
        six.append(r)
    other=[]
    for T in (cyclic(6),cyclic(9),dihedral(4),dihedral(7),cyclic(31)):
        N=len(T)
        for P,Q in ((P4,Q4),(P6,Q6),(((0,1),(2,3),(4,5)),((0,1),(2,4),(3,5)))):
            for _ in range(4):
                A=(0,*[rng.randrange(N) for _ in range(5)])
                B=tuple(rng.randrange(N) for _ in range(2*len(P)))
                U1=reorder(U0,rng.sample(range(6),6))
                other.append(model(T,A,B,U0,U1,P,Q))
    print(json.dumps(dict(connected_four_cycle=four,six_cycle_controls=six,mixed_controls=other),indent=2))
if __name__=='__main__':main()
