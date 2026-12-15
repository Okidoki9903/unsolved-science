#!/usr/bin/env python3
from itertools import product,combinations
import json,random

def ids(x):
    while x:
        q=x&-x;x^=q;yield q.bit_length()-1
def red(w,p):
    while w and w.bit_length()-1 in p: w^=p[w.bit_length()-1]
    return w
def basis(rows):
    p={}
    for w in rows:
        z=red(w,p)
        if z:p[z.bit_length()-1]=z
    return p
class DSU:
    def __init__(self,n):
        self.p=list(range(n))
    def find(self,x):
        while x!=self.p[x]:self.p[x]=self.p[self.p[x]];x=self.p[x]
        return x
    def join(self,x,y):
        self.p[self.find(x)]=self.find(y)
    def all(self):return {self.find(x) for x in range(len(self.p))}
def E(P):return [sum(1<<j for j in (b[0],x)) for b in P for x in b[1:]]
def R(P):return [sum(1<<j for j in b) for b in P]
def colors(P):return {j:k for k,x in enumerate(P) for j in x}
def cyc(n):return [[(g+h)%n for h in range(n)] for g in range(n)]
def dih(n):return [[2*((g//2+(-1 if g%2 else 1)*(h//2))%n)+((g^h)&1)
                    for h in range(2*n)] for g in range(2*n)]
def torus(a,b):return [[((i//b+j//b)%a)*b+(i+j)%b for j in range(a*b)] for i in range(a*b)]
def S3():
    from itertools import permutations
    p=list(permutations(range(3)));ix={v:i for i,v in enumerate(p)}
    return [[ix[tuple(a[b[i]] for i in range(3))] for b in p] for a in p]

def build(T,A,B,P0,P1,Q0,Q1):
    N=len(T);aa,bb=len(A),len(B)
    IA=[[T[x].index(g) for g in range(N)] for x in A]
    IB=[[next(i for i,row in enumerate(T) if row[x]==g) for g in range(N)] for x in B]
    def q(g,i,j):return (g*aa+i)*bb+j
    def loc(U,V,pp):
        return [sum(1<<q(pp(g,i,j),i,j) for i in ids(u) for j in ids(v))
                for g,u,v in product(range(N),U,V)]
    X=loc(E(P0),R(Q0),lambda g,i,j:g)+loc(E(P1),R(Q1),lambda g,i,j:IB[j][IA[i][g]])
    Z=loc(R(P1),E(Q0),lambda g,i,j:IA[i][g])+loc(R(P0),E(Q1),lambda g,i,j:IB[j][g])
    assert max(map(int.bit_count,X+Z))<=6
    cols=[[] for _ in range(N*aa*bb)]
    for i,h in enumerate(Z):
        for j in ids(h):cols[j].append(i)
    for x in X:
        c=set()
        for j in ids(x):c^=set(cols[j])
        assert not c
    return X,Z,q
def graphs(T,A,B,P0,P1,Q0,Q1):
    N=len(T);a0,a1=len(P0),len(P1);b0,b1=len(Q0),len(Q1); aa=a0+a1;bb=b0+b1
    p0,p1,q0,q1=map(colors,(P0,P1,Q0,Q1))
    ga=DSU(aa*N);gb=DSU(bb*N);gg=DSU(aa*bb*N)
    c=lambda i,j,g:(i*bb+j)*N+g
    for i,a in enumerate(A):
        for g in range(N):
            x,y=p0[i],a0+p1[i];h=T[a][g]
            ga.join(x*N+g,y*N+h)
            for j in range(bb):gg.join(c(x,j,g),c(y,j,h))
    for j,b in enumerate(B):
        for g in range(N):
            x,y=q0[j],b0+q1[j];h=T[g][b]
            gb.join(x*N+g,y*N+h)
            for i in range(aa):gg.join(c(i,x,g),c(i,y,h))
    return ga,gb,gg

def control(name,T,A,B,P0,P1,Q0,Q1):
    N=len(T);X,Z,q=build(T,A,B,P0,P1,Q0,Q1)
    n=N*len(A)*len(B)
    ga,gb,gg=graphs(T,A,B,P0,P1,Q0,Q1)
    rx,rz=basis(X),basis(Z)
    ca,cb,c=map(lambda g:len(g.all()),(ga,gb,gg))
    a=len(A)-len(P0)-len(P1);b=len(B)-len(Q0)-len(Q1)
    assert(len(X)-len(rx),len(Z)-len(rz))==(a*cb+c,b*ca+c)
    k=n-len(rx)-len(rz);assert k==a*b*N+a*cb+b*ca+2*c
    result=dict(name=name,N=N,A=A,B=B,partitions=[P0,P1,Q0,Q1],n=n,k=k,component_counts=(ca,cb,c))
    wa={};wb={}
    p0=colors(P0);q0=colors(Q0)
    for h in range(N):
        for i,j in product(range(len(A)),range(len(B))):
            ra=ga.find(p0[i]*N+h);rb=gb.find(q0[j]*N+h)
            wa.setdefault((j,ra),[]).append(q(h,i,j))
            wb.setdefault((i,rb),[]).append(q(h,i,j))
    bounds={}
    for label,S,H,P in (('Z',wa,X,rz),('X',wb,Z,rx)):
        zs=[sum(1<<j for j in js) for js in S.values()]
        assert all(red(z,P) for z in zs)
        assert len(basis(list(P.values())+zs))-len(P)==c
        # Check stripes commute by accumulating the stripe incidence inside each check.
        inv={j:i for i,js in enumerate(S.values()) for j in js}
        for row in H:
            odd=set()
            for j in ids(row):odd^={inv[j]}
            assert not odd
        bounds[label]=min(S.values(),key=len)
    result['stripe_quotient_dimensions_Z_X']=(c,c)
    result['minimum_stripe_weights_Z_X']=(len(bounds['Z']),len(bounds['X']))
    if 20*k>=3*n:
        # An equal pair of syndrome columns gives a candidate weight-two
        # logical; every individual column is nonzero in these controls.
        two={}
        for name,H,P in (('Z',X,rz),('X',Z,rx)):
            cols=[0]*n
            for i,r in enumerate(H):
                for j in ids(r):cols[j]|=1<<i
            assert all(cols)
            seen={}
            for j,col in enumerate(cols):
                if col in seen:
                    w=(1<<j)^(1<<seen[col])
                    if red(w,P):
                        two[name]=list(ids(w));break
                else:seen[col]=j
        if two:result['d_exact']=2;result['weight_two_logicals']=two
        result['stripe_logicals']=bounds
    return result

def main():
    rng=random.Random(514)
    P0=((0,1,2),(3,4,5));P1=((0,1,3),(2,4,5))
    P2=((0,1),(2,3,4),(5,6))
    P3=((0,3),(1,2,6),(4,5))
    fields=[]
    for nm,T in [('C1',cyc(1)),('C5',cyc(5)),('S3',S3()),('D16',dih(8)),('C19',cyc(19)),('D24',dih(12)),('C45',cyc(45))]:
        n=len(T)
        for i in range(6):
            A,B=[[rng.randrange(n) for j in range(6)] for k in range(2)]
            fields.append(control(nm,T,A,B,P0,P1,P0,P1))
        for j in range(2):
            A,B=[[rng.randrange(n) for i in range(7)] for i in range(2)]
            fields.append(control(nm+' irregular',T,A,B,P2,P3,P2,P3))
    # Force independent components by constructing labels in different
    # direct factors; the partitions differ on both axes and the joint
    # quad-sheet graph is connected under these choices.
    for a,b in ((2,13),(2,19),(3,13),(3,23),(4,29),(5,23),(3,53)):
        A=[i*b for i in (0,1,0,0,1,0)]
        B=[j%b for j in (0,1,2,3,4,5)]
        fields.append(control(f'C{a}xC{b}',torus(a,b),A,B,P0,P1,P0,P1))
    for n in (17,37,59,111):
        p0,p1=colors(P0),colors(P1)
        A=[(2*p1[i]-p0[i])%n for i in range(6)]
        B=list(range(6))
        t=control(f'C{n} pure-gauge A',cyc(n),A,B,P0,P1,P0,P1)
        assert t['k']==6*n+4 and t['component_counts']==(n,1,1)
        assert len(t['stripe_logicals']['Z'])==6
        fields.append(t)
    print(json.dumps(fields,indent=2))

if __name__=='__main__':main()
